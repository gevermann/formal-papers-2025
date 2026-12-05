module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Sy, Masseye Gaye, "Récurrence ou
   non minimalité des adhérences des d'orbites irréguliéres du flot horocyclique de finesse
   infinie", arXiv:2512.13519, https://arxiv.org/abs/2512.13519. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13519.AsymptoticFineness
public import Papers.arxiv_2512_13519.BusemannAndCrossRatio
public import Papers.arxiv_2512_13519.ConjugationAndPeriodic
public import Papers.arxiv_2512_13519.HorocycleFlow
public import Papers.arxiv_2512_13519.LimitSet
import Papers.arxiv_2512_13519.NonElementaryMatrices

/-!
# Recurrence or Non-Minimality Dichotomy for Irregular Horocycle Orbits of Infinite Fineness

This module completes the formalization of Masseye Gaye and Amadou Sy, *R\'ecurrence ou non
minimalit\'e des adh\'erences des orbites irr\'eguli\`eres du flot horocyclique de finesse infinie*
(`arXiv:2512.13519v2`, `Minimality.tex`, Sections 1 and 3), establishing:

1. Non-elementarity of geometrically infinite discrete subgroups `Γ ≤ PSL(2, ℝ)`.
2. The harmonic-conjugate cross-ratio and geodesic-intersection angle geometry of Proposition 3.3
   (where `v2` uses `cos θ_n = 2 [β_n; 0; ∞; Z_n] - 1 = (Z_n + β_n) / (Z_n - β_n)` from
   Lemma 2.3), together with bottom-left convergence `c_n → 0` under an explicit
   product-boundedness assumption on a sequence `(A_n)`. The unconditional statement `c_n → 0` of
   Proposition 3.3 is refuted in `Papers.arxiv_2512_13519.Errata` (see also `README.md`).
3. The main dichotomy (Theorem 1.1), proved **unconditionally** under standard Lean axioms from
   topological dynamics on `UnitTangentSurface Γ`: for any discrete `Γ ≤ PSL(2, ℝ)` and any
   `u : UnitTangentSurface Γ` with non-closed horocycle orbit `h_ℝ(u)` (in particular any
   irregular orbit on a geometrically infinite surface, even without assuming infinite fineness or
   torsion-freeness), either `h_ℝ(u)` is recurrent or `closure (h_ℝ(u))` is not `h_ℝ`-minimal.

## Main declarations

* `Papers.arxiv_2512_13519.not_isGeometricallyFinite_isNonElementary`: any discrete subgroup
  `Γ ≤ PSL(2, ℝ)` that is not geometrically finite is non-elementary (`IsNonElementary Γ`).
* `Papers.arxiv_2512_13519.harmonicConjugateCrossRatio`: the harmonic conjugate `β` satisfying
  `[Q; P; β; Z] = -1` in Proposition 3.3.
* `Papers.arxiv_2512_13519.isCyclicallyOrdered_neg_zero_pos_infty` and
  `Papers.arxiv_2512_13519.cos_geodesicAngle_of_endpoints_neg_pos`: the cyclic ordering
  `(β; 0; Z; ∞)` (`β < 0 < Z`) and exact geodesic intersection angle formula
  `cos θ = 2 [β; 0; ∞; Z] - 1 = (Z + β) / (Z - β) ∈ (-1, 1)` from Lemma 2.3 in Proposition 3.3.
* `Papers.arxiv_2512_13519.tendsto_bottomLeft_zero_of_bounded_mul`: bottom-left entry
  convergence `A n 1 0 → 0` when `|A n 0 0 * A n 1 0|` is bounded along an infinite-fineness ray.
* `Papers.arxiv_2512_13519.isRecurrent_or_not_isHorocycleMinimal_of_not_isClosed`: unconditional
  topological dichotomy for any non-closed horocycle orbit in `UnitTangentSurface Γ`.
* `Papers.arxiv_2512_13519.mainTheorem_dichotomy_one` and
  `Papers.arxiv_2512_13519.mainTheorem_dichotomy`: Theorem 1.1 at the base vector
  `unitTangentProj Γ 1` and for an arbitrary `u₀ = unitTangentProj Γ gu`, generalizing the source
  by holding for all discrete `Γ ≤ PSL(2, ℝ)` without requiring torsion-freeness, geometric
  infiniteness, or infinite asymptotic fineness.

## Source correspondence

* `Minimality.tex` (`arXiv:2512.13519v2`):
  - Section 1, Theorem 1.1 and Section 3 (proof of Theorem 1.1):
    `isRecurrent_or_not_isHorocycleMinimal_of_not_isClosed`, `mainTheorem_dichotomy_one`, and
    `mainTheorem_dichotomy`.
  - Section 3, Proposition 3.3:
    `harmonicConjugateCrossRatio`, `isCyclicallyOrdered_neg_zero_pos_infty`,
    `cos_geodesicAngle_of_endpoints_neg_pos`, `proposition3_3_angle_in_open_unit_interval`, and
    `tendsto_bottomLeft_zero_of_bounded_mul`.
-/

public section

noncomputable section

open Bornology Filter Matrix MulAction OnePoint Set Topology UpperHalfPlane
open Matrix.ProjectiveSpecialLinearGroup (upperRightHom upperRightHom_smul_coe
  upperRightHom_smul_infty IsParabolic isParabolic_conj_iff' isParabolic_upperRightHom_iff)
open Matrix.SpecialLinearGroup (dilation dilation_zero dilation_add dilation_inv)
open TauCeti.UpperHalfPlane (geodesicLine geodesicAngle dilation_smul_zero
  dilation_smul_infty dilation_smul_coe coe_dilation_smul pslS_smul_zero pslS_smul_infty
  pslS_smul upperRightHom_smul exists_eq_upperRightHom_mul_dilation
  exists_smul_zero_eq_and_smul_infty_eq)
open scoped MatrixGroups OnePoint Pointwise Topology

namespace Papers.arxiv_2512_13519

/-! ### Non-Elementarity of Geometrically Infinite Discrete Subgroups -/

private theorem infinite_of_nonempty_limitSet {Γ : Subgroup PSL(2, ℝ)}
    (hne : (limitSet Γ).Nonempty) : Set.Infinite (Γ : Set PSL(2, ℝ)) := by
  intro hfin
  obtain ⟨ξ, hξ⟩ := hne
  have horb_fin : (orbitPointSet Γ).Finite := by
    refine (hfin.image (fun g : PSL(2, ℝ) ↦
      upperHalfPlaneToSphere (g • UpperHalfPlane.I))).subset ?_
    rintro _ ⟨γ, rfl⟩
    exact ⟨(γ : PSL(2, ℝ)), γ.2, rfl⟩
  have hcl : boundaryPointToSphere ξ ∈ orbitPointSet Γ := by
    rw [← horb_fin.isClosed.closure_eq]
    exact hξ
  obtain ⟨γ, hγ⟩ := hcl
  exact boundaryPointToSphere_ne_upperHalfPlaneToSphere ξ
    ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) hγ.symm

private theorem mem_horocyclicLimitSet_conjSubgroup_iff (g : PSL(2, ℝ))
    (Γ : Subgroup PSL(2, ℝ)) (ξ : OnePoint ℝ) :
    ξ ∈ horocyclicLimitSet (conjSubgroup g Γ) ↔ g • ξ ∈ horocyclicLimitSet Γ := by
  obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq PSL(2, ℝ) (∞ : OnePoint ℝ) ξ
  have hsub : conjSubgroup k (conjSubgroup g Γ) = conjSubgroup (g * k) Γ := by
    ext x
    simp only [mem_conjSubgroup_iff]
    have h1 : (g * k) * x * (g * k)⁻¹ = g * (k * x * k⁻¹) * g⁻¹ := by group
    rw [h1]
  rw [← (infty_mem_horocyclicLimitSet_conjSubgroup_iff (g := k) (Γ := conjSubgroup g Γ)), hsub,
    (infty_mem_horocyclicLimitSet_conjSubgroup_iff (g := g * k) (Γ := Γ)), mul_smul]

private theorem isGeometricallyFinite_conjSubgroup_iff (g : PSL(2, ℝ))
    (Γ : Subgroup PSL(2, ℝ)) :
    IsGeometricallyFinite (conjSubgroup g Γ) ↔ IsGeometricallyFinite Γ := by
  have hpar (ξ : OnePoint ℝ) :
      ξ ∈ parabolicLimitSet (conjSubgroup g Γ) ↔ g • ξ ∈ parabolicLimitSet Γ := by
    rw [mem_parabolicLimitSet_iff, mem_parabolicLimitSet_iff, mem_limitSet_conjSubgroup_iff]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨γ', hpar', hfix'⟩
      refine ⟨⟨g * (γ' : PSL(2, ℝ)) * g⁻¹, mem_conjSubgroup_iff.mp γ'.2⟩,
        (Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff g
          (γ' : PSL(2, ℝ))).mpr hpar', ?_⟩
      change (g * (γ' : PSL(2, ℝ)) * g⁻¹) • (g • ξ) = g • ξ
      rw [mul_smul, mul_smul, inv_smul_smul, hfix']
    · rintro ⟨γ, hpar, hfix⟩
      refine ⟨⟨g⁻¹ * (γ : PSL(2, ℝ)) * g, ?_⟩, ?_, ?_⟩
      · have h1 : g * (g⁻¹ * (γ : PSL(2, ℝ)) * g) * g⁻¹ = (γ : PSL(2, ℝ)) := by group
        rw [mem_conjSubgroup_iff, h1]
        exact γ.2
      · change IsParabolic (g⁻¹ * (γ : PSL(2, ℝ)) * g)
        exact (isParabolic_conj_iff' g (γ : PSL(2, ℝ))).mpr hpar
      · change (g⁻¹ * (γ : PSL(2, ℝ)) * g) • ξ = ξ
        rw [mul_smul, mul_smul, hfix, inv_smul_smul]
  simp only [isGeometricallyFinite_def, Set.ext_iff, Set.mem_union,
    mem_limitSet_conjSubgroup_iff, mem_horocyclicLimitSet_conjSubgroup_iff, hpar]
  refine ⟨fun h η ↦ ?_, fun h ξ ↦ h (g • ξ)⟩
  simpa [smul_inv_smul] using h (g⁻¹ • η)

private theorem isGeometricallyFinite_of_limitSet_subset_singleton {Γ : Subgroup PSL(2, ℝ)}
    {ξ₀ : OnePoint ℝ} (hsub : limitSet Γ ⊆ {ξ₀}) : IsGeometricallyFinite Γ := by
  by_cases hmem : ξ₀ ∈ limitSet Γ
  · obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq PSL(2, ℝ) (∞ : OnePoint ℝ) ξ₀
    rw [← isGeometricallyFinite_conjSubgroup_iff g Γ]
    let Γ' := conjSubgroup g Γ
    have hlim' : limitSet Γ' = {∞} := by
      ext ξ
      rw [mem_limitSet_conjSubgroup_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ (MulAction.injective g) (Set.mem_singleton_iff.mp (hsub h)), ?_⟩
      rintro rfl
      exact hmem
    have hinf_mem : (∞ : OnePoint ℝ) ∈ limitSet Γ' := by
      rw [hlim']
      exact Set.mem_singleton _
    have hinf_Γ' : Set.Infinite (Γ' : Set PSL(2, ℝ)) :=
      infinite_of_nonempty_limitSet ⟨∞, hinf_mem⟩
    have hex_ne : ∃ γ' : Γ', γ' ≠ 1 := by
      by_contra hall
      push Not at hall
      have hsub1 : (Γ' : Set PSL(2, ℝ)) ⊆ {1} := by
        rintro x hx
        exact Set.mem_singleton_iff.mpr (congrArg Subtype.val (hall ⟨x, hx⟩))
      exact hinf_Γ' (Set.finite_singleton 1 |>.subset hsub1)
    obtain ⟨γ', hγ'_ne⟩ := hex_ne
    have hfix_inf : (γ' : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = ∞ := by
      have h1 : (γ' : PSL(2, ℝ)) • (∞ : OnePoint ℝ) ∈ limitSet Γ' :=
        (smul_mem_limitSet_iff γ'.2 ∞).mpr hinf_mem
      rw [hlim', Set.mem_singleton_iff] at h1
      exact h1
    obtain ⟨a, s, hγ'_eq⟩ := exists_eq_upperRightHom_mul_dilation hfix_inf
    have hs0 : s = 0 := by
      by_contra hs_ne
      let r₀ : ℝ := a / (1 - Real.exp s)
      have h1_sub_ne : 1 - Real.exp s ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hs_ne (Real.exp_injective (h.symm.trans Real.exp_zero.symm))
      have hr₀_ne_inf : (r₀ : OnePoint ℝ) ≠ ∞ := OnePoint.coe_ne_infty r₀
      have hpow (n : ℕ) :
          ((γ' ^ n : Γ') : PSL(2, ℝ)) =
            upperRightHom (r₀ * (1 - Real.exp ((n : ℝ) * s))) *
              ((dilation ((n : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        induction n with
        | zero => simp [r₀]
        | succ n ih =>
          rw [pow_succ, Subgroup.coe_mul, ih, hγ'_eq]
          push_cast
          have hcomm :
              ((dilation ((n : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)) * upperRightHom a =
                upperRightHom (Real.exp ((n : ℝ) * s) * a) *
                  ((dilation ((n : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)) := by
            have := geodesicFlow_horocycleFlow ((n : ℝ) * s) (Real.exp ((n : ℝ) * s) * a) 1
            simp only [geodesicFlow_def, horocycleFlow_def, one_mul, ← mul_assoc,
              ← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
            exact this.symm
          calc upperRightHom (r₀ * (1 - Real.exp ((n : ℝ) * s))) *
                  ((dilation ((n : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)) *
                  (upperRightHom a * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)))
              = upperRightHom (r₀ * (1 - Real.exp ((n : ℝ) * s))) *
                  (((dilation ((n : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)) * upperRightHom a) *
                  ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by group
            _ = (upperRightHom (r₀ * (1 - Real.exp ((n : ℝ) * s))) *
                  upperRightHom (Real.exp ((n : ℝ) * s) * a)) *
                  (((dilation ((n : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)) *
                    ((dilation s : SL(2, ℝ)) : PSL(2, ℝ))) := by
                  rw [hcomm]
                  group
            _ = upperRightHom (r₀ * (1 - Real.exp (((n : ℝ) + 1) * s))) *
                  ((dilation (((n : ℝ) + 1) * s) : SL(2, ℝ)) : PSL(2, ℝ)) := by
                  rw [← AddChar.map_add_eq_mul, ← QuotientGroup.mk_mul, ← dilation_add]
                  congr 2
                  · dsimp [r₀]
                    have hexp_add :
                        Real.exp (((n : ℝ) + 1) * s) = Real.exp ((n : ℝ) * s) * Real.exp s := by
                      rw [add_mul, one_mul, Real.exp_add]
                    rw [hexp_add]
                    field_simp
                    ring
                  · ring_nf
      have hpow_neg (n : ℕ) :
          ((γ' ^ (-(n : ℤ)) : Γ') : PSL(2, ℝ)) =
            upperRightHom (r₀ * (1 - Real.exp (-((n : ℝ) * s)))) *
              ((dilation (-((n : ℝ) * s)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        rw [_root_.zpow_neg, zpow_natCast, Subgroup.coe_inv, hpow n, _root_.mul_inv_rev,
          ← QuotientGroup.mk_inv, dilation_inv, ← AddChar.map_neg_eq_inv]
        have hcomm :
            ((dilation (-((n : ℝ) * s)) : SL(2, ℝ)) : PSL(2, ℝ)) *
              upperRightHom (-(r₀ * (1 - Real.exp ((n : ℝ) * s)))) =
              upperRightHom (Real.exp (-((n : ℝ) * s)) *
                (-(r₀ * (1 - Real.exp ((n : ℝ) * s))))) *
                ((dilation (-((n : ℝ) * s)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
          have := geodesicFlow_horocycleFlow (-((n : ℝ) * s))
            (Real.exp (-((n : ℝ) * s)) * (-(r₀ * (1 - Real.exp ((n : ℝ) * s))))) 1
          simp only [geodesicFlow_def, horocycleFlow_def, one_mul, neg_neg, ← mul_assoc,
            ← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
          exact this.symm
        rw [hcomm]
        congr 2
        rw [Real.exp_neg]
        have he_ne : Real.exp ((n : ℝ) * s) ≠ 0 := Real.exp_ne_zero _
        field_simp
        ring
      have hr₀_lim : (r₀ : OnePoint ℝ) ∈ limitSet Γ' := by
        rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
        · have hns_bot : Tendsto (fun n : ℕ ↦ (n : ℝ) * s) atTop atBot :=
            tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hs_neg
          have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) * s)) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp hns_bot
          have hre_lim : Tendsto (fun n : ℕ ↦ r₀ * (1 - Real.exp ((n : ℝ) * s))) atTop (𝓝 r₀) := by
            simpa using
              (tendsto_const_nhds (x := r₀)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_zero)
          have hz_lim :
              Tendsto (fun n : ℕ ↦ ((((γ' ^ n : Γ') : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ))
                atTop (𝓝 (r₀ : ℂ)) := by
            have h1 := (Complex.continuous_ofReal.tendsto r₀).comp hre_lim
            have h2 := (Complex.continuous_ofReal.tendsto 0).comp hexp_zero
            have h3 := h1.add (h2.mul (tendsto_const_nhds (x := Complex.I)))
            simp only [Complex.ofReal_zero, zero_mul, add_zero] at h3
            refine h3.congr fun n ↦ ?_
            rw [hpow n, mul_smul, upperRightHom_smul, UpperHalfPlane.coe_vadd,
              UpperHalfPlane.pslMk_smul, coe_dilation_smul]
            dsimp only [Function.comp_apply]
            rw [UpperHalfPlane.coe_I]
          have hsphere :
              Tendsto (fun n : ℕ ↦
                  upperHalfPlaneToSphere (((γ' ^ n : Γ') : PSL(2, ℝ)) • UpperHalfPlane.I))
                atTop (𝓝 (boundaryPointToSphere (r₀ : OnePoint ℝ))) :=
            (OnePoint.continuous_coe.tendsto (r₀ : ℂ)).comp hz_lim
          exact mem_closure_of_tendsto hsphere
            (Eventually.of_forall fun n ↦ ⟨γ' ^ n, rfl⟩)
        · exact absurd rfl hs_ne
        · have hns_bot : Tendsto (fun n : ℕ ↦ -((n : ℝ) * s)) atTop atBot :=
            tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hs_pos)
          have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * s))) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp hns_bot
          have hre_lim :
              Tendsto (fun n : ℕ ↦ r₀ * (1 - Real.exp (-((n : ℝ) * s)))) atTop (𝓝 r₀) := by
            simpa using
              (tendsto_const_nhds (x := r₀)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_zero)
          have hz_lim :
              Tendsto
                (fun n : ℕ ↦
                  ((((γ' ^ (-(n : ℤ)) : Γ') : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ))
                atTop (𝓝 (r₀ : ℂ)) := by
            have h1 := (Complex.continuous_ofReal.tendsto r₀).comp hre_lim
            have h2 := (Complex.continuous_ofReal.tendsto 0).comp hexp_zero
            have h3 := h1.add (h2.mul (tendsto_const_nhds (x := Complex.I)))
            simp only [Complex.ofReal_zero, zero_mul, add_zero] at h3
            refine h3.congr fun n ↦ ?_
            rw [hpow_neg n, mul_smul, upperRightHom_smul, UpperHalfPlane.coe_vadd,
              UpperHalfPlane.pslMk_smul, coe_dilation_smul]
            dsimp only [Function.comp_apply]
            rw [UpperHalfPlane.coe_I]
          have hsphere :
              Tendsto (fun n : ℕ ↦
                  upperHalfPlaneToSphere
                    (((γ' ^ (-(n : ℤ)) : Γ') : PSL(2, ℝ)) • UpperHalfPlane.I))
                atTop (𝓝 (boundaryPointToSphere (r₀ : OnePoint ℝ))) :=
            (OnePoint.continuous_coe.tendsto (r₀ : ℂ)).comp hz_lim
          exact mem_closure_of_tendsto hsphere
            (Eventually.of_forall fun n ↦ ⟨γ' ^ (-(n : ℤ)), rfl⟩)
      rw [hlim', Set.mem_singleton_iff] at hr₀_lim
      exact hr₀_ne_inf hr₀_lim
    have ha_ne : a ≠ 0 := by
      intro ha0
      apply hγ'_ne
      apply Subtype.ext
      rw [hγ'_eq, ha0, hs0, AddChar.map_zero_eq_one, dilation_zero, QuotientGroup.mk_one, mul_one]
      rfl
    have hpar_inf : (∞ : OnePoint ℝ) ∈ parabolicLimitSet Γ' := by
      rw [mem_parabolicLimitSet_iff]
      refine ⟨hinf_mem, γ', ?_, hfix_inf⟩
      rw [hγ'_eq, hs0, dilation_zero, QuotientGroup.mk_one, mul_one, isParabolic_upperRightHom_iff]
      exact ha_ne
    rw [isGeometricallyFinite_def]
    ext ξ
    rw [hlim', Set.mem_singleton_iff]
    refine ⟨fun h ↦ Or.inr (h ▸ hpar_inf), fun h ↦ ?_⟩
    rcases h with hh | hp
    · have h1 : ξ ∈ ({∞} : Set (OnePoint ℝ)) :=
        hlim' ▸ horocyclicLimitSet_subset_limitSet Γ' hh
      exact Set.mem_singleton_iff.mp h1
    · have h1 : ξ ∈ ({∞} : Set (OnePoint ℝ)) :=
        hlim' ▸ parabolicLimitSet_subset_limitSet Γ' hp
      exact Set.mem_singleton_iff.mp h1
  · rw [isGeometricallyFinite_def]
    ext ξ
    refine ⟨fun h ↦ absurd (Set.mem_singleton_iff.mp (hsub h) ▸ h) hmem, fun h ↦ ?_⟩
    rcases h with hh | hp
    · exact horocyclicLimitSet_subset_limitSet Γ hh
    · exact parabolicLimitSet_subset_limitSet Γ hp

private theorem infty_mem_horocyclicLimitSet_of_dilation_mem {Γ : Subgroup PSL(2, ℝ)}
    (hinf_mem : (∞ : OnePoint ℝ) ∈ limitSet Γ) {s : ℝ} (hs0 : s ≠ 0)
    (hdil : ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) ∈ Γ) :
    (∞ : OnePoint ℝ) ∈ horocyclicLimitSet Γ := by
  let γ₀ : Γ := ⟨((dilation s : SL(2, ℝ)) : PSL(2, ℝ)), hdil⟩
  have hpow_z (k : ℤ) :
      ((γ₀ ^ k : Γ) : PSL(2, ℝ)) = ((dilation ((k : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    simp only [Subgroup.coe_zpow, γ₀]
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [_root_.zpow_add_one, ih]
      push_cast
      rw [add_mul, one_mul, dilation_add, QuotientGroup.mk_mul]
    | pred n ih =>
      rw [_root_.zpow_sub_one, ih, ← QuotientGroup.mk_inv, dilation_inv]
      push_cast
      rw [sub_mul, one_mul, sub_eq_add_neg, dilation_add, QuotientGroup.mk_mul]
  refine ⟨hinf_mem, fun O hO ↦ ?_⟩
  obtain ⟨R, hR, rfl⟩ := isOpenHoroballAt_infty_iff.mp hO
  let dir : ℤ := if 0 < s then 1 else -1
  have hdir_s : 0 < (dir : ℝ) * s := by
    dsimp [dir]
    split_ifs with hs_pos
    · simp [hs_pos]
    · have hs_neg : s < 0 := lt_of_le_of_ne (not_lt.mp hs_pos) hs0
      simp [hs_neg]
  let f : ℕ → ℍ := fun n ↦ ((γ₀ ^ ((n : ℤ) * dir) : Γ) : PSL(2, ℝ)) • UpperHalfPlane.I
  have hf_im (n : ℕ) : (f n).im = Real.exp ((n : ℝ) * ((dir : ℝ) * s)) := by
    dsimp [f]
    rw [← Subgroup.coe_zpow, hpow_z ((n : ℤ) * dir), ← UpperHalfPlane.coe_im,
      UpperHalfPlane.pslMk_smul, coe_dilation_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, UpperHalfPlane.coe_I, Complex.I_im, Complex.I_re]
    push_cast
    ring_nf
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have him := congrArg UpperHalfPlane.im hmn
    rw [hf_im, hf_im] at him
    have hmul := Real.exp_injective him
    exact Nat.cast_injective (mul_right_cancel₀ hdir_s.ne' hmul)
  have hf_im_top : Tendsto (fun n : ℕ ↦ (f n).im) atTop atTop := by
    simp_rw [hf_im]
    exact Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hdir_s)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf_im_top.eventually (eventually_gt_atTop R))
  have hf_inf : (Set.range fun k : ℕ ↦ f (k + N)).Infinite :=
    Set.infinite_range_of_injective fun a b hab ↦ Nat.add_right_cancel (hf_inj hab)
  refine hf_inf.mono ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨?_, ⟨γ₀ ^ (((k + N : ℕ) : ℤ) * dir), rfl⟩⟩
  rw [mem_horoballAtInfty_iff]
  exact hN (k + N) (Nat.le_add_left N k)

private theorem isGeometricallyFinite_of_limitSet_subset_pair {Γ : Subgroup PSL(2, ℝ)}
    {ξ₁ ξ₂ : OnePoint ℝ} (hne : ξ₁ ≠ ξ₂) (hsub : limitSet Γ ⊆ {ξ₁, ξ₂}) :
    IsGeometricallyFinite Γ := by
  by_cases h1 : ξ₁ ∈ limitSet Γ
  · by_cases h2 : ξ₂ ∈ limitSet Γ
    · obtain ⟨g, rfl, rfl⟩ := exists_smul_zero_eq_and_smul_infty_eq hne.symm
      rw [← isGeometricallyFinite_conjSubgroup_iff g Γ]
      let Γ' := conjSubgroup g Γ
      have hlim' : limitSet Γ' = {∞, ((0 : ℝ) : OnePoint ℝ)} := by
        ext ξ
        rw [mem_limitSet_conjSubgroup_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        have hinj := MulAction.injective (β := OnePoint ℝ) g
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases hsub h with h' | h'
          · exact Or.inl (hinj h')
          · exact Or.inr (hinj h')
        · rcases h with rfl | rfl
          · exact h1
          · exact h2
      have hinf_mem : (∞ : OnePoint ℝ) ∈ limitSet Γ' := by
        rw [hlim']
        exact Set.mem_insert _ _
      have hzero_mem : ((0 : ℝ) : OnePoint ℝ) ∈ limitSet Γ' := by
        rw [hlim']
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      have hinf_Γ' : Set.Infinite (Γ' : Set PSL(2, ℝ)) :=
        infinite_of_nonempty_limitSet ⟨∞, hinf_mem⟩
      have hinf_type : Infinite Γ' := Set.infinite_coe_iff.mpr hinf_Γ'
      let target : Set (OnePoint ℝ) := {∞, ((0 : ℝ) : OnePoint ℝ)}
      have htarget_fin : target.Finite := (Set.finite_singleton _).insert _
      have htarget_finite : Finite target := htarget_fin.to_subtype
      let act_inf : Γ' → target := fun γ' ↦ ⟨(γ' : PSL(2, ℝ)) • (∞ : OnePoint ℝ), by
        have hm : (γ' : PSL(2, ℝ)) • (∞ : OnePoint ℝ) ∈ limitSet Γ' :=
          (smul_mem_limitSet_iff γ'.2 ∞).mpr hinf_mem
        rwa [hlim'] at hm⟩
      obtain ⟨y, hy_inf⟩ := Finite.exists_infinite_fiber act_inf
      have hy_set : (act_inf ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy_inf
      obtain ⟨γ₁, hγ₁_eq⟩ := hy_set.nonempty
      obtain ⟨γ₂, hγ₂_eq, hγ_ne⟩ := (hy_set.sdiff (Set.finite_singleton γ₁)).nonempty
      let γ₀ : Γ' := γ₁⁻¹ * γ₂
      have hγ₀_ne : γ₀ ≠ 1 := fun h ↦ hγ_ne (inv_mul_eq_one.mp h).symm
      have hγ₀_inf : (γ₀ : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = ∞ := by
        have h1_val : (γ₁ : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = y.1 := congrArg Subtype.val hγ₁_eq
        have h2_val : (γ₂ : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = y.1 := congrArg Subtype.val hγ₂_eq
        have heq : (γ₁ : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = (γ₂ : PSL(2, ℝ)) • (∞ : OnePoint ℝ) :=
          h1_val.trans h2_val.symm
        dsimp [γ₀]
        rw [mul_smul, ← heq, inv_smul_smul]
      have hγ₀_zero : (γ₀ : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) = (0 : ℝ) := by
        have hm : (γ₀ : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) ∈ limitSet Γ' :=
          (smul_mem_limitSet_iff γ₀.2 ((0 : ℝ) : OnePoint ℝ)).mpr hzero_mem
        rw [hlim', Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with hinf0 | h0
        · exfalso
          have hne0 : ((0 : ℝ) : OnePoint ℝ) ≠ ∞ := OnePoint.coe_ne_infty 0
          exact hne0 ((MulAction.injective (γ₀ : PSL(2, ℝ))) (hinf0.trans hγ₀_inf.symm))
        · exact h0
      obtain ⟨a, s, hγ₀_eq⟩ := exists_eq_upperRightHom_mul_dilation hγ₀_inf
      have ha0 : a = 0 := by
        have h1 := hγ₀_zero
        rw [hγ₀_eq, mul_smul, dilation_smul_zero, upperRightHom_smul_coe, zero_add] at h1
        exact OnePoint.coe_injective h1
      have hγ₀_dil : (γ₀ : PSL(2, ℝ)) = ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
        rw [hγ₀_eq, ha0, AddChar.map_zero_eq_one, one_mul]
      have hs0 : s ≠ 0 := by
        intro hs
        apply hγ₀_ne
        apply Subtype.ext
        rw [hγ₀_dil, hs, dilation_zero, QuotientGroup.mk_one]
        rfl
      have hinf_horo : (∞ : OnePoint ℝ) ∈ horocyclicLimitSet Γ' :=
        infty_mem_horocyclicLimitSet_of_dilation_mem hinf_mem hs0 (hγ₀_dil ▸ γ₀.2)
      have hzero_horo : ((0 : ℝ) : OnePoint ℝ) ∈ horocyclicLimitSet Γ' := by
        have hS0 : TauCeti.pslS • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := pslS_smul_infty
        rw [← hS0, ← mem_horocyclicLimitSet_conjSubgroup_iff]
        have hdil_neg :
            ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) ∈ conjSubgroup TauCeti.pslS Γ' := by
          have hconj :
              TauCeti.pslS * ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) * TauCeti.pslS⁻¹ =
                ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
            apply eq_of_smul_eq_smul (α := ℍ)
            intro z
            apply UpperHalfPlane.coe_injective
            simp only [mul_smul, TauCeti.pslS_inv, pslS_smul, ModularGroup.coe_S_smul,
              UpperHalfPlane.pslMk_smul, coe_dilation_smul, Real.exp_neg]
            field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne']
            push_cast
            rw [mul_comm (1 / _) (z : ℂ), mul_assoc,
              one_div_mul_cancel (Complex.exp_ne_zero _), mul_one]
          rw [mem_conjSubgroup_iff, hconj, ← hγ₀_dil]
          exact γ₀.2
        refine infty_mem_horocyclicLimitSet_of_dilation_mem ?_ (neg_ne_zero.mpr hs0) hdil_neg
        rw [mem_limitSet_conjSubgroup_iff, hS0]
        exact hzero_mem
      rw [isGeometricallyFinite_def]
      ext ξ
      rw [hlim', Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with rfl | rfl
        · exact Or.inl hinf_horo
        · exact Or.inl hzero_horo
      · rcases h with hh | hp
        · have hmem_lim : ξ ∈ limitSet Γ' := horocyclicLimitSet_subset_limitSet Γ' hh
          rwa [hlim', Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_lim
        · have hmem_lim : ξ ∈ limitSet Γ' := parabolicLimitSet_subset_limitSet Γ' hp
          rwa [hlim', Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_lim
    · exact isGeometricallyFinite_of_limitSet_subset_singleton fun ξ hξ ↦ by
        rcases hsub hξ with rfl | rfl
        · exact Set.mem_singleton _
        · exact absurd hξ h2
  · exact isGeometricallyFinite_of_limitSet_subset_singleton fun ξ hξ ↦ by
      rcases hsub hξ with rfl | rfl
      · exact absurd hξ h1
      · exact Set.mem_singleton _

/-- Any subgroup `Γ ≤ PSL(2, ℝ)` that is not geometrically finite is non-elementary
(`IsNonElementary Γ`, i.e., its limit set `Λ(Γ)` contains at least three distinct points). -/
theorem not_isGeometricallyFinite_isNonElementary (Γ : Subgroup PSL(2, ℝ))
    (hgf : ¬IsGeometricallyFinite Γ) : IsNonElementary Γ := by
  by_contra hne
  apply hgf
  by_cases hemp : (limitSet Γ).Nonempty
  · obtain ⟨ξ₁, hξ₁⟩ := hemp
    by_cases h2 : ∃ ξ₂ ∈ limitSet Γ, ξ₂ ≠ ξ₁
    · obtain ⟨ξ₂, hξ₂, hne12⟩ := h2
      refine isGeometricallyFinite_of_limitSet_subset_pair hne12 fun ξ₃ hξ₃ ↦ ?_
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      exact hne ⟨ξ₁, hξ₁, ξ₂, hξ₂, ξ₃, hξ₃, hne12.symm, Ne.symm hnot.2, Ne.symm hnot.1⟩
    · push Not at h2
      exact isGeometricallyFinite_of_limitSet_subset_singleton fun ξ hξ ↦
        Set.mem_singleton_iff.mpr (h2 ξ hξ)
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact isGeometricallyFinite_of_limitSet_subset_singleton (ξ₀ := ∞) (hemp ▸ Set.empty_subset _)

/-! ### Harmonic Conjugate Cross-Ratio and Geodesic Intersection Angle (Proposition 3.3) -/

/-- **Harmonic conjugate cross-ratio identity (Proposition 3.3)**: for distinct real points
`Q, P, Z` with `2 * Z - P - Q ≠ 0`, setting
`β = (P * Z + Q * Z - 2 * P * Q) / (2 * Z - P - Q)` yields `[Q; P; β; Z] = -1`. -/
theorem harmonicConjugateCrossRatio {P Q Z β : ℝ} (hPQ : P ≠ Q) (hPZ : P ≠ Z) (hQZ : Q ≠ Z)
    (hden : 2 * Z - P - Q ≠ 0) (hβ : β = (P * Z + Q * Z - 2 * P * Q) / (2 * Z - P - Q)) :
    crossRatio (Q : OnePoint ℝ) (P : OnePoint ℝ) (β : OnePoint ℝ) (Z : OnePoint ℝ) = -1 := by
  have hβ_mul : β * (2 * Z - P - Q) = P * Z + Q * Z - 2 * P * Q := by
    rw [hβ, div_mul_cancel₀ _ hden]
  have hPβ : P - β ≠ 0 := by
    intro h0
    have hβP : β = P := (sub_eq_zero.mp h0).symm
    have h1 : P * (2 * Z - P - Q) = P * Z + Q * Z - 2 * P * Q := by
      simpa [hβP] using hβ_mul
    have hfac : (P - Q) * (Z - P) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp hfac with hpq | hzp
    · exact hPQ (sub_eq_zero.mp hpq)
    · exact hPZ (sub_eq_zero.mp hzp).symm
  rw [crossRatio_coe_coe_coe_coe]
  have hQZ' : Q - Z ≠ 0 := sub_ne_zero.mpr hQZ
  have hnum : (Q - β) * (P - Z) = -((Q - Z) * (P - β)) := by
    apply mul_right_cancel₀ hden
    calc (Q - β) * (P - Z) * (2 * Z - P - Q)
        = (Q * (2 * Z - P - Q) - β * (2 * Z - P - Q)) * (P - Z) := by ring
      _ = (Q * (2 * Z - P - Q) - (P * Z + Q * Z - 2 * P * Q)) * (P - Z) := by rw [hβ_mul]
      _ = -((Q - Z) * (P * (2 * Z - P - Q) - (P * Z + Q * Z - 2 * P * Q))) := by ring
      _ = -((Q - Z) * (P * (2 * Z - P - Q) - β * (2 * Z - P - Q))) := by rw [hβ_mul]
      _ = -((Q - Z) * (P - β)) * (2 * Z - P - Q) := by ring
  rw [hnum, neg_div, div_self (mul_ne_zero hQZ' hPβ)]

/-- For `β < 0 < Z`, the ideal boundary points `(β; 0; Z; ∞)` are cyclically ordered. -/
theorem isCyclicallyOrdered_neg_zero_pos_infty {β Z : ℝ} (hβ : β < 0) (hZ : 0 < Z) :
    IsCyclicallyOrdered (β : OnePoint ℝ) ((0 : ℝ) : OnePoint ℝ) (Z : OnePoint ℝ) ∞ := by
  have hcr : (0 - Z) / (β - Z) = Z / (Z - β) := by
    rw [← neg_div_neg_eq]
    ring_nf
  refine ⟨?_, ?_, OnePoint.coe_ne_infty _, ?_, OnePoint.coe_ne_infty _, OnePoint.coe_ne_infty _,
    ?_, ?_⟩
  · exact fun h ↦ hβ.ne (OnePoint.coe_injective h)
  · exact fun h ↦ (lt_trans hβ hZ).ne (OnePoint.coe_injective h)
  · exact fun h ↦ hZ.ne (OnePoint.coe_injective h)
  · rw [crossRatio_coe_coe_infty_coe, hcr]
    exact div_pos hZ (sub_pos.mpr (lt_trans hβ hZ))
  · rw [crossRatio_coe_coe_infty_coe, hcr]
    exact (div_lt_one (sub_pos.mpr (lt_trans hβ hZ))).mpr (by linarith)

/-- **Geodesic intersection angle identity (Proposition 3.3)**: if the oriented geodesics
`geodesicLine g₁` (`(β, Z)`) and `geodesicLine g₂` (`(0, ∞)`) intersect at parameter `0` with
`β < 0 < Z`, then Lemma 2.3 (`crossRatio_eq_cos_geodesicAngle_add_one_div_two`) gives
`cos (geodesicAngle g₁ g₂) = 2 * [β; 0; ∞; Z] - 1 = (Z + β) / (Z - β) ∈ (-1, 1)`. -/
theorem cos_geodesicAngle_of_endpoints_neg_pos {g₁ g₂ : PSL(2, ℝ)} {β Z : ℝ}
    (hβ : β < 0) (hZ : 0 < Z) (h0 : geodesicLine g₁ 0 = geodesicLine g₂ 0)
    (hg₁0 : g₁ • ((0 : ℝ) : OnePoint ℝ) = (β : OnePoint ℝ))
    (hg₁_inf : g₁ • (∞ : OnePoint ℝ) = (Z : OnePoint ℝ))
    (hg₂0 : g₂ • ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ))
    (hg₂_inf : g₂ • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ)) :
    Real.cos (geodesicAngle g₁ g₂) = (Z + β) / (Z - β) ∧
      -1 < Real.cos (geodesicAngle g₁ g₂) ∧ Real.cos (geodesicAngle g₁ g₂) < 1 := by
  have hord : IsCyclicallyOrdered (g₁ • ((0 : ℝ) : OnePoint ℝ)) (g₂ • ((0 : ℝ) : OnePoint ℝ))
      (g₁ • (∞ : OnePoint ℝ)) (g₂ • (∞ : OnePoint ℝ)) := by
    rw [hg₁0, hg₂0, hg₁_inf, hg₂_inf]
    exact isCyclicallyOrdered_neg_zero_pos_infty hβ hZ
  have hcr := crossRatio_eq_cos_geodesicAngle_add_one_div_two h0 hord
  rw [hg₁0, hg₂0, hg₂_inf, hg₁_inf, crossRatio_coe_coe_infty_coe] at hcr
  have hZB : Z - β ≠ 0 := by linarith
  have hcos : Real.cos (geodesicAngle g₁ g₂) = (Z + β) / (Z - β) := by
    have h1 : (0 - Z) / (β - Z) = Z / (Z - β) := by
      rw [← neg_div_neg_eq]
      ring_nf
    rw [h1] at hcr
    have h2 : 2 * (Z / (Z - β)) - 1 = Real.cos (geodesicAngle g₁ g₂) := by linarith
    rw [← h2]
    field_simp [hZB]
    ring
  refine ⟨hcos, ?_, ?_⟩
  · rw [hcos, lt_div_iff₀ (by linarith)]
    linarith
  · rw [hcos, div_lt_one (by linarith)]
    linarith

/-- **Combined harmonic-conjugate and angle bound (Proposition 3.3)**: if `Q < 0 < Z`,
`β = (Q * Z) / (2 * Z - Q)` is the harmonic conjugate of `0` with respect to `(Q, Z)`
(`[Q; 0; β; Z] = -1`), and `g₁, g₂ : PSL(2, ℝ)` parameterize `(β, Z)` and `(0, ∞)` intersecting
at parameter `0`, then
`cos (geodesicAngle g₁ g₂) = 2 * [β; 0; ∞; Z] - 1 = (Z + β) / (Z - β) ∈ (-1, 1)`. -/
theorem proposition3_3_angle_in_open_unit_interval {Q Z β : ℝ} (hQ : Q < 0) (hZ : 0 < Z)
    (hβ : β = (Q * Z) / (2 * Z - Q)) {g₁ g₂ : PSL(2, ℝ)}
    (h0 : geodesicLine g₁ 0 = geodesicLine g₂ 0)
    (hg₁0 : g₁ • ((0 : ℝ) : OnePoint ℝ) = (β : OnePoint ℝ))
    (hg₁_inf : g₁ • (∞ : OnePoint ℝ) = (Z : OnePoint ℝ))
    (hg₂0 : g₂ • ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ))
    (hg₂_inf : g₂ • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ)) :
    crossRatio (Q : OnePoint ℝ) ((0 : ℝ) : OnePoint ℝ) (β : OnePoint ℝ) (Z : OnePoint ℝ) = -1 ∧
      Real.cos (geodesicAngle g₁ g₂) = (Z + β) / (Z - β) ∧
      -1 < Real.cos (geodesicAngle g₁ g₂) ∧ Real.cos (geodesicAngle g₁ g₂) < 1 := by
  have hden : 2 * Z - 0 - Q ≠ 0 := by linarith
  have hβ' : β = (0 * Z + Q * Z - 2 * 0 * Q) / (2 * Z - 0 - Q) := by
    rw [hβ]
    ring
  have hβ_neg : β < 0 := by
    rw [hβ]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hQ hZ) (by linarith)
  refine ⟨harmonicConjugateCrossRatio hQ.ne.symm hZ.ne (lt_trans hQ hZ).ne hden hβ',
    cos_geodesicAngle_of_endpoints_neg_pos hβ_neg hZ h0 hg₁0 hg₁_inf hg₂0 hg₂_inf⟩

/-- **Bottom-left convergence under bounded product (Proposition 3.3)**: along an
infinite-fineness geodesic ray `[i, ∞)`, if a sequence `A : ℕ → SL(2, ℝ)` satisfies the hypotheses
of Lemma 3.2 and `|A n 0 0 * A n 1 0|` is bounded, then `A n 1 0 → 0`. -/
theorem tendsto_bottomLeft_zero_of_bounded_mul (Γ : Subgroup PSL(2, ℝ))
    (hfin : rayAsymptoticFineness Γ 1 = ⊤)
    (A : ℕ → SL(2, ℝ)) (hA_mem : ∀ n, ((A n : PSL(2, ℝ))) ∈ Γ)
    (hA_ne : ∀ n, ((A n : PSL(2, ℝ))) ≠ 1)
    (hA_I : Tendsto (fun n ↦ upperHalfPlaneToSphere (((A n : PSL(2, ℝ))) • UpperHalfPlane.I))
      atTop (𝓝 (∞ : OnePoint ℂ)))
    {c d : ℝ}
    (hc : Tendsto (fun n ↦ A n 1 0) atTop (𝓝 c))
    (hd : Tendsto (fun n ↦ A n 1 1) atTop (𝓝 d))
    (hcd : 0 < c ^ 2 + d ^ 2)
    (ha_dich : (Tendsto (fun n ↦ |A n 0 0|) atTop atTop) ∨
      (∃ a : ℝ, Tendsto (fun n ↦ A n 0 0) atTop (𝓝 a)))
    (hbdd : ∃ C : ℝ, ∀ n, |A n 0 0 * A n 1 0| ≤ C) :
    Tendsto (fun n ↦ A n 1 0) atTop (𝓝 0) := by
  have ha_top := tendsto_abs_topLeft_atTop_of_infiniteFineness Γ hfin A hA_mem hA_ne hA_I
    hc hd hcd ha_dich
  obtain ⟨C, hC⟩ := hbdd
  have hc0 : c = 0 := by
    by_contra hc_ne
    have hc_abs : Tendsto (fun n ↦ |A n 1 0|) atTop (𝓝 |c|) :=
      (continuous_abs.tendsto c).comp hc
    have hev_c : ∀ᶠ n in atTop, |c| / 2 < |A n 1 0| :=
      hc_abs.eventually (Ioi_mem_nhds (half_lt_self (abs_pos.mpr hc_ne)))
    have hev_a : ∀ᶠ n in atTop, (max C 0 + 1) / (|c| / 2) < |A n 0 0| :=
      ha_top.eventually (eventually_gt_atTop _)
    obtain ⟨n, hnc, hna⟩ := (hev_c.and hev_a).exists
    have hmul1 : max C 0 + 1 < |A n 0 0| * (|c| / 2) :=
      (div_lt_iff₀ (half_pos (abs_pos.mpr hc_ne))).mp hna
    have hmul2 : |A n 0 0| * (|c| / 2) ≤ |A n 0 0| * |A n 1 0| :=
      mul_le_mul_of_nonneg_left hnc.le (abs_nonneg _)
    have habs_mul : |A n 0 0| * |A n 1 0| = |A n 0 0 * A n 1 0| := (abs_mul _ _).symm
    have hleC : |A n 0 0 * A n 1 0| ≤ max C 0 := le_trans (hC n) (le_max_left C 0)
    linarith
  rwa [hc0] at hc

/-! ### Main Dichotomy: Recurrence or Non-Minimality (Theorem 1.1) -/

/-- **Unconditional recurrence-or-non-minimality dichotomy**: for any discrete subgroup
`Γ ≤ PSL(2, ℝ)` and any `u : UnitTangentSurface Γ` whose horocycle orbit `horocycleOrbit Γ u` is
not closed, either `horocycleOrbit Γ u` is recurrent or `closure (horocycleOrbit Γ u)` is not
`h_ℝ`-minimal. -/
theorem isRecurrent_or_not_isHorocycleMinimal_of_not_isClosed (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] {u : UnitTangentSurface Γ}
    (hnot_closed : ¬IsClosed (horocycleOrbit Γ u)) :
    IsRecurrentHorocycleOrbit Γ u ∨ ¬IsHorocycleMinimal Γ (closure (horocycleOrbit Γ u)) := by
  by_cases hmin : IsHorocycleMinimal Γ (closure (horocycleOrbit Γ u))
  · left
    have hne_diff : (closure (horocycleOrbit Γ u) \ horocycleOrbit Γ u).Nonempty := by
      rw [Set.sdiff_nonempty]
      intro hsub
      apply hnot_closed
      have heq : horocycleOrbit Γ u = closure (horocycleOrbit Γ u) :=
        Subset.antisymm subset_closure hsub
      rw [heq]
      exact isClosed_closure
    obtain ⟨w, hw_cl, hw_not⟩ := hne_diff
    have hw_dense : closure (horocycleOrbit Γ w) = closure (horocycleOrbit Γ u) :=
      (isHorocycleMinimal_iff_closure_horocycleOrbit_eq.mp hmin).2.2.2 w hw_cl
    have hu_mem_w : u ∈ closure (horocycleOrbit Γ w) := by
      rw [hw_dense]
      exact subset_closure (self_mem_horocycleOrbit Γ u)
    have hsecond : SecondCountableTopology (UnitTangentSurface Γ) := by
      have := secondCountableTopology_psl2r
      exact (isOpenQuotientMap_unitTangentProj Γ).secondCountableTopology
    have hfirst : FirstCountableTopology (UnitTangentSurface Γ) := inferInstance
    obtain ⟨U, hU_anti, hU_basis⟩ := (nhds_basis_opens u).exists_antitone_subbasis
    let K : ℕ → Set (UnitTangentSurface Γ) := fun n ↦
      (fun s ↦ surfaceHorocycleFlow Γ s u) '' Set.Icc (-(n : ℝ)) (n : ℝ)
    have hK_closed (n : ℕ) : IsClosed (K n) := by
      have hcont : Continuous (fun s : ℝ ↦ surfaceHorocycleFlow Γ s u) :=
        (continuous_surfaceHorocycleFlow Γ).comp (continuous_id.prodMk continuous_const)
      exact (isCompact_Icc.image hcont).isClosed
    have hex_pt (n : ℕ) : ∃ s : ℝ, (n : ℝ) < |s| ∧ surfaceHorocycleFlow Γ s u ∈ U n := by
      have hnot_sub : ¬ (U n ∩ horocycleOrbit Γ u ⊆ K n) := by
        intro hsub
        have hopen : IsOpen (U n) := (hU_anti n).2
        have huU : u ∈ U n := (hU_anti n).1
        obtain ⟨_, htwU, t, rfl⟩ :=
          mem_closure_iff.mp hu_mem_w (U n) hopen huU
        have htw_cl : surfaceHorocycleFlow Γ t w ∈ closure (K n) := by
          rw [mem_closure_iff]
          intro W hWopen htwW
          have hf_cont : Continuous (surfaceHorocycleFlow Γ t) :=
            (continuous_surfaceHorocycleFlow Γ).comp (continuous_const.prodMk continuous_id)
          have hWU_open : IsOpen (W ∩ U n) := hWopen.inter hopen
          have hpre_open : IsOpen (surfaceHorocycleFlow Γ t ⁻¹' (W ∩ U n)) :=
            hWU_open.preimage hf_cont
          have hw_pre : w ∈ surfaceHorocycleFlow Γ t ⁻¹' (W ∩ U n) := ⟨htwW, htwU⟩
          obtain ⟨x, hx_pre, hx_orb⟩ :=
            mem_closure_iff.mp hw_cl (surfaceHorocycleFlow Γ t ⁻¹' (W ∩ U n)) hpre_open hw_pre
          refine ⟨surfaceHorocycleFlow Γ t x, hx_pre.1, hsub ⟨hx_pre.2, ?_⟩⟩
          exact surfaceHorocycleFlow_mem_horocycleOrbit hx_orb t
        rw [(hK_closed n).closure_eq] at htw_cl
        obtain ⟨r, -, hr_eq⟩ := htw_cl
        apply hw_not
        have hback : w = surfaceHorocycleFlow Γ (-t) (surfaceHorocycleFlow Γ t w) := by
          rw [← surfaceHorocycleFlow_add, add_neg_cancel, surfaceHorocycleFlow_zero]
        rw [hback, ← hr_eq, ← surfaceHorocycleFlow_add]
        exact ⟨r + (-t), rfl⟩
      rw [Set.not_subset] at hnot_sub
      obtain ⟨y, ⟨hyU, s, rfl⟩, hyK⟩ := hnot_sub
      refine ⟨s, ?_, hyU⟩
      by_contra hle
      rw [not_lt] at hle
      exact hyK ⟨s, abs_le.mp hle, rfl⟩
    choose s hs_abs hs_U using hex_pt
    refine ⟨s, ?_, ?_⟩
    · rw [tendsto_atTop]
      intro B
      obtain ⟨N, hN⟩ := exists_nat_gt B
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      exact le_of_lt (lt_of_lt_of_le hN (le_trans (Nat.cast_le.mpr hn) (hs_abs n).le))
    · rw [hU_basis.tendsto_right_iff]
      intro k _
      exact eventually_atTop.mpr ⟨k, fun n hn ↦ (hU_basis.antitone hn) (hs_U n)⟩
  · exact Or.inr hmin

/-- **Main dichotomy at the base vector `u₀ = unitTangentProj Γ 1` (Theorem 1.1)**:
if `Γ ≤ PSL(2, ℝ)` is discrete (`[DiscreteTopology Γ]`) and `u₀ = unitTangentProj Γ 1` has an
irregular horocycle orbit (`IsIrregularHorocycleOrbit Γ u₀`), then either `h_ℝ(u₀)` is recurrent
or `closure (h_ℝ(u₀))` is not `h_ℝ`-minimal. Proved unconditionally for all discrete `Γ ≤ PSL(2, ℝ)`
(generalizing the source's torsion-free, geometric-infiniteness, and infinite-fineness assumptions,
which are all simultaneously inhabited on `schottkyGroup` in `SchottkyWitness`). -/
theorem mainTheorem_dichotomy_one (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (hirr : IsIrregularHorocycleOrbit Γ (unitTangentProj Γ 1)) :
    IsRecurrentHorocycleOrbit Γ (unitTangentProj Γ 1) ∨
      ¬IsHorocycleMinimal Γ (closure (horocycleOrbit Γ (unitTangentProj Γ 1))) :=
  isRecurrent_or_not_isHorocycleMinimal_of_not_isClosed Γ hirr.2.1

/-- **Main dichotomy for general irregular horocycle orbits (Theorem 1.1)**:
for any discrete subgroup `Γ ≤ PSL(2, ℝ)` (`[DiscreteTopology Γ]`) and any `gu : PSL(2, ℝ)` whose
projection `u₀ = unitTangentProj Γ gu` has an irregular horocycle orbit
(`IsIrregularHorocycleOrbit Γ u₀`), either `h_ℝ(u₀)` is recurrent or `closure (h_ℝ(u₀))` is not
`h_ℝ`-minimal. Proved unconditionally for all discrete `Γ ≤ PSL(2, ℝ)` (generalizing the source's
torsion-free, geometric-infiniteness, and infinite-fineness assumptions, which are all
simultaneously inhabited on `schottkyGroup` in `SchottkyWitness`). -/
theorem mainTheorem_dichotomy (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (gu : PSL(2, ℝ))
    (hirr : IsIrregularHorocycleOrbit Γ (unitTangentProj Γ gu)) :
    IsRecurrentHorocycleOrbit Γ (unitTangentProj Γ gu) ∨
      ¬IsHorocycleMinimal Γ (closure (horocycleOrbit Γ (unitTangentProj Γ gu))) :=
  isRecurrent_or_not_isHorocycleMinimal_of_not_isClosed Γ hirr.2.1

end Papers.arxiv_2512_13519
