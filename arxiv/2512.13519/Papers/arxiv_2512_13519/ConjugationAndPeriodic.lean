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

public import Papers.arxiv_2512_13519.HorocycleConvergence

import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.Complex.Fuchsian.ProperAction
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Height
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Periodic Horocycle Orbits, Conjugation Invariance, and Non-Recurrence of Closed Orbits

This module formalizes the definition of non-elementary Fuchsian groups `IsNonElementary Γ`,
the correspondence between periodic horocycle orbits and parabolic limit points `Λ_p(Γ)`, the
closedness and non-periodicity of horocycle orbits over discrete limit points `Λ_d(Γ)`, Baire
category non-recurrence of closed non-periodic orbits, and conjugation invariance of limit sets
and horocycle orbit closures from Masseye Gaye and Amadou Sy, *R\'ecurrence ou non minimalit\'e des
adh\'erences des orbites irr\'eguli\`eres du flot horocyclique de finesse infinie*
(`arXiv:2512.13519v2`, `Minimality.tex`, Section 2.4).

## Main declarations

* `Papers.arxiv_2512_13519.IsNonElementary`, `Papers.arxiv_2512_13519.isNonElementary_def`:
  non-elementarity of `Γ ≤ PSL(2, ℝ)` (`|Λ(Γ)| ≥ 3`).
* `Papers.arxiv_2512_13519.isPeriodicHorocycleOrbit_iff`: periodic horocycle orbits correspond
  to `g • ∞ ∈ Λ_p(Γ)` (Section 2.4).
* `Papers.arxiv_2512_13519.isClosedNonPeriodicHorocycleOrbit_of_mem_discreteLimitSet`:
  orbits with `g • ∞ ∈ Λ_d(Γ)` are closed and non-periodic (Section 2.4).
* `Papers.arxiv_2512_13519.not_isRecurrentHorocycleOrbit_of_isClosedNonPeriodic`: closed
  non-periodic horocycle orbits are never recurrent.
* `Papers.arxiv_2512_13519.conjSubgroup`,
  `Papers.arxiv_2512_13519.discreteTopology_conjSubgroup`,
  `Papers.arxiv_2512_13519.mem_limitSet_conjSubgroup_iff`,
  `Papers.arxiv_2512_13519.isNonElementary_conjSubgroup`,
  `Papers.arxiv_2512_13519.infty_mem_horocyclicLimitSet_conjSubgroup`,
  `Papers.arxiv_2512_13519.isDenseHorocycleOrbit_conjSubgroup_iff`: conjugation invariance
  under `g⁻¹ * Γ * g`.

## Source correspondence

* `Minimality.tex` (`arXiv:2512.13519v2`):
  - Section 2.4: `IsNonElementary`, `isPeriodicHorocycleOrbit_iff`,
    `isClosedNonPeriodicHorocycleOrbit_of_mem_discreteLimitSet`, conjugation reduction to `g = 1`.
-/

public section

noncomputable section

open Bornology Filter Matrix MulAction OnePoint Set Topology UpperHalfPlane
open Matrix.ProjectiveSpecialLinearGroup (upperRightHom upperRightHom_smul_coe
  upperRightHom_smul_infty mk_smul_infty_eq_infty_iff mk_smul_infty_eq_coe_iff
  IsParabolic isParabolic_upperRightHom_iff isParabolic_iff_exists_eq_upperRightHom)
open TauCeti.UpperHalfPlane (geodesicLine geodesicLine_zero upperRightHom_smul)
open scoped MatrixGroups OnePoint Pointwise Topology

namespace Papers.arxiv_2512_13519

/-! ### Non-Elementary Subgroups and Periodic Orbits -/

/-- A subgroup `Γ ≤ PSL(2, ℝ)` is non-elementary when its limit set `Λ(Γ)` contains at least
three distinct ideal points. -/
@[expose] def IsNonElementary (Γ : Subgroup PSL(2, ℝ)) : Prop :=
  ∃ a ∈ limitSet Γ, ∃ b ∈ limitSet Γ, ∃ c ∈ limitSet Γ, a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- Unfolding equation for `IsNonElementary`. -/
theorem isNonElementary_def (Γ : Subgroup PSL(2, ℝ)) :
    IsNonElementary Γ ↔
      ∃ a ∈ limitSet Γ, ∃ b ∈ limitSet Γ, ∃ c ∈ limitSet Γ, a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  Iff.rfl

/-- Every conjugate `g * upperRightHom (n * T) * g⁻¹` (`T ≠ 0`) drives `I` to `g • ∞` in
`OnePoint ℂ` as `n → ∞`. -/
private theorem tendsto_conj_upperRightHom_smul_I (g : PSL(2, ℝ)) {T : ℝ} (hT : T ≠ 0) :
    Tendsto (fun n : ℕ ↦
        upperHalfPlaneToSphere ((g * upperRightHom ((n : ℝ) * T) * g⁻¹) • UpperHalfPlane.I))
      atTop (𝓝 (boundaryPointToSphere (g • (∞ : OnePoint ℝ)))) := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  let z₀ : ℍ := (A : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I
  let w : ℕ → ℍ := fun n ↦ ((n : ℝ) * T) +ᵥ z₀
  have hw_eq (n : ℕ) :
      (((A : PSL(2, ℝ)) * upperRightHom ((n : ℝ) * T) * (A : PSL(2, ℝ))⁻¹) • UpperHalfPlane.I) =
        (A : PSL(2, ℝ)) • w n := by
    simp [w, z₀, mul_smul, upperRightHom_smul]
  simp_rw [hw_eq]
  have hw_norm : Tendsto (fun n : ℕ ↦ ‖(w n : ℂ)‖) atTop atTop := by
    rw [tendsto_atTop]
    intro R
    have hmul_top : Tendsto (fun n : ℕ ↦ |(n : ℝ) * T|) atTop atTop := by
      have heq : (fun n : ℕ ↦ |(n : ℝ) * T|) = fun n : ℕ ↦ (n : ℝ) * |T| := by
        ext n
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      rw [heq]
      exact tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.mpr hT)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hmul_top.eventually (eventually_gt_atTop (R + |z₀.re|)))
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hre : ((w n : ℂ)).re = (n : ℝ) * T + z₀.re := by simp [w]
    have habs_re : |((w n : ℂ)).re| ≤ ‖(w n : ℂ)‖ := Complex.abs_re_le_norm _
    have htri := abs_sub_abs_le_abs_sub ((n : ℝ) * T) (-z₀.re)
    rw [sub_neg_eq_add, abs_neg, ← hre] at htri
    linarith [hN n hn]
  exact tendsto_upperHalfPlaneToSphere_smul (A : PSL(2, ℝ))
    (tendsto_upperHalfPlaneToSphere_of_norm_atTop hw_norm)

/-- **Periodic horocycle orbits correspond to parabolic limit points (Section 2.4)**: for any
subgroup `Γ ≤ PSL(2, ℝ)` and `g : PSL(2, ℝ)`, `horocycleOrbit Γ (unitTangentProj Γ g)` is
periodic if and only if `g • ∞ ∈ Λ_p(Γ)`. -/
theorem isPeriodicHorocycleOrbit_iff (Γ : Subgroup PSL(2, ℝ)) (g : PSL(2, ℝ)) :
    IsPeriodicHorocycleOrbit Γ (unitTangentProj Γ g) ↔
      g • (∞ : OnePoint ℝ) ∈ parabolicLimitSet Γ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨T, hT, hper⟩
    rw [surfaceHorocycleFlow_unitTangentProj, unitTangentProj_eq_iff, horocycleFlow_def] at hper
    obtain ⟨γ, hγ⟩ := hper
    have hγ_eq : (γ : PSL(2, ℝ)) = g * upperRightHom T * g⁻¹ := by
      rw [← hγ]
      group
    refine ⟨?_, γ, ?_, ?_⟩
    · rw [mem_limitSet_iff, mem_closure_iff_seq_limit]
      refine ⟨fun n : ℕ ↦ upperHalfPlaneToSphere (((γ ^ n : Γ) : PSL(2, ℝ)) • UpperHalfPlane.I),
        fun n ↦ ⟨γ ^ n, rfl⟩, ?_⟩
      refine (tendsto_conj_upperRightHom_smul_I g hT).congr fun n ↦ ?_
      congr 1
      have hpow : ((γ ^ n : Γ) : PSL(2, ℝ)) = g * upperRightHom ((n : ℝ) * T) * g⁻¹ := by
        have h := Matrix.ProjectiveSpecialLinearGroup.mul_zpow_mul_inv_eq_upperRightHom
          (σ := g⁻¹) (γ := (γ : PSL(2, ℝ))) (w := T) (by rw [hγ_eq]; group) (n : ℤ)
        simp only [zpow_natCast, Int.cast_natCast, inv_inv] at h
        rw [Subgroup.coe_pow, ← h]
        group
      rw [hpow]
    · rw [hγ_eq]
      exact (Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff g (upperRightHom T)).mpr
        (isParabolic_upperRightHom_iff.mpr hT)
    · rw [hγ_eq, mul_smul, mul_smul, inv_smul_smul, upperRightHom_smul_infty]
  · rintro ⟨_, γ, hpar, hfix⟩
    have hconj_fix : (g⁻¹ * (γ : PSL(2, ℝ)) * g) • (∞ : OnePoint ℝ) = ∞ := by
      rw [mul_smul, mul_smul, hfix, inv_smul_smul]
    have hconj_par : IsParabolic (g⁻¹ * (γ : PSL(2, ℝ)) * g) :=
      (Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff' g (γ : PSL(2, ℝ))).mpr hpar
    obtain ⟨T, hT, hT_eq⟩ := (isParabolic_iff_exists_eq_upperRightHom hconj_fix).mp hconj_par
    refine ⟨T, hT, ?_⟩
    rw [surfaceHorocycleFlow_unitTangentProj, unitTangentProj_eq_iff, horocycleFlow_def]
    refine ⟨γ, ?_⟩
    rw [← hT_eq]
    group

/-- If `g • ∞` is a discrete limit point of a discrete subgroup `Γ ≤ PSL(2, ℝ)`, then the
horocycle orbit of `unitTangentProj Γ g` is closed and non-periodic. -/
theorem isClosedNonPeriodicHorocycleOrbit_of_mem_discreteLimitSet (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] {g : PSL(2, ℝ)} (hd : g • (∞ : OnePoint ℝ) ∈ discreteLimitSet Γ) :
    IsClosedNonPeriodicHorocycleOrbit Γ (unitTangentProj Γ g) := by
  classical
  have := secondCountableTopology_psl2r
  have := (isOpenQuotientMap_unitTangentProj Γ).secondCountableTopology
  refine ⟨?_, ?_⟩
  · rw [← isSeqClosed_iff_isClosed]
    intro v_seq v hv_mem hv_lim
    obtain ⟨gv, rfl⟩ := unitTangentProj_surjective Γ v
    have hv_cl : unitTangentProj Γ gv ∈ closure (horocycleOrbit Γ (unitTangentProj Γ g)) :=
      isClosed_closure.mem_of_tendsto hv_lim
        (Eventually.of_forall fun n ↦ subset_closure (hv_mem n))
    obtain ⟨γ, h_inf, h_bus⟩ :=
      (mem_closure_horocycleOrbit_iff Γ rfl rfl).mp hv_cl
    let L := busemannCocycle (gv • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine gv 0)
    have h_im_lim : Tendsto (fun n ↦ (g⁻¹ • ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)).im)
        atTop (𝓝 (Real.exp (-L))) := by
      have hlog : Tendsto
          (fun n ↦ -Real.log ((g⁻¹ • ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)).im))
          atTop (𝓝 L) := by
        refine h_bus.congr fun n ↦ ?_
        have h1 : geodesicLine g 0 = g • UpperHalfPlane.I := geodesicLine_zero g
        have h2 : ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) =
            g • (g⁻¹ • ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)) := (smul_inv_smul g _).symm
        rw [h1]
        conv_lhs => rw [h2]
        rw [busemannCocycle_smul, busemannCocycle_infty, UpperHalfPlane.I_im, one_div, Real.log_inv]
      have hexp := (Real.continuous_exp.tendsto (-L)).comp hlog.neg
      refine hexp.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [neg_neg, Real.exp_log (g⁻¹ • ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)).im_pos]
    have hR : 0 < Real.exp (-L) / 2 := half_pos (Real.exp_pos (-L))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h_im_lim.eventually
      (Ioi_mem_nhds (half_lt_self (Real.exp_pos (-L)))))
    let O : Set ℍ := g • horoballAtInfty (Real.exp (-L) / 2)
    have hO : IsOpenHoroballAt (g • (∞ : OnePoint ℝ)) O :=
      (isOpenHoroballAt_def _ _).mpr ⟨g, rfl, Real.exp (-L) / 2, hR, rfl⟩
    have hO_fin : (O ∩ Set.range (fun α : Γ ↦ (α : PSL(2, ℝ)) • UpperHalfPlane.I)).Finite :=
      hd.2 O hO
    let S : Set ℍ := O ∩ Set.range (fun α : Γ ↦ (α : PSL(2, ℝ)) • UpperHalfPlane.I)
    have hS_type : Finite S := hO_fin.to_subtype
    have hmem_S (k : ℕ) : ((γ (k + N) : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) ∈ S := by
      refine ⟨?_, ⟨(γ (k + N))⁻¹, rfl⟩⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem, mem_horoballAtInfty_iff]
      exact hN (k + N) (Nat.le_add_left N k)
    obtain ⟨⟨z₀, _⟩, hfreq⟩ := Finite.exists_infinite_fiber fun k ↦ (⟨_, hmem_S k⟩ : S)
    have hfreq' : Set.Infinite {k : ℕ | ((γ (k + N) : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) = z₀} :=
      (Set.infinite_coe_iff.mp hfreq).mono fun k hk ↦ congrArg Subtype.val hk
    let φ : ℕ → ℕ := Nat.rec (Classical.choose hfreq'.nonempty)
      fun _ prev ↦ Classical.choose (hfreq'.exists_gt prev)
    have hφ_mono : StrictMono φ :=
      strictMono_nat_of_lt_succ fun m ↦ (Classical.choose_spec (hfreq'.exists_gt (φ m))).2
    have hφ_eq (m : ℕ) : ((γ (φ m + N) : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) = z₀ := by
      cases m with
      | zero => exact Classical.choose_spec hfreq'.nonempty
      | succ m => exact (Classical.choose_spec (hfreq'.exists_gt (φ m))).1
    let α₀ : Γ := γ (φ 0 + N)
    have hstab_fin : Set.Finite (MulAction.stabilizer Γ UpperHalfPlane.I : Set Γ) := by
      have := ProperlyDiscontinuousSMul.finite_disjoint_inter_image
        (Γ := Γ) (T := ℍ) (isCompact_singleton (x := UpperHalfPlane.I))
        (isCompact_singleton (x := UpperHalfPlane.I))
      refine this.subset fun α hα ↦ ?_
      rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff] at hα
      exact ⟨UpperHalfPlane.I, ⟨UpperHalfPlane.I, rfl, hα⟩, rfl⟩
    have hstab_type : Finite (MulAction.stabilizer Γ UpperHalfPlane.I) := hstab_fin.to_subtype
    have hmem_stab (m : ℕ) : α₀ * (γ (φ m + N))⁻¹ ∈ MulAction.stabilizer Γ UpperHalfPlane.I := by
      rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, Subgroup.coe_mul, mul_smul]
      change (α₀ : PSL(2, ℝ)) • ((γ (φ m + N) : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) =
        UpperHalfPlane.I
      rw [hφ_eq m, ← hφ_eq 0]
      exact smul_inv_smul _ _
    obtain ⟨⟨β, _⟩, hfreq_g⟩ := Finite.exists_infinite_fiber fun m ↦ (⟨_, hmem_stab m⟩ :
      MulAction.stabilizer Γ UpperHalfPlane.I)
    have hfreq_g' : Set.Infinite {m : ℕ | α₀ * (γ (φ m + N))⁻¹ = β} :=
      (Set.infinite_coe_iff.mp hfreq_g).mono fun m hm ↦ congrArg Subtype.val hm
    obtain ⟨m₀, hm₀⟩ := hfreq_g'.nonempty
    let γ₀ : Γ := β⁻¹ * α₀
    have hγ₀_eq : ∀ m ∈ {m : ℕ | α₀ * (γ (φ m + N))⁻¹ = β}, γ (φ m + N) = γ₀ := by
      intro m hm
      dsimp [γ₀]
      rw [← hm]
      group
    have hγ₀_inf : (γ₀ : PSL(2, ℝ)) • (g • (∞ : OnePoint ℝ)) = gv • (∞ : OnePoint ℝ) := by
      let ψ : ℕ → ℕ := Nat.rec m₀ fun _ prev ↦ Classical.choose (hfreq_g'.exists_gt prev)
      have hψ_mono : StrictMono ψ :=
        strictMono_nat_of_lt_succ fun j ↦ (Classical.choose_spec (hfreq_g'.exists_gt (ψ j))).2
      have hψ_mem (j : ℕ) : ψ j ∈ {m : ℕ | α₀ * (γ (φ m + N))⁻¹ = β} := by
        cases j with
        | zero => exact hm₀
        | succ j => exact (Classical.choose_spec (hfreq_g'.exists_gt (ψ j))).1
      have hsub_lim : Tendsto (fun j ↦ (γ (φ (ψ j) + N) : PSL(2, ℝ)) • (g • (∞ : OnePoint ℝ)))
          atTop (𝓝 (gv • (∞ : OnePoint ℝ))) :=
        h_inf.comp ((hφ_mono.comp hψ_mono).add_const N).tendsto_atTop
      have hconst_lim : Tendsto (fun _ : ℕ ↦ (γ₀ : PSL(2, ℝ)) • (g • (∞ : OnePoint ℝ)))
          atTop (𝓝 ((γ₀ : PSL(2, ℝ)) • (g • (∞ : OnePoint ℝ)))) := tendsto_const_nhds
      have hsub_eq : Tendsto (fun _ : ℕ ↦ (γ₀ : PSL(2, ℝ)) • (g • (∞ : OnePoint ℝ)))
          atTop (𝓝 (gv • (∞ : OnePoint ℝ))) :=
        hsub_lim.congr fun j ↦ by rw [hγ₀_eq (ψ j) (hψ_mem j)]
      exact tendsto_nhds_unique hconst_lim hsub_eq
    have hγ₀_bus :
        busemannCocycle (g • (∞ : OnePoint ℝ)) ((γ₀ : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)
          (geodesicLine g 0) = L := by
      let ψ : ℕ → ℕ := Nat.rec m₀ fun _ prev ↦ Classical.choose (hfreq_g'.exists_gt prev)
      have hψ_mono : StrictMono ψ :=
        strictMono_nat_of_lt_succ fun j ↦ (Classical.choose_spec (hfreq_g'.exists_gt (ψ j))).2
      have hψ_mem (j : ℕ) : ψ j ∈ {m : ℕ | α₀ * (γ (φ m + N))⁻¹ = β} := by
        cases j with
        | zero => exact hm₀
        | succ j => exact (Classical.choose_spec (hfreq_g'.exists_gt (ψ j))).1
      have hsub_lim : Tendsto (fun j ↦ busemannCocycle (g • (∞ : OnePoint ℝ))
          ((γ (φ (ψ j) + N) : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) (geodesicLine g 0)) atTop (𝓝 L) :=
        h_bus.comp ((hφ_mono.comp hψ_mono).add_const N).tendsto_atTop
      have hsub_eq : Tendsto (fun _ : ℕ ↦ busemannCocycle (g • (∞ : OnePoint ℝ))
          ((γ₀ : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) (geodesicLine g 0)) atTop (𝓝 L) :=
        hsub_lim.congr fun j ↦ by rw [hγ₀_eq (ψ j) (hψ_mem j)]
      exact tendsto_nhds_unique tendsto_const_nhds hsub_eq
    have h_range : ((γ₀ : PSL(2, ℝ)) * g) ∈ Set.range (fun s ↦ horocycleFlow s gv) := by
      rw [mem_range_horocycleFlow_iff]
      refine ⟨by rw [mul_smul, hγ₀_inf], ?_⟩
      have h1 : geodesicLine ((γ₀ : PSL(2, ℝ)) * g) 0 = (γ₀ : PSL(2, ℝ)) • geodesicLine g 0 := by
        rw [geodesicLine_zero, geodesicLine_zero, mul_smul]
      have h2 : UpperHalfPlane.I = (γ₀ : PSL(2, ℝ)) • ((γ₀ : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) :=
        (smul_inv_smul _ _).symm
      have h3 : busemannCocycle (gv • (∞ : OnePoint ℝ)) UpperHalfPlane.I
          (geodesicLine ((γ₀ : PSL(2, ℝ)) * g) 0) = L := by
        rw [← hγ₀_inf, h1]
        conv_lhs => rw [h2]
        rw [busemannCocycle_smul, hγ₀_bus]
      have hadd := busemannCocycle_add (gv • (∞ : OnePoint ℝ)) UpperHalfPlane.I
        (geodesicLine ((γ₀ : PSL(2, ℝ)) * g) 0) (geodesicLine gv 0)
      rw [h3] at hadd
      dsimp [L] at hadd
      linarith
    obtain ⟨s₀, hs₀⟩ := h_range
    dsimp only at hs₀
    rw [horocycleFlow_def] at hs₀
    refine ⟨-s₀, ?_⟩
    dsimp only
    rw [surfaceHorocycleFlow_unitTangentProj, unitTangentProj_eq_iff, horocycleFlow_def]
    refine ⟨γ₀⁻¹, ?_⟩
    have hgv : (γ₀ : PSL(2, ℝ)) * g * upperRightHom (-s₀) = gv := by
      rw [← hs₀, mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel,
        AddChar.map_zero_eq_one, mul_one]
    simp only [Subgroup.coe_inv, ← hgv]
    group
  · intro hper
    rw [isPeriodicHorocycleOrbit_iff] at hper
    exact (Set.disjoint_left.mp (disjoint_parabolicLimitSet_discreteLimitSet Γ)) hper hd

/-! ### Non-Recurrence of Closed Non-Periodic Orbits and Conjugation Reduction -/

/-- A closed non-periodic horocycle orbit in a discrete quotient is never recurrent (via the
Baire category theorem on the closed orbit). -/
theorem not_isRecurrentHorocycleOrbit_of_isClosedNonPeriodic (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] {u : UnitTangentSurface Γ}
    (hcl : IsClosedNonPeriodicHorocycleOrbit Γ u) :
    ¬ IsRecurrentHorocycleOrbit Γ u := by
  rintro ⟨s, hs_top, hs_lim⟩
  obtain ⟨hclosed, hnonper⟩ := hcl
  have hdet_cont :
      Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
    fun_prop
  have hSL_closed : IsClosed {A : Matrix (Fin 2) (Fin 2) ℝ | A.det = 1} := by
    have heq : {A : Matrix (Fin 2) (Fin 2) ℝ | A.det = 1} =
        (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0 * A 1 1 - A 0 1 * A 1 0) ⁻¹' {1} := by
      ext A
      simp [Matrix.det_fin_two]
    rw [heq]
    exact isClosed_singleton.preimage hdet_cont
  have : LocallyCompactSpace (Fin 2 → ℝ) := Pi.locallyCompactSpace_of_finite
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) := Pi.locallyCompactSpace_of_finite
  have : LocallyCompactSpace SL(2, ℝ) := hSL_closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : LocallyCompactSpace PSL(2, ℝ) := QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace
  have := (isOpenQuotientMap_unitTangentProj Γ).locallyCompactSpace
  have := t2Space_unitTangentSurface Γ
  let F := horocycleOrbit Γ u
  have hF_loc : LocallyCompactSpace F := hclosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hF_t2 : T2Space F := inferInstance
  have hF_baire : BaireSpace F := BaireSpace.of_t2Space_locallyCompactSpace
  have : Nonempty F := ⟨⟨u, self_mem_horocycleOrbit Γ u⟩⟩
  let K : ℕ → Set F := fun n ↦
    (fun t : ℝ ↦ (⟨surfaceHorocycleFlow Γ t u, ⟨t, rfl⟩⟩ : F)) '' Metric.closedBall (0 : ℝ) n
  have hK_closed (n : ℕ) : IsClosed (K n) := by
    have hcont : Continuous (fun t : ℝ ↦ (⟨surfaceHorocycleFlow Γ t u, ⟨t, rfl⟩⟩ : F)) :=
      Continuous.subtype_mk
        ((continuous_surfaceHorocycleFlow Γ).comp (continuous_id.prodMk continuous_const)) _
    exact ((isCompact_closedBall (0 : ℝ) n).image hcont).isClosed
  have hK_union : (⋃ n : ℕ, K n) = Set.univ := by
    ext ⟨v, t, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, K, Set.mem_image, Metric.mem_closedBall,
      dist_zero_right, Real.norm_eq_abs]
    obtain ⟨n, hn⟩ := exists_nat_ge |t|
    exact ⟨n, t, hn, rfl⟩
  have hnot_all_nd : ¬ ∀ n : ℕ, IsNowhereDense (K n) := by
    intro hnd
    have hemp := interior_iUnion_eq_empty_of_isClosed_nat hK_closed hnd
    rw [hK_union, interior_univ] at hemp
    exact Set.univ_nonempty.ne_empty hemp
  push Not at hnot_all_nd
  obtain ⟨N, hN_nd⟩ := hnot_all_nd
  rw [IsNowhereDense, (hK_closed N).closure_eq] at hN_nd
  obtain ⟨y₀, hy₀_int⟩ := Set.nonempty_iff_ne_empty.mpr hN_nd
  obtain ⟨t₀, ht₀_ball, hy₀_eq⟩ := interior_subset hy₀_int
  rw [mem_interior_iff_mem_nhds, nhds_subtype_eq_comap] at hy₀_int
  obtain ⟨U, hU_nhds, hU_sub⟩ := Filter.mem_comap.mp hy₀_int
  let shift : UnitTangentSurface Γ → UnitTangentSurface Γ := surfaceHorocycleFlow Γ t₀
  have hshift_cont : Continuous shift :=
    (continuous_surfaceHorocycleFlow Γ).comp (continuous_const.prodMk continuous_id)
  have hshift_u : shift u = y₀.1 := congrArg Subtype.val hy₀_eq
  have hV_nhds : shift ⁻¹' U ∈ 𝓝 u :=
    hshift_cont.continuousAt.preimage_mem_nhds (by rwa [hshift_u])
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hs_lim.eventually hV_nhds)
  have h_inj : Function.Injective (fun t : ℝ ↦ surfaceHorocycleFlow Γ t u) := by
    intro t₁ t₂ heq
    dsimp only at heq
    by_contra hne
    apply hnonper
    refine ⟨t₁ - t₂, sub_ne_zero.mpr hne, ?_⟩
    rw [sub_eq_add_neg, surfaceHorocycleFlow_add, heq, ← surfaceHorocycleFlow_add,
      add_neg_cancel, surfaceHorocycleFlow_zero]
  have h_s_bdd : ∀ n ≥ M, |s n| ≤ (N : ℝ) + |t₀| := by
    intro n hn
    have hmem : (⟨surfaceHorocycleFlow Γ (s n + t₀) u, ⟨s n + t₀, rfl⟩⟩ : F) ∈ K N := by
      apply hU_sub
      have h1 : shift (surfaceHorocycleFlow Γ (s n) u) ∈ U := hM n hn
      dsimp [shift] at h1
      rwa [← surfaceHorocycleFlow_add] at h1
    obtain ⟨t, ht_ball, ht_eq⟩ := hmem
    have hteq : t = s n + t₀ := h_inj (congrArg Subtype.val ht_eq)
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht_ball
    have htri := abs_sub_abs_le_abs_sub (s n) (-t₀)
    rw [sub_neg_eq_add, abs_neg, ← hteq] at htri
    linarith
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((hs_top.eventually (eventually_gt_atTop ((N : ℝ) + |t₀|))).and (eventually_ge_atTop M))
  exact not_lt.mpr (h_s_bdd n (hn n le_rfl).2) (hn n le_rfl).1

/-- Conjugate subgroup `g⁻¹ * Γ * g = {h : PSL(2, ℝ) | g * h * g⁻¹ ∈ Γ}`. -/
@[expose] def conjSubgroup (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) : Subgroup PSL(2, ℝ) where
  carrier := {h : PSL(2, ℝ) | g * h * g⁻¹ ∈ Γ}
  mul_mem' {a b} ha hb := by
    change g * (a * b) * g⁻¹ ∈ Γ
    have hmul : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
    rw [hmul]
    exact Γ.mul_mem ha hb
  one_mem' := by
    change g * 1 * g⁻¹ ∈ Γ
    simp
  inv_mem' {a} ha := by
    change g * a⁻¹ * g⁻¹ ∈ Γ
    have hinv : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
    rw [hinv]
    exact Γ.inv_mem ha

/-- Membership characterization for the conjugated subgroup `conjSubgroup g Γ = g⁻¹ * Γ * g`. -/
@[simp]
theorem mem_conjSubgroup_iff {g : PSL(2, ℝ)} {Γ : Subgroup PSL(2, ℝ)} {h : PSL(2, ℝ)} :
    h ∈ conjSubgroup g Γ ↔ g * h * g⁻¹ ∈ Γ :=
  Iff.rfl

/-- Conjugation by `g : PSL(2, ℝ)` preserves discreteness of a subgroup `Γ ≤ PSL(2, ℝ)`. -/
theorem discreteTopology_conjSubgroup (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] : DiscreteTopology (conjSubgroup g Γ) := by
  refine DiscreteTopology.of_continuous_injective
    (f := fun x : conjSubgroup g Γ ↦ (⟨g * (x : PSL(2, ℝ)) * g⁻¹, x.2⟩ : Γ)) ?_ ?_
  · exact Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  · intro x y hxy
    ext1
    have h1 : g * (x : PSL(2, ℝ)) * g⁻¹ = g * (y : PSL(2, ℝ)) * g⁻¹ := congrArg Subtype.val hxy
    simp only [mul_left_inj, mul_right_inj] at h1
    exact h1

/-- Two sequences in `ℍ` at bounded hyperbolic distance have the same ideal boundary limit in
`OnePoint ℂ`. -/
theorem tendsto_upperHalfPlaneToSphere_of_dist_le {z w : ℕ → ℍ} {C : ℝ}
    (hdist : ∀ n, dist (z n) (w n) ≤ C) {ξ : OnePoint ℝ}
    (hz : Tendsto (fun n ↦ upperHalfPlaneToSphere (z n)) atTop (𝓝 (boundaryPointToSphere ξ))) :
    Tendsto (fun n ↦ upperHalfPlaneToSphere (w n)) atTop (𝓝 (boundaryPointToSphere ξ)) := by
  have hC0 : 0 ≤ C := le_trans dist_nonneg (hdist 0)
  have hcosh_le (n : ℕ) : Real.cosh (dist (w n) (z n)) ≤ Real.cosh C := by
    rw [dist_comm]
    have h1 : |dist (z n) (w n)| ≤ |C| := by
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hC0]
      exact hdist n
    exact Real.cosh_le_cosh.mpr h1
  have hdiff_sq (n : ℕ) :
      ‖(w n : ℂ) - (z n : ℂ)‖ ^ 2 ≤ 2 * (w n).im * (z n).im * (Real.cosh C - 1) := by
    have hc := UpperHalfPlane.cosh_dist (w n) (z n)
    rw [dist_eq_norm] at hc
    have hden : 0 < 2 * (w n).im * (z n).im := by
      have := (w n).im_pos
      have := (z n).im_pos
      positivity
    have h1 : ‖(w n : ℂ) - (z n : ℂ)‖ ^ 2 / (2 * (w n).im * (z n).im) ≤ Real.cosh C - 1 := by
      linarith [hcosh_le n]
    have h2 := (div_le_iff₀ hden).mp h1
    linarith
  have him_le1 (n : ℕ) : (z n).im ≤ (w n).im * Real.exp C :=
    le_trans (UpperHalfPlane.im_le_im_mul_exp_dist (z n) (w n))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hdist n)) (w n).im_pos.le)
  have him_le2 (n : ℕ) : (w n).im ≤ (z n).im * Real.exp C :=
    le_trans (UpperHalfPlane.im_le_im_mul_exp_dist (w n) (z n))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [dist_comm]; exact hdist n))
        (z n).im_pos.le)
  induction ξ using OnePoint.rec with
  | infty =>
    rw [boundaryPointToSphere_infty] at hz ⊢
    have hnorm_z : Tendsto (fun n ↦ ‖(z n : ℂ)‖) atTop atTop :=
      tendsto_norm_atTop_of_tendsto_upperHalfPlaneToSphere hz
    refine tendsto_upperHalfPlaneToSphere_of_norm_atTop ?_
    rw [tendsto_atTop]
    intro R
    let R' := max R 1
    have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    let K := Real.sqrt (2 * Real.exp C * (Real.cosh C - 1)) * R'
    filter_upwards [tendsto_atTop.mp hnorm_z (R' + K)] with n hn
    refine le_trans (le_max_left R 1) ?_
    by_cases hw_im : R' < (w n).im
    · have him_norm : |(w n : ℂ).im| ≤ ‖(w n : ℂ)‖ := Complex.abs_im_le_norm _
      rw [UpperHalfPlane.coe_im, abs_of_pos (w n).im_pos] at him_norm
      linarith
    · push Not at hw_im
      have hsq : ‖(w n : ℂ) - (z n : ℂ)‖ ^ 2 ≤ K ^ 2 := by
        have h1 : 2 * (w n).im * (z n).im * (Real.cosh C - 1) ≤
            2 * Real.exp C * (Real.cosh C - 1) * R' ^ 2 := by
          have hc1 : 0 ≤ Real.cosh C - 1 := by linarith [Real.one_le_cosh C]
          have hzw : (w n).im * (z n).im ≤ Real.exp C * R' ^ 2 := by
            have h2 := him_le1 n
            have h3 : (z n).im ≤ R' * Real.exp C :=
              h2.trans (mul_le_mul_of_nonneg_right hw_im (Real.exp_pos C).le)
            have h4 : (w n).im * (z n).im ≤ R' * (R' * Real.exp C) :=
              mul_le_mul hw_im h3 (z n).im_pos.le hR'.le
            linarith
          calc 2 * (w n).im * (z n).im * (Real.cosh C - 1)
              = 2 * (Real.cosh C - 1) * ((w n).im * (z n).im) := by ring
            _ ≤ 2 * (Real.cosh C - 1) * (Real.exp C * R' ^ 2) :=
                mul_le_mul_of_nonneg_left hzw (by positivity)
            _ = 2 * Real.exp C * (Real.cosh C - 1) * R' ^ 2 := by ring
        have hK_sq : K ^ 2 = 2 * Real.exp C * (Real.cosh C - 1) * R' ^ 2 := by
          dsimp [K]
          rw [mul_pow, Real.sq_sqrt (by have := Real.one_le_cosh C; positivity)]
        linarith [hdiff_sq n]
      have hdiff_le : ‖(w n : ℂ) - (z n : ℂ)‖ ≤ K := by
        have hK0 : 0 ≤ K := by
          dsimp [K]
          positivity
        nlinarith [norm_nonneg ((w n : ℂ) - (z n : ℂ))]
      have htri := norm_sub_le (w n : ℂ) ((w n : ℂ) - (z n : ℂ))
      rw [sub_sub_cancel] at htri
      have hR'_eq : R' = max R 1 := rfl
      linarith
  | coe x =>
    simp only [boundaryPointToSphere_coe, upperHalfPlaneToSphere_apply] at hz ⊢
    have hzc : Tendsto (fun n ↦ (z n : ℂ)) atTop (𝓝 (x : ℂ)) :=
      (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.tendsto_nhds_iff.mpr hz
    apply OnePoint.continuous_coe.continuousAt.tendsto.comp
    have hzim : Tendsto (fun n ↦ (z n).im) atTop (𝓝 0) :=
      (Complex.continuous_im.tendsto (x : ℂ)).comp hzc
    have hwim : Tendsto (fun n ↦ (w n).im) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ (w n).im_pos.le) him_le2 (by simpa using hzim.mul_const (Real.exp C))
    have hdiff0 : Tendsto (fun n ↦ ‖(w n : ℂ) - (z n : ℂ)‖) atTop (𝓝 0) := by
      have hsq0 : Tendsto (fun n ↦ ‖(w n : ℂ) - (z n : ℂ)‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun n ↦ sq_nonneg _) hdiff_sq
          (by simpa using ((hwim.const_mul 2).mul hzim).mul_const (Real.cosh C - 1))
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr fun n ↦ ?_
      exact Real.sqrt_sq (norm_nonneg _)
    rw [tendsto_iff_norm_sub_tendsto_zero] at hzc ⊢
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hdiff0.add hzc)
    calc ‖(w n : ℂ) - (x : ℂ)‖
        = ‖((w n : ℂ) - (z n : ℂ)) + ((z n : ℂ) - (x : ℂ))‖ := by ring_nf
      _ ≤ ‖(w n : ℂ) - (z n : ℂ)‖ + ‖(z n : ℂ) - (x : ℂ)‖ := norm_add_le _ _

/-- Ideal boundary points of `Λ(g⁻¹ * Γ * g)` correspond to `g`-translates in `Λ(Γ)`. -/
theorem mem_limitSet_conjSubgroup_iff (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ))
    (ξ : OnePoint ℝ) :
    ξ ∈ limitSet (conjSubgroup g Γ) ↔ g • ξ ∈ limitSet Γ := by
  have hfwd (h : PSL(2, ℝ)) (Δ : Subgroup PSL(2, ℝ)) (η : OnePoint ℝ)
      (hη : h • η ∈ limitSet Δ) : η ∈ limitSet (conjSubgroup h Δ) := by
    rw [mem_limitSet_iff, mem_closure_iff_seq_limit] at hη ⊢
    obtain ⟨u, hu_mem, hu_lim⟩ := hη
    choose γ hγ using hu_mem
    refine ⟨fun n ↦ upperHalfPlaneToSphere
      ((((⟨h⁻¹ * (γ n : PSL(2, ℝ)) * h, by
        have : h * (h⁻¹ * (γ n : PSL(2, ℝ)) * h) * h⁻¹ = (γ n : PSL(2, ℝ)) := by group
        rw [mem_conjSubgroup_iff, this]
        exact (γ n).2⟩ : conjSubgroup h Δ) : PSL(2, ℝ)) • UpperHalfPlane.I)),
      fun n ↦ ⟨_, rfl⟩, ?_⟩
    have hz_lim : Tendsto (fun n ↦ upperHalfPlaneToSphere ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I))
        atTop (𝓝 (boundaryPointToSphere (h • η))) :=
      hu_lim.congr fun n ↦ (hγ n).symm
    have hw_lim : Tendsto
        (fun n ↦ upperHalfPlaneToSphere ((γ n : PSL(2, ℝ)) • (h • UpperHalfPlane.I)))
        atTop (𝓝 (boundaryPointToSphere (h • η))) :=
      tendsto_upperHalfPlaneToSphere_of_dist_le (C := dist UpperHalfPlane.I (h • UpperHalfPlane.I))
        (fun n ↦ by rw [dist_smul]) hz_lim
    have hsmul := tendsto_upperHalfPlaneToSphere_smul h⁻¹ hw_lim
    rw [inv_smul_smul] at hsmul
    refine hsmul.congr fun n ↦ ?_
    simp [mul_smul]
  refine ⟨fun hξ ↦ ?_, hfwd g Γ ξ⟩
  have h1 := hfwd g⁻¹ (conjSubgroup g Γ) (g • ξ) (by rwa [inv_smul_smul])
  have hsub : conjSubgroup g⁻¹ (conjSubgroup g Γ) = Γ := by
    ext x
    simp only [mem_conjSubgroup_iff, inv_inv]
    have : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rw [this]
  rwa [hsub] at h1

/-- Conjugation by `g : PSL(2, ℝ)` preserves non-elementarity of `Γ ≤ PSL(2, ℝ)`. -/
theorem isNonElementary_conjSubgroup (g : PSL(2, ℝ)) {Γ : Subgroup PSL(2, ℝ)}
    (hne : IsNonElementary Γ) : IsNonElementary (conjSubgroup g Γ) := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hne
  refine ⟨g⁻¹ • a, (mem_limitSet_conjSubgroup_iff g Γ _).mpr (by rwa [smul_inv_smul]),
    g⁻¹ • b, (mem_limitSet_conjSubgroup_iff g Γ _).mpr (by rwa [smul_inv_smul]),
    g⁻¹ • c, (mem_limitSet_conjSubgroup_iff g Γ _).mpr (by rwa [smul_inv_smul]),
    fun h ↦ hab ((MulAction.injective g⁻¹) h),
    fun h ↦ hac ((MulAction.injective g⁻¹) h),
    fun h ↦ hbc ((MulAction.injective g⁻¹) h)⟩

/-- If `g • ∞` is a horocyclic limit point of `Γ`, then `∞` is a horocyclic limit point of
`g⁻¹ * Γ * g`. -/
theorem infty_mem_horocyclicLimitSet_conjSubgroup {g : PSL(2, ℝ)}
    {Γ : Subgroup PSL(2, ℝ)} (hh : g • (∞ : OnePoint ℝ) ∈ horocyclicLimitSet Γ) :
    (∞ : OnePoint ℝ) ∈ horocyclicLimitSet (conjSubgroup g Γ) := by
  have hlim : (∞ : OnePoint ℝ) ∈ limitSet (conjSubgroup g Γ) :=
    (mem_limitSet_conjSubgroup_iff g Γ ∞).mpr hh.1
  by_contra hnot
  obtain ⟨M, hM, hbound⟩ := (infty_notMem_horocyclicLimitSet_iff (conjSubgroup g Γ) hlim).mp hnot
  let D := Real.exp (dist (g⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I)
  have hD : 0 < D := Real.exp_pos _
  let R := M * D + 1
  have hR : 0 < R := by positivity
  have hO : IsOpenHoroballAt (g • (∞ : OnePoint ℝ)) (g • horoballAtInfty R) :=
    (isOpenHoroballAt_def _ _).mpr ⟨g, rfl, R, hR, rfl⟩
  obtain ⟨z, hzO, γ, rfl⟩ := (hh.2 _ hO).nonempty
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_horoballAtInfty_iff] at hzO
  let β : conjSubgroup g Γ := ⟨g⁻¹ * (γ : PSL(2, ℝ)) * g, by
    have : g * (g⁻¹ * (γ : PSL(2, ℝ)) * g) * g⁻¹ = (γ : PSL(2, ℝ)) := by group
    rw [mem_conjSubgroup_iff, this]
    exact γ.2⟩
  have hβ_im : (g⁻¹ • ((γ : PSL(2, ℝ)) • UpperHalfPlane.I)).im ≤
      ((β : PSL(2, ℝ)) • UpperHalfPlane.I).im * D := by
    have h1 : g⁻¹ • ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) =
        (β : PSL(2, ℝ)) • (g⁻¹ • UpperHalfPlane.I) := by
      dsimp [β]
      simp [mul_smul]
    rw [h1]
    have h2 := UpperHalfPlane.im_le_im_mul_exp_dist
      ((β : PSL(2, ℝ)) • (g⁻¹ • UpperHalfPlane.I)) ((β : PSL(2, ℝ)) • UpperHalfPlane.I)
    rwa [dist_smul] at h2
  have hbound' := hbound β
  have : ((β : PSL(2, ℝ)) • UpperHalfPlane.I).im * D ≤ M * D :=
    mul_le_mul_of_nonneg_right hbound' hD.le
  linarith

/-- Density of the horocycle orbit at the identity coset in `(g⁻¹ * Γ * g) \ PSL(2, ℝ)` is
equivalent to density of the horocycle orbit at `g` in `Γ \ PSL(2, ℝ)`. -/
theorem isDenseHorocycleOrbit_conjSubgroup_iff (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    IsDenseHorocycleOrbit (conjSubgroup g Γ) (unitTangentProj (conjSubgroup g Γ) 1) ↔
      IsDenseHorocycleOrbit Γ (unitTangentProj Γ g) := by
  let Γ' := conjSubgroup g Γ
  let toF : PSL(2, ℝ) → UnitTangentSurface Γ := fun h ↦ unitTangentProj Γ (g * h)
  have htoF_cont : Continuous toF :=
    (continuous_unitTangentProj Γ).comp (continuous_const.mul continuous_id)
  let Φ : UnitTangentSurface Γ' → UnitTangentSurface Γ := fun u ↦
    Quotient.liftOn' u toF fun h₁ h₂ rel ↦ by
      obtain ⟨⟨γ, hγ⟩, rfl⟩ := rel
      rw [unitTangentProj_eq_iff]
      refine ⟨⟨g * γ * g⁻¹, hγ⟩, ?_⟩
      simp only [Subgroup.smul_def, smul_eq_mul]
      group
  have hΦ_cont : Continuous Φ :=
    (isOpenQuotientMap_unitTangentProj Γ').isQuotientMap.continuous_iff.mpr htoF_cont
  let invF : PSL(2, ℝ) → UnitTangentSurface Γ' := fun h ↦ unitTangentProj Γ' (g⁻¹ * h)
  have hinvF_cont : Continuous invF :=
    (continuous_unitTangentProj Γ').comp (continuous_const.mul continuous_id)
  let Ψ : UnitTangentSurface Γ → UnitTangentSurface Γ' := fun u ↦
    Quotient.liftOn' u invF fun h₁ h₂ rel ↦ by
      obtain ⟨γ, rfl⟩ := rel
      rw [unitTangentProj_eq_iff]
      refine ⟨⟨g⁻¹ * (γ : PSL(2, ℝ)) * g, by
        have : g * (g⁻¹ * (γ : PSL(2, ℝ)) * g) * g⁻¹ = (γ : PSL(2, ℝ)) := by group
        rw [mem_conjSubgroup_iff, this]
        exact γ.2⟩, ?_⟩
      simp only [Subgroup.smul_def, smul_eq_mul]
      group
  have hΨ_cont : Continuous Ψ :=
    (isOpenQuotientMap_unitTangentProj Γ).isQuotientMap.continuous_iff.mpr hinvF_cont
  let e : UnitTangentSurface Γ' ≃ₜ UnitTangentSurface Γ :=
    { toFun := Φ
      invFun := Ψ
      left_inv := fun u ↦ by
        induction u using Quotient.inductionOn' with | h h =>
        change unitTangentProj Γ' (g⁻¹ * (g * h)) = unitTangentProj Γ' h
        rw [inv_mul_cancel_left]
      right_inv := fun u ↦ by
        induction u using Quotient.inductionOn' with | h h =>
        change unitTangentProj Γ (g * (g⁻¹ * h)) = unitTangentProj Γ h
        rw [mul_inv_cancel_left]
      continuous_toFun := hΦ_cont
      continuous_invFun := hΨ_cont }
  have he_orb : e '' horocycleOrbit Γ' (unitTangentProj Γ' 1) =
      horocycleOrbit Γ (unitTangentProj Γ g) := by
    ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      refine ⟨s, ?_⟩
      change surfaceHorocycleFlow Γ s (unitTangentProj Γ g) =
        unitTangentProj Γ (g * horocycleFlow s 1)
      rw [surfaceHorocycleFlow_unitTangentProj, mul_horocycleFlow, mul_one]
    · rintro ⟨s, rfl⟩
      refine ⟨surfaceHorocycleFlow Γ' s (unitTangentProj Γ' 1), ⟨s, rfl⟩, ?_⟩
      change unitTangentProj Γ (g * horocycleFlow s 1) =
        surfaceHorocycleFlow Γ s (unitTangentProj Γ g)
      rw [surfaceHorocycleFlow_unitTangentProj, mul_horocycleFlow, mul_one]
  have he_nw : e '' nonWanderingHorocycle Γ' = nonWanderingHorocycle Γ := by
    ext v
    obtain ⟨h, rfl⟩ := unitTangentProj_surjective Γ v
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨k, rfl, hk⟩, hEq⟩
      change unitTangentProj Γ (g * k) = unitTangentProj Γ h at hEq
      obtain ⟨γ, hγ⟩ := unitTangentProj_eq_iff.mp hEq
      have hh_eq : h = ((γ⁻¹ : Γ) : PSL(2, ℝ)) * (g * k) := by
        simp only [Subgroup.coe_inv, ← hγ]
        group
      rw [mem_nonWanderingHorocycle_iff, hh_eq, mul_smul,
        smul_mem_limitSet_iff γ⁻¹.2, mul_smul]
      exact (mem_limitSet_conjSubgroup_iff g Γ _).mp hk
    · intro hh
      refine ⟨unitTangentProj Γ' (g⁻¹ * h), ⟨g⁻¹ * h, rfl, ?_⟩, ?_⟩
      · rw [mem_limitSet_conjSubgroup_iff, mul_smul, smul_inv_smul]
        exact (mem_nonWanderingHorocycle_iff Γ h).mp hh
      · change unitTangentProj Γ (g * (g⁻¹ * h)) = unitTangentProj Γ h
        rw [mul_inv_cancel_left]
  simp only [isDenseHorocycleOrbit_def, mem_nonWanderingHorocycle_iff, one_smul,
    mem_limitSet_conjSubgroup_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← he_orb, ← he_nw, ← e.image_closure]
  exact e.injective.image_injective.eq_iff.symm

end Papers.arxiv_2512_13519
