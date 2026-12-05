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

public import Papers.arxiv_2512_13519.ConjugationAndPeriodic

import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Analysis.Complex.Fuchsian.Jorgensen
import TauCeti.Analysis.Complex.Fuchsian.ProperAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Height
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Periodic Orbit Closedness, Non-Wandering Orbit Exclusion, and Weak-Stable Leaf Density

This module establishes the intermediate dynamical results on non-elementary discrete subgroups
`Γ ≤ PSL(2, ℝ)` needed for Dal'bo's horocyclic orbit classification: closedness of periodic
horocycle orbits, non-equality of a single horocycle orbit with `Ω_h`, existence of hyperbolic
elements and boundary orbit density in `Λ(Γ)`, and density of every weak-stable leaf
`g_ℝ(h_ℝ(u))` (`u ∈ Ω_h`) in the non-wandering set `Ω_h`.

## Main declarations

* `Papers.arxiv_2512_13519.isClosed_horocycleOrbit_of_isPeriodic`: periodic horocycle orbits in
  `UnitTangentSurface Γ` are closed.
* `Papers.arxiv_2512_13519.horocycleOrbit_ne_nonWanderingHorocycle`: in a discrete quotient, no
  single horocycle orbit equals `nonWanderingHorocycle Γ`.
* `Papers.arxiv_2512_13519.exists_hyperbolic_of_isNonElementary`: every non-elementary discrete
  subgroup `Γ ≤ PSL(2, ℝ)` contains a hyperbolic element.
* `Papers.arxiv_2512_13519.exists_smul_infty_tendsto_of_mem_limitSet`: every limit point in
  `Λ(Γ)` is accumulated by `Γ • ∞`.
* `Papers.arxiv_2512_13519.closure_geodesic_horocycle_eq_nonWandering`: for non-elementary `Γ`,
  the weak-stable leaf `g_ℝ(h_ℝ(u))` of any `u ∈ Ω_h` is dense in `Ω_h`.

## Source correspondence

* `Minimality.tex` (`arXiv:2512.13519v2`):
  - Section 2.4: weak-stable density and orbit classification ingredients.
-/

public section

noncomputable section

open Bornology Filter Matrix MulAction OnePoint Set Topology UpperHalfPlane
open Matrix.ProjectiveSpecialLinearGroup (upperRightHom upperRightHom_apply
  upperRightHom_smul_coe mk_smul_infty_eq_infty_iff mk_smul_infty_eq_coe_iff
  IsParabolic isParabolic_upperRightHom_iff isParabolic_iff_exists_eq_upperRightHom)
open Matrix.SpecialLinearGroup (dilation dilation_zero dilation_add dilation_inv coe_dilation)
open TauCeti.UpperHalfPlane (geodesicLine geodesicLine_zero geodesicLine_mul_dilation
  dilation_smul_infty exists_eq_upperRightHom_mul_dilation
  exists_coe_smul_eq_mul_add_of_smul_infty upperRightHom_smul)
open scoped MatrixGroups OnePoint Pointwise Topology commutatorElement

namespace Papers.arxiv_2512_13519

/-! ### Periodic Orbit Closedness and Non-Wandering Orbit Exclusion -/

/-- A periodic horocycle orbit in `UnitTangentSurface Γ` is closed. -/
theorem isClosed_horocycleOrbit_of_isPeriodic {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    {u : UnitTangentSurface Γ} (hp : IsPeriodicHorocycleOrbit Γ u) :
    IsClosed (horocycleOrbit Γ u) := by
  have := t2Space_unitTangentSurface Γ
  obtain ⟨T, hT, hper⟩ := hp
  have heq : horocycleOrbit Γ u =
      (fun s ↦ surfaceHorocycleFlow Γ s u) '' Set.Icc 0 |T| := by
    ext v
    refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩⟩
    have habs : 0 < |T| := abs_pos.mpr hT
    let k : ℤ := ⌊s / |T|⌋
    refine ⟨s - k * |T|, ?_, ?_⟩
    · have h1 : (k : ℝ) * |T| ≤ s := (le_div_iff₀ habs).mp (Int.floor_le _)
      have h2 : s < ((k : ℝ) + 1) * |T| := (div_lt_iff₀ habs).mp (Int.lt_floor_add_one _)
      exact ⟨by linarith, by linarith⟩
    · have hstep (m : ℤ) : surfaceHorocycleFlow Γ (m * |T|) u = u := by
        have hT_abs : surfaceHorocycleFlow Γ |T| u = u := by
          rcases le_or_gt 0 T with hpos | hneg
          · rwa [abs_of_nonneg hpos]
          · rw [abs_of_neg hneg]
            have h0 := congrArg (surfaceHorocycleFlow Γ (-T)) hper
            rw [← surfaceHorocycleFlow_add, add_neg_cancel, surfaceHorocycleFlow_zero] at h0
            exact h0.symm
        induction m using Int.induction_on with
        | zero => simp
        | succ n ih =>
          push_cast
          rw [add_mul, one_mul, surfaceHorocycleFlow_add]
          have h1 : surfaceHorocycleFlow Γ ((n : ℝ) * |T|) u = u := ih
          rw [h1, hT_abs]
        | pred n ih =>
          push_cast
          rw [sub_mul, one_mul, sub_eq_add_neg, surfaceHorocycleFlow_add]
          have h1 : surfaceHorocycleFlow Γ (-((n : ℕ) : ℝ) * |T|) u = u := by simpa using ih
          rw [h1]
          have h0 := congrArg (surfaceHorocycleFlow Γ (-|T|)) hT_abs
          rw [← surfaceHorocycleFlow_add, add_neg_cancel, surfaceHorocycleFlow_zero] at h0
          exact h0.symm
      dsimp only at hs ⊢
      have hneg : surfaceHorocycleFlow Γ (-(k : ℝ) * |T|) u = u := by
        have h0 := congrArg (surfaceHorocycleFlow Γ (-((k : ℝ) * |T|))) (hstep k)
        rw [← surfaceHorocycleFlow_add, add_neg_cancel, surfaceHorocycleFlow_zero, ← neg_mul] at h0
        exact h0.symm
      rw [sub_eq_add_neg, add_comm, ← neg_mul, surfaceHorocycleFlow_add, hneg, hs]
  rw [heq]
  have hcont : Continuous (fun s : ℝ ↦ surfaceHorocycleFlow Γ s u) :=
    (continuous_surfaceHorocycleFlow Γ).comp (continuous_id.prodMk continuous_const)
  exact (isCompact_Icc.image hcont).isClosed

/-- In a discrete quotient `UnitTangentSurface Γ`, a single horocycle orbit cannot equal the
entire non-wandering set `nonWanderingHorocycle Γ`. -/
theorem horocycleOrbit_ne_nonWanderingHorocycle (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] (g : PSL(2, ℝ)) :
    horocycleOrbit Γ (unitTangentProj Γ g) ≠ nonWanderingHorocycle Γ := by
  classical
  intro heq
  have hu : unitTangentProj Γ g ∈ nonWanderingHorocycle Γ := by
    rw [← heq]
    exact self_mem_horocycleOrbit Γ _
  have hlim : g • (∞ : OnePoint ℝ) ∈ limitSet Γ := (mem_nonWanderingHorocycle_iff Γ g).mp hu
  have hex (t : ℝ) : ∃ (γ : Γ) (s : ℝ), (γ : PSL(2, ℝ)) * horocycleFlow s g = geodesicFlow t g := by
    have hmem : unitTangentProj Γ (geodesicFlow t g) ∈ nonWanderingHorocycle Γ := by
      rw [mem_nonWanderingHorocycle_iff, geodesicFlow_smul_infty]
      exact hlim
    rw [← heq] at hmem
    obtain ⟨s, hs⟩ := hmem
    dsimp only at hs
    rw [surfaceHorocycleFlow_unitTangentProj, unitTangentProj_eq_iff] at hs
    obtain ⟨γ, hγ⟩ := hs
    refine ⟨γ⁻¹, s, ?_⟩
    rw [Subgroup.coe_inv, ← hγ]
    group
  choose γ s hγ using hex
  have hinj : Function.Injective γ := by
    intro t₁ t₂ hteq
    have h1 : (g⁻¹ * (γ t₁ : PSL(2, ℝ)) * g) = (g⁻¹ * (γ t₂ : PSL(2, ℝ)) * g) := by
      rw [hteq]
    have h_conj (t : ℝ) : g⁻¹ * (γ t : PSL(2, ℝ)) * g =
        ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) * upperRightHom (-s t) := by
      have h0 := hγ t
      rw [geodesicFlow_def, horocycleFlow_def] at h0
      have h2 : (γ t : PSL(2, ℝ)) * g =
          (g * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))) * upperRightHom (-s t) := by
        calc (γ t : PSL(2, ℝ)) * g
            = ((γ t : PSL(2, ℝ)) * g * upperRightHom (s t)) * upperRightHom (-s t) := by
              rw [mul_assoc _ (upperRightHom _), ← AddChar.map_add_eq_mul, add_neg_cancel,
                AddChar.map_zero_eq_one, mul_one]
          _ = (g * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))) * upperRightHom (-s t) := by
              rw [mul_assoc (γ t : PSL(2, ℝ)) g, h0]
      rw [mul_assoc g⁻¹, h2]
      group
    rw [h_conj t₁, h_conj t₂] at h1
    have him1 := congrArg (fun k : PSL(2, ℝ) ↦ (k • UpperHalfPlane.I).im) h1
    have him_eval (t : ℝ) :
        ((((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) * upperRightHom (-s t)) • UpperHalfPlane.I).im =
          Real.exp t := by
      rw [mul_smul, UpperHalfPlane.pslMk_smul, upperRightHom_smul, ← UpperHalfPlane.coe_im,
        TauCeti.UpperHalfPlane.coe_dilation_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im]
      ring
    rw [him_eval t₁, him_eval t₂] at him1
    exact Real.exp_injective him1
  have hsc : SecondCountableTopology PSL(2, ℝ) := secondCountableTopology_psl2r
  have hscΓ : SecondCountableTopology Γ := inferInstance
  obtain ⟨B, hB_count, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis Γ
  let pickU : Γ → Set Γ := fun x ↦
    Classical.choose (hB_basis.mem_nhds_iff.mp ((isOpen_discrete ({x} : Set Γ)).mem_nhds rfl))
  have hpickU_spec (x : Γ) : pickU x ∈ B ∧ x ∈ pickU x ∧ pickU x ⊆ {x} :=
    Classical.choose_spec (hB_basis.mem_nhds_iff.mp ((isOpen_discrete ({x} : Set Γ)).mem_nhds rfl))
  have hinjB : Function.Injective pickU := by
    intro x y hxy
    have hy_in : y ∈ pickU x := by
      rw [hxy]
      exact (hpickU_spec y).2.1
    exact (Set.mem_singleton_iff.mp ((hpickU_spec x).2.2 hy_in)).symm
  have hcountB : Countable B := hB_count.to_subtype
  have hcountΓ : Countable Γ :=
    Function.Injective.countable (f := fun x : Γ ↦ (⟨pickU x, (hpickU_spec x).1⟩ : B))
      fun x y hxy ↦ hinjB (congrArg Subtype.val hxy)
  have hcountR : Countable ℝ := @Function.Injective.countable ℝ Γ hcountΓ _ hinj
  obtain ⟨f, hf⟩ := exists_surjective_nat ℝ
  have hemp := interior_iUnion_eq_empty_of_isClosed_nat (f := fun n : ℕ ↦ ({f n} : Set ℝ))
    (fun _ ↦ isClosed_singleton) fun n ↦ by
      rw [IsNowhereDense, isClosed_singleton.closure_eq, interior_singleton]
  have huniv : (⋃ n : ℕ, ({f n} : Set ℝ)) = Set.univ := by
    ext r
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    obtain ⟨n, rfl⟩ := hf r
    exact ⟨n, rfl⟩
  rw [huniv, interior_univ] at hemp
  exact Set.univ_nonempty.ne_empty hemp

/-! ### Hyperbolic Elements and Boundary Orbit Density in Non-Elementary Groups -/

/-- In a non-elementary discrete subgroup `Γ ≤ PSL(2, ℝ)`, no ideal point `ξ : OnePoint ℝ` is
globally fixed by all of `Γ`. -/
theorem exists_not_smul_eq_self_of_isNonElementary (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] (hne : IsNonElementary Γ) (ξ : OnePoint ℝ) :
    ∃ α : Γ, (α : PSL(2, ℝ)) • ξ ≠ ξ := by
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, ℝ) (∞ : OnePoint ℝ) ξ
  subst hσ
  by_contra hall
  push Not at hall
  let Γ' := conjSubgroup σ Γ
  have hΓ'_disc : DiscreteTopology Γ' := discreteTopology_conjSubgroup σ Γ
  have hΓ'_ne : IsNonElementary Γ' := isNonElementary_conjSubgroup σ hne
  have hall' : ∀ α : Γ', (α : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = ∞ := by
    intro α
    have h1 := hall ⟨σ * (α : PSL(2, ℝ)) * σ⁻¹, α.2⟩
    simp only [mul_smul, inv_smul_smul] at h1
    exact (MulAction.injective σ) h1
  have hsub_of_par : ∀ {w : ℝ}, w ≠ 0 → upperRightHom w ∈ Γ' → False := by
    intro w hw hT
    have him1_of_mem (β : Γ') : ((β : PSL(2, ℝ)) • UpperHalfPlane.I).im = 1 := by
      induction hβ : (β : PSL(2, ℝ)) using QuotientGroup.induction_on with | H A =>
      have hA10 : A 1 0 = 0 := (mk_smul_infty_eq_infty_iff A).mp (hβ ▸ hall' β)
      have hdet : A 0 0 * A 1 1 = 1 := by
        have := A.det_coe
        rw [Matrix.det_fin_two, hA10] at this
        simpa using this
      have h00_ne : A 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
      have h11_ne : A 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
      have hinv10 : A⁻¹ 1 0 = 0 := by
        have hmul := congrArg (fun M : SL(2, ℝ) ↦ M 1 0) (mul_inv_cancel A)
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hA10,
          zero_mul, zero_add, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne
          (by decide : (1 : Fin 2) ≠ 0), mul_eq_zero] at hmul
        exact hmul.resolve_left h11_ne
      have hinv00 : A⁻¹ 0 0 = A 1 1 := by
        have hmul := congrArg (fun M : SL(2, ℝ) ↦ M 0 0) (mul_inv_cancel A)
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hinv10,
          mul_zero, add_zero, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at hmul
        exact (eq_inv_of_mul_eq_one_right hmul).trans (eq_inv_of_mul_eq_one_right hdet).symm
      have hsq1 : A 0 0 ^ 2 = 1 := by
        by_contra hsq_ne
        have habs_ne1 : |A 0 0| ≠ 1 := by
          intro habs1
          rcases abs_eq (zero_le_one' ℝ) |>.mp habs1 with h1 | h1
          · exact hsq_ne (by rw [h1, one_pow])
          · exact hsq_ne (by rw [h1]; norm_num)
        let B : SL(2, ℝ) := if |A 0 0| < 1 then A else A⁻¹
        have hB_mem : (B : PSL(2, ℝ)) ∈ Γ' := by
          dsimp [B]
          split_ifs
          · exact hβ ▸ β.2
          · rw [QuotientGroup.mk_inv, ← hβ]
            exact Γ'.inv_mem β.2
        have hB10 : B 1 0 = 0 := by
          dsimp [B]
          split_ifs
          · exact hA10
          · exact hinv10
        have hB00_lt : |B 0 0| < 1 := by
          dsimp [B]
          split_ifs with hlt
          · exact hlt
          · have hgt : 1 < |A 0 0| := lt_of_le_of_ne (not_lt.mp hlt) habs_ne1.symm
            have h11_eq : A 1 1 = (A 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
            rw [hinv00, h11_eq, abs_inv]
            exact inv_lt_one_of_one_lt₀ hgt
        have hB00_ne : B 0 0 ≠ 0 := by
          have hdetB := B.det_coe
          rw [Matrix.det_fin_two, hB10] at hdetB
          exact left_ne_zero_of_mul_eq_one (by simpa using hdetB)
        let r : ℝ := B 0 0 ^ 2
        have hr_pos : 0 < r := sq_pos_of_ne_zero hB00_ne
        have hr_lt : r < 1 := by
          dsimp [r]
          rw [← sq_abs]
          nlinarith [abs_nonneg (B 0 0)]
        have hconj_ur (k : ℕ) :
            ((B ^ k : SL(2, ℝ)) : PSL(2, ℝ)) * upperRightHom w *
              ((B ^ k : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ = upperRightHom (w * r ^ k) := by
          have hstep1 (x : ℝ) :
              (B : PSL(2, ℝ)) * upperRightHom x * (B : PSL(2, ℝ))⁻¹ = upperRightHom (x * r) := by
            apply eq_of_smul_eq_smul (α := ℍ)
            intro z₀
            obtain ⟨z, rfl⟩ := MulAction.surjective (B : PSL(2, ℝ)) z₀
            dsimp only
            apply UpperHalfPlane.coe_injective
            have hdetB : B 0 0 * B 1 1 = 1 := by
              have := B.det_coe
              rw [Matrix.det_fin_two, hB10] at this
              simpa using this
            have hdetBC : (B 0 0 : ℂ) * (B 1 1 : ℂ) = 1 := by exact_mod_cast hdetB
            have h11C : (B 1 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
              (right_ne_zero_of_mul_eq_one hdetB)
            have hBz : (((B : PSL(2, ℝ)) • z : ℍ) : ℂ) =
                ((B 0 0 : ℂ) * (z : ℂ) + (B 0 1 : ℂ)) / (B 1 1 : ℂ) := by
              rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
              simp [hB10]
            rw [mul_smul, mul_smul, inv_smul_smul, upperRightHom_smul, upperRightHom_smul,
              UpperHalfPlane.coe_vadd, hBz, UpperHalfPlane.pslMk_smul,
              UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_vadd]
            simp only [Algebra.algebraMap_self_apply, hB10, Complex.ofReal_zero, zero_mul, zero_add]
            field_simp [h11C]
            dsimp [r]
            push_cast
            calc (B 0 0 : ℂ) * ((x : ℂ) + (z : ℂ)) + (B 0 1 : ℂ)
                = (B 0 0 : ℂ) * (z : ℂ) + (B 0 1 : ℂ) + (B 0 0 : ℂ) * (x : ℂ) * 1 := by ring
              _ = (B 0 0 : ℂ) * (z : ℂ) + (B 0 1 : ℂ) +
                    (B 0 0 : ℂ) * (x : ℂ) * ((B 0 0 : ℂ) * (B 1 1 : ℂ)) := by rw [hdetBC]
              _ = _ := by ring
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', QuotientGroup.mk_mul, _root_.mul_inv_rev]
            have hassoc :
                ((B : PSL(2, ℝ)) * ((B ^ k : SL(2, ℝ)) : PSL(2, ℝ))) * upperRightHom w *
                  (((B ^ k : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ * (B : PSL(2, ℝ))⁻¹) =
                (B : PSL(2, ℝ)) * (((B ^ k : SL(2, ℝ)) : PSL(2, ℝ)) * upperRightHom w *
                  ((B ^ k : SL(2, ℝ)) : PSL(2, ℝ))⁻¹) * (B : PSL(2, ℝ))⁻¹ := by group
            rw [hassoc, ih, hstep1, pow_succ, ← mul_assoc]
        let seq : ℕ → Γ' := fun k ↦
          ⟨upperRightHom (w * r ^ k), by
            rw [← hconj_ur k]
            have hBk : ((B ^ k : SL(2, ℝ)) : PSL(2, ℝ)) ∈ Γ' := by
              rw [QuotientGroup.mk_pow]
              exact Γ'.pow_mem hB_mem k
            exact Γ'.mul_mem (Γ'.mul_mem hBk hT) (Γ'.inv_mem hBk)⟩
        have hseq_lim : Tendsto seq atTop (𝓝 1) := by
          rw [tendsto_subtype_rng]
          have h0 : Tendsto (fun k : ℕ ↦ w * r ^ k) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul
              (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt)
          have h1 : Tendsto (fun k : ℕ ↦ upperRightHom (w * r ^ k)) atTop (𝓝 (upperRightHom 0)) :=
            (Matrix.ProjectiveSpecialLinearGroup.continuous_upperRightHom.tendsto 0).comp h0
          rw [AddChar.map_zero_eq_one] at h1
          exact h1
        obtain ⟨k, hk⟩ :=
          eventually_atTop.mp (hseq_lim.eventually ((isOpen_discrete _).mem_nhds rfl))
        have hk1 : (seq k : PSL(2, ℝ)) = 1 := (congrArg Subtype.val (hk k le_rfl)).symm
        have hw0 : w * r ^ k = 0 := Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective
          (by simpa [seq] using hk1)
        exact mul_ne_zero hw (pow_ne_zero k hr_pos.ne') hw0
      have h11_sq : A 1 1 ^ 2 = 1 := by
        calc A 1 1 ^ 2 = (A 0 0 * A 1 1) ^ 2 - (A 0 0 ^ 2 - 1) * A 1 1 ^ 2 := by ring
          _ = 1 ^ 2 - (1 - 1) * A 1 1 ^ 2 := by rw [hdet, hsq1]
          _ = 1 := by ring
      rw [UpperHalfPlane.pslMk_smul, ← UpperHalfPlane.coe_im,
        UpperHalfPlane.coe_specialLinearGroup_apply]
      simp only [Algebra.algebraMap_self_apply, hA10, Complex.ofReal_zero, zero_mul, zero_add,
        UpperHalfPlane.coe_I, Complex.div_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.add_re,
        Complex.mul_re, sub_self, zero_add, Complex.normSq_ofReal]
      rw [hdet, ← sq, h11_sq]
      norm_num
    have hlim_sub : limitSet Γ' ⊆ {∞} := by
      intro η hη
      induction η using OnePoint.rec with
      | infty => exact Set.mem_singleton _
      | coe x =>
        rw [mem_limitSet_iff, mem_closure_iff_seq_limit] at hη
        obtain ⟨u, hu_mem, hu_lim⟩ := hη
        choose α hα using hu_mem
        have him1 (n : ℕ) : ((α n : PSL(2, ℝ)) • UpperHalfPlane.I).im = 1 := him1_of_mem (α n)
        have huc : Tendsto (fun n ↦ (((α n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ))
            atTop (𝓝 (x : ℂ)) := by
          have h1 :
              Tendsto (fun n ↦ upperHalfPlaneToSphere ((α n : PSL(2, ℝ)) • UpperHalfPlane.I))
                atTop (𝓝 (boundaryPointToSphere (x : OnePoint ℝ))) :=
            hu_lim.congr fun n ↦ (hα n).symm
          simp only [boundaryPointToSphere_coe, upperHalfPlaneToSphere_apply] at h1
          exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.tendsto_nhds_iff.mpr h1
        have him0 : Tendsto (fun n ↦ (((α n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ).im)
            atTop (𝓝 0) := by
          simpa [Function.comp_def] using (Complex.continuous_im.tendsto (x : ℂ)).comp huc
        have him0' : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
          him0.congr fun n ↦ by simpa [UpperHalfPlane.coe_im] using him1 n
        exact absurd (tendsto_nhds_unique him0' (tendsto_const_nhds (x := (1 : ℝ)))) zero_ne_one
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hΓ'_ne
    have ha' := Set.mem_singleton_iff.mp (hlim_sub ha)
    have hb' := Set.mem_singleton_iff.mp (hlim_sub hb)
    exact hab (ha'.trans hb'.symm)
  by_cases htriv : ∀ α : Γ', (α : PSL(2, ℝ)) = 1
  · have horb : orbitPointSet Γ' = {upperHalfPlaneToSphere UpperHalfPlane.I} := by
      ext z
      simp only [mem_orbitPointSet_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨α, hα⟩ ↦ ?_, fun hz ↦ ⟨1, by simp [hz]⟩⟩
      rw [htriv α, one_smul] at hα
      exact hα.symm
    obtain ⟨a, ha, _, _, _, _, _, _, _⟩ := hΓ'_ne
    rw [mem_limitSet_iff, horb, isClosed_singleton.closure_eq, Set.mem_singleton_iff] at ha
    exact boundaryPointToSphere_ne_upperHalfPlaneToSphere a UpperHalfPlane.I ha
  · push Not at htriv
    obtain ⟨γ₀, hγ₀⟩ := htriv
    obtain ⟨μ, hμ, c, hc⟩ := TauCeti.UpperHalfPlane.exists_coe_smul_eq_mul_add_of_smul_infty
      (hall' γ₀)
    have hμ_ne : μ ≠ 1 := by
      rintro rfl
      have hc0 : c ≠ 0 := by
        rintro rfl
        apply hγ₀
        apply eq_of_smul_eq_smul (α := ℍ)
        intro z
        apply UpperHalfPlane.coe_injective
        simpa using hc z
      have heq_ur : (γ₀ : PSL(2, ℝ)) = upperRightHom c := by
        apply eq_of_smul_eq_smul (α := ℍ)
        intro z
        apply UpperHalfPlane.coe_injective
        simp [hc z, upperRightHom_smul, add_comm]
      exact hsub_of_par hc0 (heq_ur ▸ γ₀.2)
    let x₀ : ℝ := c / (1 - μ)
    have hcomm (α : Γ') : (γ₀ : PSL(2, ℝ)) * (α : PSL(2, ℝ)) =
        (α : PSL(2, ℝ)) * (γ₀ : PSL(2, ℝ)) := by
      obtain ⟨μα, hμα, cα, hcα⟩ := TauCeti.UpperHalfPlane.exists_coe_smul_eq_mul_add_of_smul_infty
        (hall' α)
      let κ : Γ' := γ₀ * α * γ₀⁻¹ * α⁻¹
      have hκ_act (z : ℍ) : (((κ : PSL(2, ℝ)) • z : ℍ) : ℂ) =
          (z : ℂ) + ((c + μ * cα - cα - μα * c : ℝ) : ℂ) := by
        have hγ₀_inv (w : ℍ) : (((γ₀ : PSL(2, ℝ))⁻¹ • w : ℍ) : ℂ) =
            (μ⁻¹ : ℝ) * (w : ℂ) + ((-(μ⁻¹ * c) : ℝ) : ℂ) := by
          have h1 := hc ((γ₀ : PSL(2, ℝ))⁻¹ • w)
          rw [smul_inv_smul] at h1
          have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
          push_cast
          rw [eq_add_neg_iff_add_eq]
          apply mul_left_cancel₀ hμC
          calc (μ : ℂ) * ((((γ₀ : PSL(2, ℝ))⁻¹ • w : ℍ) : ℂ) + (μ : ℂ)⁻¹ * (c : ℂ))
              = (μ : ℂ) * (((γ₀ : PSL(2, ℝ))⁻¹ • w : ℍ) : ℂ) + (c : ℂ) := by
                rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hμC, one_mul]
            _ = (w : ℂ) := h1.symm
            _ = (μ : ℂ) * ((μ : ℂ)⁻¹ * (w : ℂ)) := by
                rw [← mul_assoc, mul_inv_cancel₀ hμC, one_mul]
        have hα_inv (w : ℍ) : (((α : PSL(2, ℝ))⁻¹ • w : ℍ) : ℂ) =
            (μα⁻¹ : ℝ) * (w : ℂ) + ((-(μα⁻¹ * cα) : ℝ) : ℂ) := by
          have h1 := hcα ((α : PSL(2, ℝ))⁻¹ • w)
          rw [smul_inv_smul] at h1
          have hμαC : (μα : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμα.ne'
          push_cast
          rw [eq_add_neg_iff_add_eq]
          apply mul_left_cancel₀ hμαC
          calc (μα : ℂ) * ((((α : PSL(2, ℝ))⁻¹ • w : ℍ) : ℂ) + (μα : ℂ)⁻¹ * (cα : ℂ))
              = (μα : ℂ) * (((α : PSL(2, ℝ))⁻¹ • w : ℍ) : ℂ) + (cα : ℂ) := by
                rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hμαC, one_mul]
            _ = (w : ℂ) := h1.symm
            _ = (μα : ℂ) * ((μα : ℂ)⁻¹ * (w : ℂ)) := by
                rw [← mul_assoc, mul_inv_cancel₀ hμαC, one_mul]
        dsimp [κ]
        simp only [mul_smul]
        rw [hc, hcα, hγ₀_inv, hα_inv]
        push_cast
        have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
        have hμαC : (μα : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμα.ne'
        field_simp
        ring
      let τ : ℝ := c + μ * cα - cα - μα * c
      have hκ_ur : (κ : PSL(2, ℝ)) = upperRightHom τ := by
        apply eq_of_smul_eq_smul (α := ℍ)
        intro z
        apply UpperHalfPlane.coe_injective
        rw [hκ_act z, upperRightHom_smul, UpperHalfPlane.coe_vadd]
        ring
      have hτ0 : τ = 0 := by
        by_contra hτ
        exact hsub_of_par hτ (hκ_ur ▸ κ.2)
      rw [hτ0, AddChar.map_zero_eq_one] at hκ_ur
      dsimp [κ] at hκ_ur
      calc (γ₀ : PSL(2, ℝ)) * (α : PSL(2, ℝ))
          = ((γ₀ : PSL(2, ℝ)) * (α : PSL(2, ℝ)) * (γ₀ : PSL(2, ℝ))⁻¹ * (α : PSL(2, ℝ))⁻¹) *
              ((α : PSL(2, ℝ)) * (γ₀ : PSL(2, ℝ))) := by group
        _ = 1 * ((α : PSL(2, ℝ)) * (γ₀ : PSL(2, ℝ))) := by rw [hκ_ur]
        _ = (α : PSL(2, ℝ)) * (γ₀ : PSL(2, ℝ)) := one_mul _
    have hγ₀_x₀ : (γ₀ : PSL(2, ℝ)) • (x₀ : OnePoint ℝ) = (x₀ : OnePoint ℝ) := by
      have hact0 (z : ℍ) : (((upperRightHom (-x₀) * (γ₀ : PSL(2, ℝ)) * upperRightHom x₀) • z :
          ℍ) : ℂ) = μ * z := by
        simp only [mul_smul, upperRightHom_smul, UpperHalfPlane.coe_vadd]
        rw [hc, UpperHalfPlane.coe_vadd]
        push_cast
        have hx₀_eq : μ * x₀ + c = x₀ := by
          dsimp [x₀]
          field_simp [sub_ne_zero.mpr hμ_ne.symm]
          ring
        have hx₀_eqC : (μ : ℂ) * (x₀ : ℂ) + (c : ℂ) = (x₀ : ℂ) := by exact_mod_cast hx₀_eq
        linear_combination hx₀_eqC
      have heq_dil : upperRightHom (-x₀) * (γ₀ : PSL(2, ℝ)) * upperRightHom x₀ =
          ((dilation (Real.log μ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        apply eq_of_smul_eq_smul (α := ℍ)
        intro z
        apply UpperHalfPlane.coe_injective
        rw [hact0 z, UpperHalfPlane.pslMk_smul, TauCeti.UpperHalfPlane.coe_dilation_smul,
          Real.exp_log hμ]
      have hconj : (γ₀ : PSL(2, ℝ)) =
          upperRightHom x₀ * ((dilation (Real.log μ) : SL(2, ℝ)) : PSL(2, ℝ)) *
            upperRightHom (-x₀) := by
        calc (γ₀ : PSL(2, ℝ))
            = upperRightHom x₀ * (upperRightHom (-x₀) * (γ₀ : PSL(2, ℝ)) * upperRightHom x₀) *
                upperRightHom (-x₀) := by
              rw [← mul_assoc (upperRightHom x₀), ← mul_assoc (upperRightHom x₀),
                ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul,
                mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one,
                mul_one]
          _ = upperRightHom x₀ * ((dilation (Real.log μ) : SL(2, ℝ)) : PSL(2, ℝ)) *
                upperRightHom (-x₀) := by rw [heq_dil]
      rw [hconj, mul_smul, mul_smul, upperRightHom_smul_coe, add_neg_cancel,
        TauCeti.UpperHalfPlane.dilation_smul_zero, upperRightHom_smul_coe, zero_add]
    have hα_x₀ (α : Γ') : (α : PSL(2, ℝ)) • (x₀ : OnePoint ℝ) = (x₀ : OnePoint ℝ) := by
      have hne_inf : (α : PSL(2, ℝ)) • (x₀ : OnePoint ℝ) ≠ ∞ := by
        intro hinf
        have h1 : (α : PSL(2, ℝ)) • (x₀ : OnePoint ℝ) = (α : PSL(2, ℝ)) • (∞ : OnePoint ℝ) :=
          hinf.trans (hall' α).symm
        exact OnePoint.coe_ne_infty x₀ ((MulAction.injective (α : PSL(2, ℝ))) h1)
      obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.mp hne_inf
      have hfix_y : (γ₀ : PSL(2, ℝ)) • (y : OnePoint ℝ) = (y : OnePoint ℝ) := by
        rw [hy, ← mul_smul, hcomm α, mul_smul, hγ₀_x₀]
      have hconj_γ₀ : (γ₀ : PSL(2, ℝ)) =
          upperRightHom x₀ * ((dilation (Real.log μ) : SL(2, ℝ)) : PSL(2, ℝ)) *
            upperRightHom (-x₀) := by
        have hact0 (z : ℍ) : (((upperRightHom (-x₀) * (γ₀ : PSL(2, ℝ)) * upperRightHom x₀) • z :
            ℍ) : ℂ) = μ * z := by
          simp only [mul_smul, upperRightHom_smul, UpperHalfPlane.coe_vadd]
          rw [hc, UpperHalfPlane.coe_vadd]
          push_cast
          have hx₀_eq : μ * x₀ + c = x₀ := by
            dsimp [x₀]
            field_simp [sub_ne_zero.mpr hμ_ne.symm]
            ring
          have hx₀_eqC : (μ : ℂ) * (x₀ : ℂ) + (c : ℂ) = (x₀ : ℂ) := by exact_mod_cast hx₀_eq
          linear_combination hx₀_eqC
        have heq_dil : upperRightHom (-x₀) * (γ₀ : PSL(2, ℝ)) * upperRightHom x₀ =
            ((dilation (Real.log μ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
          apply eq_of_smul_eq_smul (α := ℍ)
          intro z
          apply UpperHalfPlane.coe_injective
          rw [hact0 z, UpperHalfPlane.pslMk_smul, TauCeti.UpperHalfPlane.coe_dilation_smul,
            Real.exp_log hμ]
        calc (γ₀ : PSL(2, ℝ))
            = upperRightHom x₀ * (upperRightHom (-x₀) * (γ₀ : PSL(2, ℝ)) * upperRightHom x₀) *
                upperRightHom (-x₀) := by
              rw [← mul_assoc (upperRightHom x₀), ← mul_assoc (upperRightHom x₀),
                ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul,
                mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one,
                mul_one]
          _ = upperRightHom x₀ * ((dilation (Real.log μ) : SL(2, ℝ)) : PSL(2, ℝ)) *
                upperRightHom (-x₀) := by rw [heq_dil]
      rw [hconj_γ₀, mul_smul, mul_smul, upperRightHom_smul_coe,
        TauCeti.UpperHalfPlane.dilation_smul_coe, Real.exp_log hμ, upperRightHom_smul_coe,
        OnePoint.coe_eq_coe] at hfix_y
      have hyx : y = x₀ := by
        have h1 : (1 - μ) * y = (1 - μ) * x₀ := by linarith
        exact mul_left_cancel₀ (sub_ne_zero.mpr hμ_ne.symm) h1
      rw [← hy, hyx]
    have hlim_two : limitSet Γ' ⊆ {∞, (x₀ : OnePoint ℝ)} := by
      intro η hη
      induction η using OnePoint.rec with
      | infty => exact Or.inl rfl
      | coe y =>
        refine Or.inr (OnePoint.coe_eq_coe.mpr ?_)
        rw [mem_limitSet_iff, mem_closure_iff_seq_limit] at hη
        obtain ⟨u, hu_mem, hu_lim⟩ := hη
        choose α hα using hu_mem
        have hray (n : ℕ) : (((α n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ).re - x₀ =
            -x₀ * (((α n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ).im := by
          obtain ⟨μα, hμα, cα, hcα⟩ :=
            TauCeti.UpperHalfPlane.exists_coe_smul_eq_mul_add_of_smul_infty (hall' (α n))
          have hconj_α : (α n : PSL(2, ℝ)) =
              upperRightHom x₀ * ((dilation (Real.log μα) : SL(2, ℝ)) : PSL(2, ℝ)) *
                upperRightHom (-x₀) := by
            have hx₀_α : μα * x₀ + cα = x₀ := by
              have h1 := hα_x₀ (α n)
              have hact0 : (α n : PSL(2, ℝ)) • (x₀ : OnePoint ℝ) =
                  ((μα * x₀ + cα : ℝ) : OnePoint ℝ) := by
                induction hαn : (α n : PSL(2, ℝ)) using QuotientGroup.induction_on with | H A =>
                have hA10 : A 1 0 = 0 := (mk_smul_infty_eq_infty_iff A).mp (hαn ▸ hall' (α n))
                have hdet : A 0 0 * A 1 1 = 1 := by
                  have := A.det_coe
                  rw [Matrix.det_fin_two, hA10] at this
                  simpa using this
                have h00 : A 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
                have h11 : A 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
                have hI := hcα UpperHalfPlane.I
                rw [hαn, UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply,
                  hA10] at hI
                simp only [Algebra.algebraMap_self_apply, Complex.ofReal_zero, zero_mul, zero_add,
                  UpperHalfPlane.coe_I] at hI
                have hI' : (A 0 0 : ℂ) * Complex.I + A 0 1 =
                    ((μα : ℂ) * Complex.I + cα) * A 1 1 :=
                  (div_eq_iff (Complex.ofReal_ne_zero.mpr h11)).mp hI
                have hreI := congrArg Complex.re hI'
                have himI := congrArg Complex.im hI'
                simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
                  mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_add,
                  Complex.add_im, Complex.mul_im, add_zero] at hreI himI
                rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
                have htoGL : ((Matrix.SpecialLinearGroup.toGL A : GL (Fin 2) ℝ) :
                    Matrix (Fin 2) (Fin 2) ℝ) = A := rfl
                rw [htoGL]
                simp only [hA10, zero_mul, zero_add, h11, ↓reduceIte, OnePoint.coe_eq_coe]
                have ha00 : A 0 0 ^ 2 = μα := by
                  have : A 0 0 = μα * A 1 1 := himI
                  calc A 0 0 ^ 2 = (μα * A 1 1) * A 0 0 := by rw [sq, this]
                    _ = μα * (A 0 0 * A 1 1) := by ring
                    _ = μα := by rw [hdet, mul_one]
                have hreI' : A 0 1 = cα * A 1 1 := by linarith
                have ha01 : A 0 0 * A 0 1 = cα := by
                  calc A 0 0 * A 0 1 = A 0 0 * (cα * A 1 1) := by rw [hreI']
                    _ = cα * (A 0 0 * A 1 1) := by ring
                    _ = cα := by rw [hdet, mul_one]
                calc (A 0 0 * x₀ + A 0 1) / A 1 1
                    = (A 0 0 * (A 0 0 * x₀ + A 0 1)) / (A 0 0 * A 1 1) := by
                      rw [mul_div_mul_left _ _ h00]
                  _ = (A 0 0 ^ 2 * x₀ + A 0 0 * A 0 1) / 1 := by rw [hdet]; ring
                  _ = μα * x₀ + cα := by rw [ha00, ha01, div_one]
              rw [hact0, OnePoint.coe_eq_coe] at h1
              exact h1
            have hact0 (z : ℍ) :
                (((upperRightHom (-x₀) * (α n : PSL(2, ℝ)) * upperRightHom x₀) • z : ℍ) : ℂ) =
                  μα * z := by
              simp only [mul_smul, upperRightHom_smul, UpperHalfPlane.coe_vadd]
              rw [hcα, UpperHalfPlane.coe_vadd]
              push_cast
              have hx₀_αC : (μα : ℂ) * (x₀ : ℂ) + (cα : ℂ) = (x₀ : ℂ) := by exact_mod_cast hx₀_α
              linear_combination hx₀_αC
            have heq_dil : upperRightHom (-x₀) * (α n : PSL(2, ℝ)) * upperRightHom x₀ =
                ((dilation (Real.log μα) : SL(2, ℝ)) : PSL(2, ℝ)) := by
              apply eq_of_smul_eq_smul (α := ℍ)
              intro z
              apply UpperHalfPlane.coe_injective
              rw [hact0 z, UpperHalfPlane.pslMk_smul, TauCeti.UpperHalfPlane.coe_dilation_smul,
                Real.exp_log hμα]
            calc (α n : PSL(2, ℝ))
                = upperRightHom x₀ * (upperRightHom (-x₀) * (α n : PSL(2, ℝ)) * upperRightHom x₀) *
                    upperRightHom (-x₀) := by
                  rw [← mul_assoc (upperRightHom x₀), ← mul_assoc (upperRightHom x₀),
                    ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul,
                    mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one,
                    mul_one]
              _ = upperRightHom x₀ * ((dilation (Real.log μα) : SL(2, ℝ)) : PSL(2, ℝ)) *
                    upperRightHom (-x₀) := by rw [heq_dil]
          rw [hconj_α, mul_smul, mul_smul, UpperHalfPlane.pslMk_smul, upperRightHom_smul,
            UpperHalfPlane.coe_vadd, TauCeti.UpperHalfPlane.coe_dilation_smul, Real.exp_log hμα,
            upperRightHom_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
            Complex.add_im]
          ring
        have huc : Tendsto (fun n ↦ (((α n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ))
            atTop (𝓝 (y : ℂ)) := by
          have h1 :
              Tendsto (fun n ↦ upperHalfPlaneToSphere ((α n : PSL(2, ℝ)) • UpperHalfPlane.I))
                atTop (𝓝 (boundaryPointToSphere (y : OnePoint ℝ))) :=
            hu_lim.congr fun n ↦ (hα n).symm
          simp only [boundaryPointToSphere_coe, upperHalfPlaneToSphere_apply] at h1
          exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.tendsto_nhds_iff.mpr h1
        have hre_lim := ((Complex.continuous_re.tendsto (y : ℂ)).comp huc).sub_const x₀
        have him_lim := ((Complex.continuous_im.tendsto (y : ℂ)).comp huc).const_mul (-x₀)
        have hre_lim' : Tendsto
            (fun n ↦ -x₀ * (((α n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ).im)
            atTop (𝓝 (y - x₀)) :=
          hre_lim.congr fun n ↦ by simpa using hray n
        have heq0 := tendsto_nhds_unique hre_lim' him_lim
        simp only [Complex.ofReal_im, mul_zero] at heq0
        linarith
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hΓ'_ne
    rcases hlim_two ha with ha1 | ha2 <;>
      rcases hlim_two hb with hb1 | hb2 <;>
      rcases hlim_two hc with hc1 | hc2
    all_goals simp_all

/-- Every non-elementary discrete subgroup `Γ ≤ PSL(2, ℝ)` contains a hyperbolic element
`σ * ↑(dilation ℓ) * σ⁻¹` with `ℓ > 0`. -/
theorem exists_hyperbolic_of_isNonElementary (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] (hne : IsNonElementary Γ) :
    ∃ (h : Γ) (σ : PSL(2, ℝ)) (ℓ : ℝ),
      0 < ℓ ∧ (h : PSL(2, ℝ)) = σ * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := by
  by_cases hhyp : ∃ (h : Γ) (A : SL(2, ℝ)),
      (A : PSL(2, ℝ)) = h ∧ 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace|
  · obtain ⟨h, A, hA, htr⟩ := hhyp
    obtain ⟨g, s, _, hAg⟩ := TauCeti.UpperHalfPlane.exists_eq_conj_dilation_of_two_lt_abs_trace htr
    rcases lt_trichotomy s 0 with hneg | rfl | hpos
    · refine ⟨h, g * TauCeti.pslS, -s, neg_pos.mpr hneg, ?_⟩
      have hS_conj : TauCeti.pslS * ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) * TauCeti.pslS⁻¹ =
          ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
        apply eq_of_smul_eq_smul (α := ℍ)
        intro z
        apply UpperHalfPlane.coe_injective
        rw [mul_smul, mul_smul, TauCeti.pslS_inv, TauCeti.UpperHalfPlane.pslS_smul,
          ModularGroup.coe_S_smul, UpperHalfPlane.pslMk_smul,
          TauCeti.UpperHalfPlane.coe_dilation_smul, TauCeti.UpperHalfPlane.pslS_smul,
          ModularGroup.coe_S_smul, UpperHalfPlane.pslMk_smul,
          TauCeti.UpperHalfPlane.coe_dilation_smul, Real.exp_neg]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne']
      rw [← hA, hAg, ← hS_conj]
      group
    · exfalso
      rw [dilation_zero, QuotientGroup.mk_one, mul_one, mul_inv_cancel, ← QuotientGroup.mk_one,
        Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at hAg
      rcases hAg with h1 | h1
      · rw [← h1] at htr
        norm_num [Matrix.trace_fin_two] at htr
      · have hA1 : A = -1 := by rw [← neg_neg A, h1]
        rw [hA1] at htr
        norm_num [Matrix.trace_fin_two] at htr
    · exact ⟨h, g, s, hpos, hA.symm.trans hAg⟩
  · exfalso
    push Not at hhyp
    have hno_ell : ∀ (g : Γ) (A : SL(2, ℝ)),
        (A : PSL(2, ℝ)) = g → ¬ (|(A : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2) := by
      intro g A hA hell
      have hellA : (Matrix.SpecialLinearGroup.mapGL ℝ A).IsElliptic :=
        (Matrix.isElliptic_iff_abs_trace_lt_two A.det_coe).2 hell
      set z := UpperHalfPlane.fixedPt _ hellA
      have hAz : A • z = z :=
        (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (by simp) hellA).2 rfl
      have hnot_all : ¬ ∀ k : Γ, (k : PSL(2, ℝ)) • z = z := by
        intro hall
        let K_im : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) ''
          (((↑) : ℍ → ℂ) '' Metric.closedBall z (dist UpperHalfPlane.I z))
        have hK_comp : IsCompact K_im :=
          ((ProperSpace.isCompact_closedBall z _).image UpperHalfPlane.continuous_coe).image
            OnePoint.continuous_coe
        have horb_sub : orbitPointSet Γ ⊆ K_im := by
          rintro _ ⟨k, rfl⟩
          refine ⟨((k : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ),
            ⟨(k : PSL(2, ℝ)) • UpperHalfPlane.I, ?_, rfl⟩, rfl⟩
          rw [Metric.mem_closedBall, dist_comm]
          conv_lhs => rw [← hall k]
          rw [dist_smul, dist_comm]
        obtain ⟨a, ha, _, _, _, _, _, _, _⟩ := hne
        have haK : boundaryPointToSphere a ∈ K_im :=
          hK_comp.isClosed.closure_eq ▸ closure_mono horb_sub ha
        obtain ⟨_, ⟨w, _, rfl⟩, hw⟩ := haK
        exact boundaryPointToSphere_ne_upperHalfPlaneToSphere a w hw.symm
      push Not at hnot_all
      obtain ⟨k, hk⟩ := hnot_all
      obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (k : PSL(2, ℝ))
      have htr_comm := Matrix.SpecialLinearGroup.trace_commutatorElement_of_smul_eq_self hAz B
      have htr_sq : (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 < 4 := by
        nlinarith [abs_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ).trace,
          sq_abs (A : Matrix (Fin 2) (Fin 2) ℝ).trace]
      have hBz : B • z ≠ z := by
        rwa [← UpperHalfPlane.pslMk_smul, hB]
      have hcosh : 1 < Real.cosh (dist (B • z) z) :=
        Real.one_lt_cosh.mpr (dist_ne_zero.mpr hBz)
      have hcomm_gt : 2 < ((⁅A, B⁆ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
        rw [htr_comm]
        nlinarith
      have hcomm_mem : ((⁅A, B⁆ : SL(2, ℝ)) : PSL(2, ℝ)) = ((⁅g, k⁆ : Γ) : PSL(2, ℝ)) := by
        simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, QuotientGroup.mk_mul,
          QuotientGroup.mk_inv, hA, hB]
      have hle := hhyp (⁅g, k⁆) (⁅A, B⁆) hcomm_mem
      linarith [le_abs_self ((⁅A, B⁆ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace]
    have htriv : ¬ ∀ g : Γ, (g : PSL(2, ℝ)) = 1 := by
      intro hall
      have horb : orbitPointSet Γ = {upperHalfPlaneToSphere UpperHalfPlane.I} := by
        ext z
        simp only [mem_orbitPointSet_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hz ↦ ⟨1, by simp [hz]⟩⟩
        rw [hall g, one_smul] at hg
        exact hg.symm
      obtain ⟨a, ha, _, _, _, _, _, _, _⟩ := hne
      rw [mem_limitSet_iff, horb, isClosed_singleton.closure_eq, Set.mem_singleton_iff] at ha
      exact boundaryPointToSphere_ne_upperHalfPlaneToSphere a UpperHalfPlane.I ha
    push Not at htriv
    obtain ⟨p₁, hp₁⟩ := htriv
    have hp₁_par : IsParabolic (p₁ : PSL(2, ℝ)) := by
      obtain ⟨A₁, hA₁⟩ := QuotientGroup.mk_surjective (p₁ : PSL(2, ℝ))
      have hle := hhyp p₁ A₁ hA₁
      have hge : 2 ≤ |(A₁ : Matrix (Fin 2) (Fin 2) ℝ).trace| := not_lt.mp (hno_ell p₁ A₁ hA₁)
      have heq2 : |(A₁ : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 := le_antisymm hle hge
      have hsq4 : (A₁ : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 = 4 := by
        rw [← sq_abs, heq2]
        norm_num
      rw [← hA₁] at hp₁ ⊢
      exact (Matrix.ProjectiveSpecialLinearGroup.eq_one_or_isParabolic_of_trace_sq_eq_four
        hsq4).resolve_left hp₁
    let ξ₁ := Matrix.ProjectiveSpecialLinearGroup.parabolicFixedPoint (p₁ : PSL(2, ℝ))
    obtain ⟨g, hg⟩ := exists_not_smul_eq_self_of_isNonElementary Γ hne ξ₁
    let p₂ : Γ := g * p₁ * g⁻¹
    have hp₂_par : IsParabolic (p₂ : PSL(2, ℝ)) := by
      dsimp [p₂]
      exact (Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff
        (g : PSL(2, ℝ)) (p₁ : PSL(2, ℝ))).mpr hp₁_par
    let ξ₂ : OnePoint ℝ := (g : PSL(2, ℝ)) • ξ₁
    have hp₁_fix : (p₁ : PSL(2, ℝ)) • ξ₁ = ξ₁ := hp₁_par.smul_eq_self_iff.mpr rfl
    have hp₂_fix : (p₂ : PSL(2, ℝ)) • ξ₂ = ξ₂ := by
      dsimp [p₂, ξ₂]
      rw [mul_smul, mul_smul, inv_smul_smul, hp₁_fix]
    obtain ⟨M, hM_det, hM0, hM_inf⟩ := OnePoint.exists_smul_zero_infty_eq hg
    let S_mat : SL(2, ℝ) := ⟨(M : Matrix (Fin 2) (Fin 2) ℝ), hM_det⟩
    let σ : PSL(2, ℝ) := (S_mat : PSL(2, ℝ))
    have hMeq : Matrix.SpecialLinearGroup.toGL S_mat = M := by
      ext
      rfl
    have hσ0 : σ • ((0 : ℝ) : OnePoint ℝ) = ξ₂ := by
      dsimp [σ, ξ₂]
      rw [OnePoint.pslMk_smul, hMeq]
      exact hM0
    have hσ_inf : σ • (∞ : OnePoint ℝ) = ξ₁ := by
      dsimp [σ]
      rw [OnePoint.pslMk_smul, hMeq]
      exact hM_inf
    have hconj₁_fix : (σ⁻¹ * (p₁ : PSL(2, ℝ)) * σ) • (∞ : OnePoint ℝ) = ∞ := by
      rw [mul_smul, mul_smul, hσ_inf, hp₁_fix, ← hσ_inf, inv_smul_smul]
    have hconj₁_par : IsParabolic (σ⁻¹ * (p₁ : PSL(2, ℝ)) * σ) :=
      (Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff' σ (p₁ : PSL(2, ℝ))).mpr hp₁_par
    obtain ⟨w, hw, hw_eq⟩ := (isParabolic_iff_exists_eq_upperRightHom hconj₁_fix).mp hconj₁_par
    have hconj₂_fix : (TauCeti.pslS * (σ⁻¹ * (p₂ : PSL(2, ℝ)) * σ) * TauCeti.pslS⁻¹) •
        (∞ : OnePoint ℝ) = ∞ := by
      rw [mul_smul, mul_smul, mul_smul, mul_smul, TauCeti.pslS_inv,
        TauCeti.UpperHalfPlane.pslS_smul_infty, hσ0, hp₂_fix, ← hσ0, inv_smul_smul,
        TauCeti.UpperHalfPlane.pslS_smul_zero]
    have hconj₂_par : IsParabolic (TauCeti.pslS * (σ⁻¹ * (p₂ : PSL(2, ℝ)) * σ) * TauCeti.pslS⁻¹) :=
      (Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff TauCeti.pslS _).mpr
        ((Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff' σ (p₂ : PSL(2, ℝ))).mpr
          hp₂_par)
    obtain ⟨w', hw', hw'_eq⟩ :=
      (isParabolic_iff_exists_eq_upperRightHom hconj₂_fix).mp hconj₂_par
    obtain ⟨k, hk⟩ := exists_nat_gt (4 / |w * w'|)
    let S_SL : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.S
    let T₁ : SL(2, ℝ) := Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) ((k : ℝ) * w)
    let T₂ : SL(2, ℝ) := S_SL *
      Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) w' * S_SL⁻¹
    let P_SL : SL(2, ℝ) := S_mat * (T₁ * T₂) * S_mat⁻¹
    have hP_coe : (P_SL : PSL(2, ℝ)) = (((p₁ ^ k * p₂ : Γ) : PSL(2, ℝ))) := by
      have hT₁ : (T₁ : PSL(2, ℝ)) = upperRightHom ((k : ℝ) * w) := (upperRightHom_apply _).symm
      have hS_coe : (S_SL : PSL(2, ℝ)) = TauCeti.pslS := by
        apply eq_of_smul_eq_smul (α := ℍ)
        intro z
        apply UpperHalfPlane.coe_injective
        simp [S_SL, TauCeti.UpperHalfPlane.pslS_smul, UpperHalfPlane.pslMk_smul,
          UpperHalfPlane.coe_specialLinearGroup_apply, ModularGroup.coe_S]
      have hT₂ : (T₂ : PSL(2, ℝ)) = σ⁻¹ * (p₂ : PSL(2, ℝ)) * σ := by
        have h1 : (T₂ : PSL(2, ℝ)) = TauCeti.pslS * upperRightHom w' * TauCeti.pslS⁻¹ := by
          simp [T₂, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hS_coe, upperRightHom_apply]
        have hconj_back :
            TauCeti.pslS * upperRightHom w' * TauCeti.pslS⁻¹ = σ⁻¹ * (p₂ : PSL(2, ℝ)) * σ := by
          calc TauCeti.pslS * upperRightHom w' * TauCeti.pslS⁻¹
              = TauCeti.pslS⁻¹ * (TauCeti.pslS * (σ⁻¹ * (p₂ : PSL(2, ℝ)) * σ) * TauCeti.pslS⁻¹) *
                  TauCeti.pslS := by
                rw [hw'_eq, TauCeti.pslS_inv]
            _ = σ⁻¹ * (p₂ : PSL(2, ℝ)) * σ := by group
        exact h1.trans hconj_back
      have hT₁' : (T₁ : PSL(2, ℝ)) = σ⁻¹ * ((p₁ ^ k : Γ) : PSL(2, ℝ)) * σ := by
        have hpow_conj : (σ⁻¹ * (p₁ : PSL(2, ℝ)) * σ) ^ k = σ⁻¹ * (p₁ : PSL(2, ℝ)) ^ k * σ := by
          clear hk hT₁
          induction k with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', ih, pow_succ']
            group
        rw [hT₁, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, ← hw_eq, hpow_conj]
        simp only [Subgroup.coe_pow]
      dsimp [P_SL]
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      change σ * ((T₁ : PSL(2, ℝ)) * (T₂ : PSL(2, ℝ))) * σ⁻¹ = (((p₁ ^ k * p₂ : Γ) : PSL(2, ℝ)))
      rw [hT₁', hT₂, Subgroup.coe_mul]
      dsimp [p₂]
      group
    have htr_P : (P_SL : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 - (k : ℝ) * w * w' := by
      have htr1 := Matrix.SpecialLinearGroup.trace_mul_mul_inv S_mat (T₁ * T₂)
      dsimp [P_SL]
      exact htr1.trans (by
        simp [T₁, T₂, S_SL, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.SpecialLinearGroup.transvection_coe, ModularGroup.coe_S, Matrix.adjugate_fin_two]
        ring)
    have hww' : 0 < |w * w'| := abs_pos.mpr (mul_ne_zero hw hw')
    have hk_gt : 4 < (k : ℝ) * |w * w'| := (div_lt_iff₀ hww').mp hk
    have htr_gt : 2 < |(P_SL : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
      rw [htr_P]
      have habs : |(k : ℝ) * w * w'| = (k : ℝ) * |w * w'| := by
        rw [mul_assoc, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      have htri := abs_sub_abs_le_abs_sub ((k : ℝ) * w * w') 2
      rw [abs_sub_comm, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith
    linarith [hhyp (p₁ ^ k * p₂) P_SL hP_coe]

/-- For a non-elementary discrete subgroup `Γ ≤ PSL(2, ℝ)`, every limit point `ξ ∈ limitSet Γ`
is a limit of `γ_n • ∞` for a sequence `(γ_n)` in `Γ`. -/
theorem exists_smul_infty_tendsto_of_mem_limitSet (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] (hne : IsNonElementary Γ) {ξ : OnePoint ℝ} (hξ : ξ ∈ limitSet Γ) :
    ∃ γ : ℕ → Γ, Tendsto (fun n ↦ (γ n : PSL(2, ℝ)) • (∞ : OnePoint ℝ)) atTop (𝓝 ξ) := by
  classical
  obtain ⟨g₀, hg₀⟩ := exists_not_smul_eq_self_of_isNonElementary Γ hne ∞
  obtain ⟨M₀, hM₀⟩ := QuotientGroup.mk_surjective (g₀ : PSL(2, ℝ))
  have hM₀_10 : M₀ 1 0 ≠ 0 := by
    intro h0
    apply hg₀
    rw [← hM₀]
    exact (mk_smul_infty_eq_infty_iff M₀).mpr h0
  rw [mem_limitSet_iff, mem_closure_iff_seq_limit] at hξ
  obtain ⟨u, hu_mem, hu_lim⟩ := hξ
  choose α hα using hu_mem
  have hu_lim' : Tendsto (fun n ↦ upperHalfPlaneToSphere ((α n : PSL(2, ℝ)) • UpperHalfPlane.I))
      atTop (𝓝 (boundaryPointToSphere ξ)) :=
    hu_lim.congr fun n ↦ (hα n).symm
  have h_from_c_top {β : ℕ → Γ} {B : ℕ → SL(2, ℝ)} (hB : ∀ n, (B n : PSL(2, ℝ)) = β n)
      (hβ_lim : Tendsto (fun n ↦ upperHalfPlaneToSphere ((β n : PSL(2, ℝ)) • UpperHalfPlane.I))
        atTop (𝓝 (boundaryPointToSphere ξ)))
      (hc_top : Tendsto (fun n ↦ |B n 1 0|) atTop atTop) :
      Tendsto (fun n ↦ (β n : PSL(2, ℝ)) • (∞ : OnePoint ℝ)) atTop (𝓝 ξ) := by
    have hev_ne : ∀ᶠ n in atTop, B n 1 0 ≠ 0 := by
      filter_upwards [hc_top.eventually (eventually_gt_atTop 0)] with n hn h0
      rw [h0, abs_zero] at hn
      exact lt_irrefl 0 hn
    have hdiff_lim : Tendsto (fun n ↦
        (((β n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ) - ((B n 0 0 / B n 1 0 : ℝ) : ℂ))
        atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      have hsq_lim : Tendsto (fun n ↦ (|B n 1 0| ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hc_top)
      refine squeeze_zero_norm' ?_ hsq_lim
      filter_upwards [hev_ne] with n hcne
      have hdet : B n 0 0 * B n 1 1 - B n 0 1 * B n 1 0 = 1 := by
        rw [← Matrix.det_fin_two]
        exact (B n).det_coe
      have hden : (B n 1 0 : ℂ) * Complex.I + (B n 1 1 : ℂ) ≠ 0 := by
        have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ (B n))
          UpperHalfPlane.I
        simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using this
      have hcC : (B n 1 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcne
      have hsub_eq :
          (((β n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ) - ((B n 0 0 / B n 1 0 : ℝ) : ℂ) =
            -1 / ((B n 1 0 : ℂ) * ((B n 1 0 : ℂ) * Complex.I + (B n 1 1 : ℂ))) := by
        rw [← hB n, UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
        simp only [Algebra.algebraMap_self_apply, UpperHalfPlane.coe_I]
        push_cast
        rw [div_sub_div _ _ hden hcC, div_eq_div_iff (mul_ne_zero hden hcC) (mul_ne_zero hcC hden)]
        have hdetC : (B n 0 0 : ℂ) * (B n 1 1 : ℂ) - (B n 0 1 : ℂ) * (B n 1 0 : ℂ) = 1 := by
          exact_mod_cast hdet
        linear_combination -((B n 1 0 : ℂ) *
          ((B n 1 0 : ℂ) * Complex.I + (B n 1 1 : ℂ))) * hdetC
      rw [Real.norm_eq_abs, abs_norm, hsub_eq, norm_div, norm_neg, norm_one, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have him_le : |B n 1 0| ≤ ‖(B n 1 0 : ℂ) * Complex.I + (B n 1 1 : ℂ)‖ := by
        have h1 := Complex.abs_im_le_norm ((B n 1 0 : ℂ) * Complex.I + (B n 1 1 : ℂ))
        simpa using h1
      have hden_ge : |B n 1 0| ^ 2 ≤
          |B n 1 0| * ‖(B n 1 0 : ℂ) * Complex.I + (B n 1 1 : ℂ)‖ := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left him_le (abs_nonneg _)
      rw [one_div]
      exact inv_anti₀ (sq_pos_of_ne_zero (abs_ne_zero.mpr hcne)) hden_ge
    induction ξ using OnePoint.rec with
    | infty =>
      rw [boundaryPointToSphere_infty] at hβ_lim
      have hnorm_z := tendsto_norm_atTop_of_tendsto_upperHalfPlaneToSphere hβ_lim
      have hev : (fun n ↦ (β n : PSL(2, ℝ)) • (∞ : OnePoint ℝ)) =ᶠ[atTop]
          fun n ↦ ((B n 0 0 / B n 1 0 : ℝ) : OnePoint ℝ) := by
        filter_upwards [hev_ne] with n hcne
        rw [← hB n]
        exact (mk_smul_infty_eq_coe_iff (A := B n)).mpr ⟨hcne, (div_mul_cancel₀ _ hcne).symm⟩
      refine Tendsto.congr' hev.symm ?_
      apply TauCeti.tendsto_coe_infty_of_tendsto_cobounded
      rw [← tendsto_norm_atTop_iff_cobounded, tendsto_atTop]
      intro R
      filter_upwards [tendsto_atTop.mp hnorm_z (R + 1),
        Metric.tendsto_nhds.mp hdiff_lim 1 zero_lt_one] with n hzn hdn
      rw [dist_zero_right] at hdn
      have htri := norm_sub_le ((B n 0 0 / B n 1 0 : ℝ) : ℂ)
        (((B n 0 0 / B n 1 0 : ℝ) : ℂ) - (((β n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ))
      rw [sub_sub_cancel, norm_sub_rev, Complex.norm_real] at htri
      linarith
    | coe x =>
      simp only [boundaryPointToSphere_coe, upperHalfPlaneToSphere_apply] at hβ_lim
      have hzc : Tendsto (fun n ↦ (((β n : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ))
          atTop (𝓝 (x : ℂ)) :=
        (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.tendsto_nhds_iff.mpr hβ_lim
      have hev : (fun n ↦ (β n : PSL(2, ℝ)) • (∞ : OnePoint ℝ)) =ᶠ[atTop]
          fun n ↦ ((B n 0 0 / B n 1 0 : ℝ) : OnePoint ℝ) := by
        filter_upwards [hev_ne] with n hcne
        rw [← hB n]
        exact (mk_smul_infty_eq_coe_iff (A := B n)).mpr ⟨hcne, (div_mul_cancel₀ _ hcne).symm⟩
      refine Tendsto.congr' hev.symm ?_
      apply OnePoint.continuous_coe.continuousAt.tendsto.comp
      have hlimC : Tendsto (fun n ↦ ((B n 0 0 / B n 1 0 : ℝ) : ℂ)) atTop (𝓝 (x : ℂ)) := by
        have hsub := hzc.sub hdiff_lim
        rw [sub_zero] at hsub
        exact hsub.congr fun n ↦ sub_sub_cancel _ _
      exact (Complex.continuous_re.tendsto (x : ℂ)).comp hlimC
  choose A hA using fun n ↦ QuotientGroup.mk_surjective ((α n : PSL(2, ℝ)))
  by_cases hc_top : Tendsto (fun n ↦ |A n 1 0|) atTop atTop
  · exact ⟨α, h_from_c_top hA hu_lim' hc_top⟩
  · rw [tendsto_atTop] at hc_top
    push Not at hc_top
    obtain ⟨C, hfreq⟩ := hc_top
    obtain ⟨φ, hφ_mono, hφ_lt⟩ := extraction_of_frequently_atTop hfreq
    let β : ℕ → Γ := fun k ↦ α (φ k) * g₀
    let B : ℕ → SL(2, ℝ) := fun k ↦ A (φ k) * M₀
    have hB (k : ℕ) : (B k : PSL(2, ℝ)) = β k := by
      simp [B, β, QuotientGroup.mk_mul, hA, hM₀]
    have hβ_lim : Tendsto (fun k ↦ upperHalfPlaneToSphere ((β k : PSL(2, ℝ)) • UpperHalfPlane.I))
        atTop (𝓝 (boundaryPointToSphere ξ)) :=
      tendsto_upperHalfPlaneToSphere_of_dist_le (C := dist UpperHalfPlane.I (g₀ • UpperHalfPlane.I))
        (fun k ↦ by
          dsimp [β]
          rw [mul_smul]
          exact (dist_smul _ _ _).le)
        (hu_lim'.comp hφ_mono.tendsto_atTop)
    by_cases hd_top : Tendsto (fun k ↦ |A (φ k) 1 1|) atTop atTop
    · have hB_top : Tendsto (fun k ↦ |B k 1 0|) atTop atTop := by
        rw [tendsto_atTop]
        intro R
        filter_upwards [tendsto_atTop.mp hd_top
          ((R + C * |M₀ 0 0|) / |M₀ 1 0|)] with k hk
        have hB10 : B k 1 0 = A (φ k) 1 0 * M₀ 0 0 + A (φ k) 1 1 * M₀ 1 0 := by
          simp [B, Matrix.mul_apply, Fin.sum_univ_two]
        have htri' := abs_sub_abs_le_abs_sub (A (φ k) 1 1 * M₀ 1 0) (-(A (φ k) 1 0 * M₀ 0 0))
        rw [sub_neg_eq_add, add_comm, abs_neg, ← hB10, abs_mul, abs_mul] at htri'
        have hM10_pos : 0 < |M₀ 1 0| := abs_pos.mpr hM₀_10
        have h1 : R + C * |M₀ 0 0| ≤ |A (φ k) 1 1| * |M₀ 1 0| := by
          have := (div_le_iff₀' hM10_pos).mp hk
          linarith
        have h2 : |A (φ k) 1 0| * |M₀ 0 0| ≤ C * |M₀ 0 0| :=
          mul_le_mul_of_nonneg_right (hφ_lt k).le (abs_nonneg _)
        linarith
      exact ⟨β, h_from_c_top hB hβ_lim hB_top⟩
    · rw [tendsto_atTop] at hd_top
      push Not at hd_top
      obtain ⟨D, hfreq_d⟩ := hd_top
      obtain ⟨ψ, hψ_mono, hψ_lt⟩ := extraction_of_frequently_atTop hfreq_d
      let τ : ℕ → ℕ := φ ∘ ψ
      have hτ_mono : StrictMono τ := hφ_mono.comp hψ_mono
      have him_ge (j : ℕ) :
          (C ^ 2 + D ^ 2 + 1)⁻¹ ≤ ((α (τ j) : PSL(2, ℝ)) • UpperHalfPlane.I).im := by
        rw [← hA (τ j), ← UpperHalfPlane.coe_im, UpperHalfPlane.pslMk_smul,
          UpperHalfPlane.coe_specialLinearGroup_apply]
        simp only [Algebra.algebraMap_self, RingHom.id_apply, UpperHalfPlane.coe_I, Complex.div_im,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_add, Complex.add_im,
          Complex.mul_im, add_zero, Complex.normSq_apply]
        have hdet := (A (τ j)).fin_two_mul_sub_mul_eq_one
        have him_eq : A (τ j) 0 0 * A (τ j) 1 1 /
            (A (τ j) 1 1 * A (τ j) 1 1 + A (τ j) 1 0 * A (τ j) 1 0) -
            A (τ j) 0 1 * A (τ j) 1 0 /
            (A (τ j) 1 1 * A (τ j) 1 1 + A (τ j) 1 0 * A (τ j) 1 0) =
            1 / (A (τ j) 1 1 ^ 2 + A (τ j) 1 0 ^ 2) := by
          rw [← sub_div, hdet, sq, sq]
        rw [him_eq]
        have hden_le : (A (τ j) 1 1) ^ 2 + (A (τ j) 1 0) ^ 2 ≤ C ^ 2 + D ^ 2 + 1 := by
          have hc_le : |A (τ j) 1 0| ≤ C := (hφ_lt (ψ j)).le
          have hd_le : |A (τ j) 1 1| ≤ D := (hψ_lt j).le
          have hc_sq : A (τ j) 1 0 ^ 2 ≤ C ^ 2 := by
            nlinarith [sq_abs (A (τ j) 1 0), abs_nonneg (A (τ j) 1 0)]
          have hd_sq : A (τ j) 1 1 ^ 2 ≤ D ^ 2 := by
            nlinarith [sq_abs (A (τ j) 1 1), abs_nonneg (A (τ j) 1 1)]
          linarith
        have hden_pos : 0 < (A (τ j) 1 1) ^ 2 + (A (τ j) 1 0) ^ 2 := by
          have hdet := (A (τ j)).det_coe
          rw [Matrix.det_fin_two] at hdet
          by_contra h0
          have hc0 : A (τ j) 1 0 = 0 := by nlinarith
          have hd0 : A (τ j) 1 1 = 0 := by nlinarith
          rw [hc0, hd0] at hdet
          simp at hdet
        rw [one_div]
        exact inv_anti₀ hden_pos hden_le
      have hξ_inf : ξ = ∞ := by
        induction ξ using OnePoint.rec with
        | infty => rfl
        | coe x =>
          exfalso
          have hu_sub := (hu_lim'.comp hτ_mono.tendsto_atTop)
          simp only [boundaryPointToSphere_coe, upperHalfPlaneToSphere_apply] at hu_sub
          have hzc : Tendsto (fun j ↦ (((α (τ j) : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ))
              atTop (𝓝 (x : ℂ)) :=
            (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.tendsto_nhds_iff.mpr hu_sub
          have him0 := (Complex.continuous_im.tendsto (x : ℂ)).comp hzc
          simp only [Complex.ofReal_im] at him0
          have hpos : 0 < C ^ 2 + D ^ 2 + 1 := by nlinarith [sq_nonneg C, sq_nonneg D]
          obtain ⟨j, hj⟩ := eventually_atTop.mp (him0.eventually (Iio_mem_nhds (inv_pos.mpr hpos)))
          have h1 := him_ge j
          have h2 := hj j le_rfl
          dsimp at h2
          linarith
      subst hξ_inf
      rw [boundaryPointToSphere_infty] at hβ_lim
      have hβ_sub := hβ_lim.comp hψ_mono.tendsto_atTop
      have hnorm_β := tendsto_norm_atTop_of_tendsto_upperHalfPlaneToSphere hβ_sub
      have hC_pos : 0 < C := lt_of_le_of_lt (abs_nonneg _) (hφ_lt 0)
      have hD_pos : 0 < D := lt_of_le_of_lt (abs_nonneg _) (hψ_lt 0)
      let K₁ := C * |M₀ 0 0| + D * |M₀ 1 0| + 1
      let K₂ := C * |M₀ 0 1| + D * |M₀ 1 1| + 1
      have hK₁ : 0 < K₁ := by dsimp [K₁]; positivity
      have hK₂ : 0 < K₂ := by dsimp [K₂]; positivity
      have hB10_bdd (j : ℕ) : |B (ψ j) 1 0| ≤ K₁ := by
        have hB10 : B (ψ j) 1 0 = A (τ j) 1 0 * M₀ 0 0 + A (τ j) 1 1 * M₀ 1 0 := by
          simp [B, τ, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hB10]
        calc |A (τ j) 1 0 * M₀ 0 0 + A (τ j) 1 1 * M₀ 1 0|
            ≤ |A (τ j) 1 0| * |M₀ 0 0| + |A (τ j) 1 1| * |M₀ 1 0| := by
              simpa [abs_mul] using abs_add_le (A (τ j) 1 0 * M₀ 0 0) (A (τ j) 1 1 * M₀ 1 0)
          _ ≤ K₁ := by
              have h1 := add_le_add
                (mul_le_mul_of_nonneg_right (hφ_lt (ψ j)).le (abs_nonneg (M₀ 0 0)))
                (mul_le_mul_of_nonneg_right (hψ_lt j).le (abs_nonneg (M₀ 1 0)))
              have hadd : C * |M₀ 0 0| + D * |M₀ 1 0| ≤ K₁ := by simp only [K₁]; linarith
              change |A (φ (ψ j)) 1 0| * |M₀ 0 0| + |A (φ (ψ j)) 1 1| * |M₀ 1 0| ≤ K₁
              exact h1.trans hadd
      have hB11_bdd (j : ℕ) : |B (ψ j) 1 1| ≤ K₂ := by
        have hB11 : B (ψ j) 1 1 = A (τ j) 1 0 * M₀ 0 1 + A (τ j) 1 1 * M₀ 1 1 := by
          simp [B, τ, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hB11]
        calc |A (τ j) 1 0 * M₀ 0 1 + A (τ j) 1 1 * M₀ 1 1|
            ≤ |A (τ j) 1 0| * |M₀ 0 1| + |A (τ j) 1 1| * |M₀ 1 1| := by
              simpa [abs_mul] using abs_add_le (A (τ j) 1 0 * M₀ 0 1) (A (τ j) 1 1 * M₀ 1 1)
          _ ≤ K₂ := by
              have h1 := add_le_add
                (mul_le_mul_of_nonneg_right (hφ_lt (ψ j)).le (abs_nonneg (M₀ 0 1)))
                (mul_le_mul_of_nonneg_right (hψ_lt j).le (abs_nonneg (M₀ 1 1)))
              have hadd : C * |M₀ 0 1| + D * |M₀ 1 1| ≤ K₂ := by simp only [K₂]; linarith
              change |A (φ (ψ j)) 1 0| * |M₀ 0 1| + |A (φ (ψ j)) 1 1| * |M₀ 1 1| ≤ K₂
              exact h1.trans hadd
      have h_tendsto_of_ratio : ∀ {δ_seq : ℕ → Γ} {M_seq : ℕ → SL(2, ℝ)},
          (∀ m, (M_seq m : PSL(2, ℝ)) = δ_seq m) →
          (∀ R : ℝ, ∀ᶠ m in atTop,
            M_seq m 1 0 = 0 ∨ R < |M_seq m 0 0| / |M_seq m 1 0|) →
          Tendsto (fun m ↦ (δ_seq m : PSL(2, ℝ)) • (∞ : OnePoint ℝ)) atTop (𝓝 ∞) := by
        intro δ_seq M_seq hM_eq hratio
        rw [tendsto_nhds]
        intro U hU hinfU
        have hcomp_U : IsCompact (((↑) : ℝ → OnePoint ℝ) ⁻¹' Uᶜ) := by
          refine (OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff
            (s := ((↑) : ℝ → OnePoint ℝ) ⁻¹' Uᶜ)).mpr ?_
          have himg : ((↑) : ℝ → OnePoint ℝ) '' (((↑) : ℝ → OnePoint ℝ) ⁻¹' Uᶜ) = Uᶜ := by
            ext p
            induction p using OnePoint.rec with
            | infty => simp [hinfU]
            | coe x => simp
          rw [himg]
          exact hU.isClosed_compl.isCompact
        obtain ⟨R₀, hR₀⟩ := hcomp_U.isBounded.subset_closedBall (0 : ℝ)
        filter_upwards [hratio (max R₀ 1)] with m hm
        rw [Set.mem_preimage]
        by_contra hnotU
        rcases hm with hc0 | hgt
        · have hfix : (δ_seq m : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = ∞ := by
            rw [← hM_eq m]; exact (mk_smul_infty_eq_infty_iff (M_seq m)).mpr hc0
          exact hnotU (by simpa [hfix] using hinfU)
        · have hcne : M_seq m 1 0 ≠ 0 := by
            intro hc0; rw [hc0, abs_zero, div_zero] at hgt
            linarith [le_max_right R₀ 1]
          have hval : (δ_seq m : PSL(2, ℝ)) • (∞ : OnePoint ℝ) =
              ((M_seq m 0 0 / M_seq m 1 0 : ℝ) : OnePoint ℝ) := by
            rw [← hM_eq m]
            exact (mk_smul_infty_eq_coe_iff (A := M_seq m)).mpr
              ⟨hcne, (div_mul_cancel₀ _ hcne).symm⟩
          have hmem_c : ((M_seq m 0 0 / M_seq m 1 0 : ℝ) : OnePoint ℝ) ∈ Uᶜ := by
            rw [← hval]; exact hnotU
          have hball := Metric.mem_closedBall.mp (hR₀ hmem_c)
          rw [dist_zero_right, Real.norm_eq_abs, abs_div] at hball
          linarith [le_max_left R₀ 1]
      by_cases h00_bdd : BddAbove (Set.range fun j : ℕ ↦ |B (ψ j) 0 0|)
      · obtain ⟨K₀_raw, hK₀_raw⟩ := h00_bdd
        let K₀ := max K₀_raw 1
        have hK₀ : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have h00_le (j : ℕ) : |B (ψ j) 0 0| ≤ K₀ :=
          (hK₀_raw ⟨j, rfl⟩).trans (le_max_left _ _)
        have hc_zero : Tendsto (fun j ↦ |B (ψ j) 1 0|) atTop (𝓝 0) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          by_contra hnot
          have hfreq_c' : ∃ᶠ j in atTop, ε ≤ |B (ψ j) 1 0| :=
            (Filter.not_eventually.mp hnot).mono fun j hj ↦ by
              rw [dist_zero_right, Real.norm_eq_abs, abs_abs] at hj
              exact not_lt.mp hj
          obtain ⟨ρ, hρ_mono, hρ_ge⟩ := extraction_of_frequently_atTop hfreq_c'
          let K_B : ℝ := (K₀ * K₂ + 1) / ε + 1
          have hKB_pos : 0 < K_B := by dsimp [K_B]; positivity
          obtain ⟨m, hm⟩ := eventually_atTop.mp
            ((tendsto_atTop.mp (hnorm_β.comp hρ_mono.tendsto_atTop)) ((K₀ + K_B) ^ 2 + 1))
          have hdetB := (B (ψ (ρ m))).det_coe
          rw [Matrix.det_fin_two] at hdetB
          have h01_le : |B (ψ (ρ m)) 0 1| ≤ K_B := by
            have h1 : |B (ψ (ρ m)) 0 1| * |B (ψ (ρ m)) 1 0| ≤ K₀ * K₂ + 1 := by
              have h2 : B (ψ (ρ m)) 0 1 * B (ψ (ρ m)) 1 0 =
                  B (ψ (ρ m)) 0 0 * B (ψ (ρ m)) 1 1 - 1 := by linarith
              calc |B (ψ (ρ m)) 0 1| * |B (ψ (ρ m)) 1 0|
                  = |B (ψ (ρ m)) 0 1 * B (ψ (ρ m)) 1 0| := (abs_mul _ _).symm
                _ = |B (ψ (ρ m)) 0 0 * B (ψ (ρ m)) 1 1 - 1| := by rw [h2]
                _ ≤ |B (ψ (ρ m)) 0 0| * |B (ψ (ρ m)) 1 1| + 1 := by
                    simpa [abs_mul] using abs_sub (B (ψ (ρ m)) 0 0 * B (ψ (ρ m)) 1 1) 1
                _ ≤ K₀ * K₂ + 1 := by
                    nlinarith [h00_le (ρ m), hB11_bdd (ρ m), abs_nonneg (B (ψ (ρ m)) 0 0),
                      abs_nonneg (B (ψ (ρ m)) 1 1)]
            have h3 : |B (ψ (ρ m)) 0 1| * ε ≤ K₀ * K₂ + 1 :=
              le_trans (mul_le_mul_of_nonneg_left (hρ_ge m) (abs_nonneg _)) h1
            have h4 : |B (ψ (ρ m)) 0 1| ≤ (K₀ * K₂ + 1) / ε := (le_div_iff₀ hε).mpr h3
            dsimp [K_B]; linarith
          have hnorm_le : ‖(((β (ψ (ρ m)) : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)‖ ≤
              (K₀ + K_B) ^ 2 := by
            rw [← hB (ψ (ρ m)), UpperHalfPlane.pslMk_smul,
              UpperHalfPlane.coe_specialLinearGroup_apply]
            simp only [Algebra.algebraMap_self_apply, UpperHalfPlane.coe_I, norm_div]
            have hnum : ‖(B (ψ (ρ m)) 0 0 : ℂ) * Complex.I + B (ψ (ρ m)) 0 1‖ ≤ K₀ + K_B := by
              have h1 := norm_add_le ((B (ψ (ρ m)) 0 0 : ℂ) * Complex.I) (B (ψ (ρ m)) 0 1 : ℂ)
              have h00_norm : ‖(B (ψ (ρ m)) 0 0 : ℂ) * Complex.I‖ ≤ K₀ := by
                simpa [Complex.norm_real] using h00_le (ρ m)
              have h01_norm : ‖(B (ψ (ρ m)) 0 1 : ℂ)‖ ≤ K_B := by
                simpa [Complex.norm_real] using h01_le
              exact h1.trans (add_le_add h00_norm h01_norm)
            have hden_pos : 0 < ‖(B (ψ (ρ m)) 1 0 : ℂ) * Complex.I + B (ψ (ρ m)) 1 1‖ := by
              rw [norm_pos_iff]
              have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ (B (ψ (ρ m))))
                UpperHalfPlane.I
              simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using this
            have h11_le : |B (ψ (ρ m)) 1 1| ≤
                ‖(B (ψ (ρ m)) 1 0 : ℂ) * Complex.I + B (ψ (ρ m)) 1 1‖ := by
              have h1 := Complex.abs_re_le_norm
                ((B (ψ (ρ m)) 1 0 : ℂ) * Complex.I + B (ψ (ρ m)) 1 1)
              simpa using h1
            have h10_le' : |B (ψ (ρ m)) 1 0| ≤
                ‖(B (ψ (ρ m)) 1 0 : ℂ) * Complex.I + B (ψ (ρ m)) 1 1‖ := by
              have h1 := Complex.abs_im_le_norm
                ((B (ψ (ρ m)) 1 0 : ℂ) * Complex.I + B (ψ (ρ m)) 1 1)
              simpa using h1
            have hdet_le : (1 : ℝ) ≤ |B (ψ (ρ m)) 0 0| * |B (ψ (ρ m)) 1 1| +
                |B (ψ (ρ m)) 0 1| * |B (ψ (ρ m)) 1 0| := by
              calc (1 : ℝ) =
                  |B (ψ (ρ m)) 0 0 * B (ψ (ρ m)) 1 1 - B (ψ (ρ m)) 0 1 * B (ψ (ρ m)) 1 0| := by
                    rw [hdetB, abs_one]
                _ ≤ |B (ψ (ρ m)) 0 0| * |B (ψ (ρ m)) 1 1| +
                    |B (ψ (ρ m)) 0 1| * |B (ψ (ρ m)) 1 0| := by
                    simpa [abs_mul] using abs_sub (B (ψ (ρ m)) 0 0 * B (ψ (ρ m)) 1 1)
                      (B (ψ (ρ m)) 0 1 * B (ψ (ρ m)) 1 0)
            have hden_ge : 1 ≤
                (K₀ + K_B) * ‖(B (ψ (ρ m)) 1 0 : ℂ) * Complex.I + B (ψ (ρ m)) 1 1‖ := by
              nlinarith [h00_le (ρ m), h01_le, abs_nonneg (B (ψ (ρ m)) 0 0),
                abs_nonneg (B (ψ (ρ m)) 0 1)]
            rw [div_le_iff₀ hden_pos]
            nlinarith [hm m le_rfl]
          have hge := hm m le_rfl
          dsimp only [Function.comp_apply] at hge
          linarith
        by_cases hd_zero : Tendsto (fun j ↦ |B (ψ j) 1 1|) atTop (𝓝 0)
        · refine ⟨fun j ↦ (β (ψ j))⁻¹ ^ 2, h_tendsto_of_ratio (M_seq := fun j ↦ (B (ψ j))⁻¹ ^ 2)
            (fun j ↦ by simp [QuotientGroup.mk_inv, hB]) (fun R ↦ ?_)⟩
          have hsq10_lim : Tendsto (fun j ↦ |((B (ψ j))⁻¹ ^ 2) 1 0|) atTop (𝓝 0) := by
            refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun j ↦ ?_)
              (by simpa using hc_zero.mul_const (K₀ + K₂))
            have h10 : ((B (ψ j))⁻¹ ^ 2) 1 0 = -B (ψ j) 1 0 * (B (ψ j) 1 1 + B (ψ j) 0 0) := by
              simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
              ring
            rw [h10, abs_mul, abs_neg]
            exact mul_le_mul_of_nonneg_left
              ((abs_add_le _ _).trans (by linarith [h00_le j, hB11_bdd j])) (abs_nonneg _)
          have hsq00_lim : Tendsto (fun j ↦ |((B (ψ j))⁻¹ ^ 2) 0 0|) atTop (𝓝 1) := by
            have h00 (j : ℕ) : ((B (ψ j))⁻¹ ^ 2) 0 0 =
                B (ψ j) 1 1 ^ 2 + B (ψ j) 1 0 * B (ψ j) 0 1 := by
              simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
              ring
            have hdetB (j : ℕ) : B (ψ j) 1 0 * B (ψ j) 0 1 =
                B (ψ j) 0 0 * B (ψ j) 1 1 - 1 := by
              have h := (B (ψ j)).det_coe
              rw [Matrix.det_fin_two] at h
              linarith
            have hlim0 : Tendsto (fun j ↦ ((B (ψ j))⁻¹ ^ 2) 0 0) atTop (𝓝 (-1)) := by
              have h1 : Tendsto (fun j ↦ |B (ψ j) 1 1| ^ 2) atTop (𝓝 0) := by
                simpa using hd_zero.pow 2
              have h2 : Tendsto (fun j ↦ |B (ψ j) 1 1| ^ 2 + K₀ * |B (ψ j) 1 1|) atTop (𝓝 0) := by
                simpa using h1.add (hd_zero.const_mul K₀)
              have hdiff : Tendsto (fun j ↦ ((B (ψ j))⁻¹ ^ 2) 0 0 - (-1)) atTop (𝓝 0) := by
                refine squeeze_zero_norm' (Eventually.of_forall fun j ↦ ?_) h2
                have hring : ((B (ψ j))⁻¹ ^ 2) 0 0 - (-1) =
                    B (ψ j) 1 1 ^ 2 + B (ψ j) 0 0 * B (ψ j) 1 1 := by
                  rw [h00 j, hdetB j]; ring
                rw [Real.norm_eq_abs, hring]
                calc |B (ψ j) 1 1 ^ 2 + B (ψ j) 0 0 * B (ψ j) 1 1|
                    ≤ |B (ψ j) 1 1 ^ 2| + |B (ψ j) 0 0 * B (ψ j) 1 1| := abs_add_le _ _
                  _ = |B (ψ j) 1 1| ^ 2 + |B (ψ j) 0 0| * |B (ψ j) 1 1| := by
                      rw [abs_pow, abs_mul]
                  _ ≤ |B (ψ j) 1 1| ^ 2 + K₀ * |B (ψ j) 1 1| :=
                      add_le_add_right (mul_le_mul_of_nonneg_right (h00_le j) (abs_nonneg _)) _
              simpa using hdiff.add_const (-1)
            have habs_cont : Tendsto (fun j ↦ |((B (ψ j))⁻¹ ^ 2) 0 0|) atTop (𝓝 |-1|) :=
              continuous_abs.continuousAt.tendsto.comp hlim0
            simpa using habs_cont
          let R' := max R 1
          have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
          filter_upwards [hsq00_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
            hsq10_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) / R'))] with
            j hj0 hj1
          rcases eq_or_ne (((B (ψ j))⁻¹ ^ 2) 1 0) 0 with hc0 | hcne
          · exact Or.inl hc0
          · right
            have h1 : |((B (ψ j))⁻¹ ^ 2) 1 0| * R' < 1 / 2 := by
              have := (mul_lt_mul_iff_left₀ hR').mpr hj1
              rw [div_mul_cancel₀ _ hR'.ne'] at this
              exact this
            have h2 : R * |((B (ψ j))⁻¹ ^ 2) 1 0| < |((B (ψ j))⁻¹ ^ 2) 0 0| := by
              nlinarith [le_max_left R 1, abs_nonneg (((B (ψ j))⁻¹ ^ 2) 1 0)]
            exact (lt_div_iff₀ (abs_pos.mpr hcne)).mpr h2
        · rw [Metric.tendsto_nhds] at hd_zero
          push Not at hd_zero
          obtain ⟨δ, hδ, hfreq_d'⟩ := hd_zero
          obtain ⟨ρ, hρ_mono, hρ_ge⟩ := extraction_of_frequently_atTop hfreq_d'
          refine ⟨fun m ↦ (β (ψ (ρ m)))⁻¹, h_tendsto_of_ratio (M_seq := fun m ↦ (B (ψ (ρ m)))⁻¹)
            (fun m ↦ by simp [QuotientGroup.mk_inv, hB]) (fun R ↦ ?_)⟩
          let R' := max R 1
          have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
          have hc_sub := hc_zero.comp hρ_mono.tendsto_atTop
          filter_upwards [hc_sub.eventually
            (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / R'))] with m hm
          have hinv10 : ((B (ψ (ρ m)))⁻¹) 1 0 = -B (ψ (ρ m)) 1 0 := by simp
          have hinv00 : ((B (ψ (ρ m)))⁻¹) 0 0 = B (ψ (ρ m)) 1 1 := by simp
          rw [hinv10, hinv00, abs_neg]
          rcases eq_or_ne (B (ψ (ρ m)) 1 0) 0 with hc0 | hcne
          · exact Or.inl (by simp [hc0])
          · right
            have hd_ge' : δ ≤ |B (ψ (ρ m)) 1 1| := by
              have h1 := hρ_ge m
              rw [dist_zero_right, Real.norm_eq_abs, abs_abs] at h1
              exact h1
            have h1 : |B (ψ (ρ m)) 1 0| * R' < δ := by
              have := (mul_lt_mul_iff_left₀ hR').mpr hm
              rw [div_mul_cancel₀ _ hR'.ne'] at this
              exact this
            have h2 : R * |B (ψ (ρ m)) 1 0| < |B (ψ (ρ m)) 1 1| := by
              nlinarith [le_max_left R 1, abs_nonneg (B (ψ (ρ m)) 1 0)]
            exact (lt_div_iff₀ (abs_pos.mpr hcne)).mpr h2
      · have hex_00 : ∀ m : ℕ, ∃ j : ℕ, (m : ℝ) * K₁ < |B (ψ j) 0 0| := by
          intro m
          by_contra hnot
          push Not at hnot
          exact h00_bdd ⟨(m : ℝ) * K₁, by rintro _ ⟨j, rfl⟩; exact hnot j⟩
        choose ρ hρ using hex_00
        refine ⟨fun m ↦ β (ψ (ρ m)), h_tendsto_of_ratio (M_seq := fun m ↦ B (ψ (ρ m)))
          (fun m ↦ hB (ψ (ρ m))) (fun R ↦ ?_)⟩
        obtain ⟨M, hM⟩ := exists_nat_gt (max R 1)
        refine eventually_atTop.mpr ⟨M, fun m hmM ↦ ?_⟩
        rcases eq_or_ne (B (ψ (ρ m)) 1 0) 0 with hc0 | hcne
        · exact Or.inl hc0
        · right
          have h1 : R < (m : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left R 1) hM)
            (Nat.cast_le.mpr hmM)
          have h2 : R * |B (ψ (ρ m)) 1 0| < |B (ψ (ρ m)) 0 0| := by
            have h3 : (m : ℝ) * |B (ψ (ρ m)) 1 0| ≤ (m : ℝ) * K₁ :=
              mul_le_mul_of_nonneg_left (hB10_bdd (ρ m)) (Nat.cast_nonneg m)
            have h4 : R * |B (ψ (ρ m)) 1 0| ≤ (m : ℝ) * |B (ψ (ρ m)) 1 0| :=
              mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)
            linarith [hρ m]
          exact (lt_div_iff₀ (abs_pos.mpr hcne)).mpr h2

/-! ### Weak-Stable Leaf Density in `Ω_h` -/

/-- For a non-elementary discrete subgroup `Γ ≤ PSL(2, ℝ)` and any vector `w ∈ PSL(2, ℝ)` with
`w • ∞ ∈ Λ(Γ)`, the weak-stable leaf `g_ℝ(h_ℝ(unitTangentProj Γ w))` is dense in `Ω_h`. -/
theorem closure_geodesic_horocycle_eq_nonWandering (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] (hne : IsNonElementary Γ) {w : PSL(2, ℝ)}
    (hw : w • (∞ : OnePoint ℝ) ∈ limitSet Γ) :
    closure {x : UnitTangentSurface Γ |
      ∃ t s : ℝ, surfaceGeodesicFlow Γ t (surfaceHorocycleFlow Γ s (unitTangentProj Γ w)) = x} =
      nonWanderingHorocycle Γ := by
  have := continuousSMul_psl_onePoint
  refine Subset.antisymm (closure_minimal ?_ (isClosed_nonWanderingHorocycle Γ)) ?_
  · rintro _ ⟨t, s, rfl⟩
    rw [surfaceHorocycleFlow_unitTangentProj, surfaceGeodesicFlow_unitTangentProj,
      mem_nonWanderingHorocycle_iff, geodesicFlow_smul_infty, horocycleFlow_smul_infty]
    exact hw
  · intro v hv
    obtain ⟨gv, rfl⟩ := unitTangentProj_surjective Γ v
    have hv_lim : gv • (∞ : OnePoint ℝ) ∈ limitSet Γ :=
      (mem_nonWanderingHorocycle_iff Γ gv).mp hv
    have hΓw_disc : DiscreteTopology (conjSubgroup w Γ) := discreteTopology_conjSubgroup w Γ
    have hΓw_ne : IsNonElementary (conjSubgroup w Γ) := isNonElementary_conjSubgroup w hne
    have hwinv_lim : w⁻¹ • (gv • (∞ : OnePoint ℝ)) ∈ limitSet (conjSubgroup w Γ) := by
      rw [mem_limitSet_conjSubgroup_iff, smul_inv_smul]
      exact hv_lim
    obtain ⟨β, hβ_lim⟩ :=
      exists_smul_infty_tendsto_of_mem_limitSet (conjSubgroup w Γ) hΓw_ne hwinv_lim
    let γ : ℕ → Γ := fun n ↦ ⟨w * (β n : PSL(2, ℝ)) * w⁻¹, (β n).2⟩
    have hγ_inf : Tendsto (fun n ↦ (γ n : PSL(2, ℝ)) • (w • (∞ : OnePoint ℝ))) atTop
        (𝓝 (gv • (∞ : OnePoint ℝ))) := by
      have h1 := (continuous_const_smul w).tendsto _ |>.comp hβ_lim
      rw [smul_inv_smul] at h1
      refine h1.congr fun n ↦ ?_
      dsimp [γ, Function.comp_apply]
      simp [mul_smul]
    obtain ⟨k, k₀, hk_inf, hk₀_inf, hk_lim⟩ := exists_tendsto_smul_infty_eq hγ_inf
    have hfix (n : ℕ) : ((k n)⁻¹ * (γ n : PSL(2, ℝ)) * w) • (∞ : OnePoint ℝ) = ∞ := by
      rw [mul_smul, mul_smul, ← hk_inf n, inv_smul_smul]
    have hdecomp (n : ℕ) : ∃ s t : ℝ,
        (γ n : PSL(2, ℝ)) * horocycleFlow (-s) w = k n * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) := by
      obtain ⟨s, t, hst⟩ := exists_eq_upperRightHom_mul_dilation (hfix n)
      refine ⟨Real.exp (-t) * s, t, ?_⟩
      have hconj := geodesicFlow_horocycleFlow t s (k n)
      simp only [horocycleFlow_def, geodesicFlow_def] at hconj
      have hprod : (γ n : PSL(2, ℝ)) * w =
          (k n * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))) * upperRightHom (Real.exp (-t) * s) := by
        calc (γ n : PSL(2, ℝ)) * w
            = k n * ((k n)⁻¹ * (γ n : PSL(2, ℝ)) * w) := by group
          _ = k n * upperRightHom s * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) := by
              rw [hst, ← mul_assoc]
          _ = (k n * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))) *
                upperRightHom (Real.exp (-t) * s) := by
              rw [hconj, mul_assoc]
      rw [horocycleFlow_def, ← mul_assoc, hprod, mul_assoc, ← AddChar.map_add_eq_mul,
        add_neg_cancel, AddChar.map_zero_eq_one, mul_one]
    choose s t hst using hdecomp
    have hfix₀ : (k₀⁻¹ * gv) • (∞ : OnePoint ℝ) = ∞ := by
      rw [mul_smul k₀⁻¹ gv ∞, ← hk₀_inf, inv_smul_smul]
    obtain ⟨s₀, t₀, hst₀⟩ := exists_eq_upperRightHom_mul_dilation hfix₀
    have hgv_eq : gv = k₀ * upperRightHom s₀ * ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ)) := by
      calc gv = k₀ * (k₀⁻¹ * gv) := by group
        _ = k₀ * (upperRightHom s₀ * ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ))) := by rw [hst₀]
        _ = k₀ * upperRightHom s₀ * ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ)) := by group
    let r₀ : ℝ := Real.exp (-t₀) * s₀
    have hgv_eq' : gv = (k₀ * ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ))) * upperRightHom r₀ := by
      have hgh := geodesicFlow_horocycleFlow t₀ s₀ k₀
      simp only [horocycleFlow_def, geodesicFlow_def] at hgh
      rw [hgv_eq, hgh, mul_assoc]
    let s' : ℕ → ℝ := fun n ↦ -s n + Real.exp (t₀ - t n) * r₀
    have hprod_eq' (n : ℕ) :
        (γ n : PSL(2, ℝ)) * geodesicFlow (t₀ - t n) (horocycleFlow (s' n) w) =
          (k n * ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ))) * upperRightHom r₀ := by
      have h1 : horocycleFlow (s' n) w =
          horocycleFlow (Real.exp (t₀ - t n) * r₀) (horocycleFlow (-s n) w) := by
        dsimp [s']
        rw [horocycleFlow_add]
      have h2 : geodesicFlow (t₀ - t n) (horocycleFlow (s' n) w) =
          horocycleFlow r₀ (geodesicFlow (t₀ - t n) (horocycleFlow (-s n) w)) := by
        rw [h1, geodesicFlow_horocycleFlow, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, one_mul]
      rw [h2, mul_horocycleFlow, horocycleFlow_def, geodesicFlow_def, ← mul_assoc, hst n,
        mul_assoc (k n), ← QuotientGroup.mk_mul, ← dilation_add, add_sub_cancel]
    have hlim_gv : Tendsto
        (fun n ↦ (γ n : PSL(2, ℝ)) * geodesicFlow (t₀ - t n) (horocycleFlow (s' n) w))
        atTop (𝓝 gv) := by
      have h1 : Tendsto (fun n ↦ (k n * ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ))) * upperRightHom r₀)
          atTop (𝓝 ((k₀ * ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ))) * upperRightHom r₀)) :=
        (hk_lim.mul tendsto_const_nhds).mul tendsto_const_nhds
      rw [← hgv_eq'] at h1
      exact h1.congr fun n ↦ (hprod_eq' n).symm
    have hproj_lim : Tendsto
        (fun n ↦ unitTangentProj Γ
          ((γ n : PSL(2, ℝ)) * geodesicFlow (t₀ - t n) (horocycleFlow (s' n) w)))
        atTop (𝓝 (unitTangentProj Γ gv)) :=
      ((continuous_unitTangentProj Γ).tendsto gv).comp hlim_gv
    refine mem_closure_of_tendsto hproj_lim (Eventually.of_forall fun n ↦ ?_)
    refine ⟨t₀ - t n, s' n, ?_⟩
    rw [surfaceHorocycleFlow_unitTangentProj, surfaceGeodesicFlow_unitTangentProj,
      unitTangentProj_smul]

end Papers.arxiv_2512_13519
