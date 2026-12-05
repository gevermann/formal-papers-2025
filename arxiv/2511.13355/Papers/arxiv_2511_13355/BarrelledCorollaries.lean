module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Sobota, "A small remark on
   small-dimensional normed barrelled spaces", arXiv:2511.13355,
   https://arxiv.org/abs/2511.13355. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13355.Defs
public import Papers.arxiv_2511_13355.DaggerPrime
public import Papers.arxiv_2511_13355.MixedRadixProduct
public import PaperLib.Analysis.LocallyConvex.BarrelledDimension
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Main Theorem, Corollaries, and Open Questions (`arXiv:2511.13355`)

This module completes the formalization of `arXiv:2511.13355` (`main-rev-02.tex`) for Banach and
normed barrelled spaces:

1. `satisfiesDaggerPrime_lp_two`: explicit Banach-space witness of property $(\dagger')$ on `ℓ²(ℕ)`.
2. `thm_main_dense`, `cor_covN`, and `thm_main`: the dense-span main theorem, the dimension lower
   bound `cov(𝓝) ≤ Module.rank 𝕜 E` for every infinite-dimensional normed barrelled space, and
   the sharp repair of the main theorem for any infinite-dimensional barrelled span.
3. `thm_main_nonvacuity` and `cor_covN_nonvacuity`: joint-hypothesis non-vacuity witnesses on
   `ℓ²(ℕ)`.
4. `covLebesgueNull_le_normBarrelledDim`, `covLebesgueNull_le_normBarrelledDim_le_nonMeager`,
   `cor_y_covN`, `question_one_affirmative`, `cor_b_covN_y_of_bounding_lt_cov`,
   `cor_b_covN_y_of_cov_lt_bounding`, and `cor_b_covN_y`: cardinal bounds on `𝔶`, affirmative
   answer to Question 1, and conditional separation consequences.
5. `NormBarrelledDimEqNonMeagerQuestion`: the open ZFC question asking whether `𝔶 = non(𝓜)`.

All theorems use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2511_13355

public section

open scoped Cardinal

universe u

/-! ### Helper lemmas -/

private lemma not_finiteDimensional_lp_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s c hsum n hn
    have heval : (∑ i ∈ s, c i • v i) n = 0 := by rw [hsum]; rfl
    have hcoord : (∑ i ∈ s, c i • v i) n = c n := by
      rw [lp.coeFn_sum]
      simp only [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, v,
        lp.coeFn_single]
      rw [Finset.sum_eq_single n (fun i _ hin ↦ by simp [Pi.single_eq_of_ne (Ne.symm hin)])
        (fun hns ↦ absurd hn hns)]
      simp
    linarith
  let k := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + 1
  have hle := (hli.comp (fun i : Fin k ↦ i.1) Fin.val_injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

private lemma barrelledSpace_of_linearEquiv_isometry
    {𝕜 E F : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [BarrelledSpace 𝕜 E]
    (e : E ≃ₗ[𝕜] F) (he : ∀ x : E, ‖e x‖ = ‖x‖) :
    BarrelledSpace 𝕜 F := by
  have he_isom : Isometry e := AddMonoidHomClass.isometry_of_norm e he
  have hsymm_isom : Isometry e.symm := AddMonoidHomClass.isometry_of_norm e.symm fun y ↦ by
    simpa using (he (e.symm y)).symm
  let hHomeo : E ≃ₜ F := ⟨e.toEquiv, he_isom.continuous, hsymm_isom.continuous⟩
  exact BarrelledSpace.of_isOpenMap_surjective e.toLinearMap he_isom.continuous
    hHomeo.isOpenMap e.surjective

private lemma not_finiteDimensional_of_aleph0_lt_rank
    {𝕜 : Type} {E : Type u} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (hlt : Cardinal.lift.{u, 0} ℵ₀ < Module.rank 𝕜 E) :
    ¬ FiniteDimensional 𝕜 E := by
  intro hfin
  have hlt' : Module.rank 𝕜 E < ℵ₀ := Module.rank_lt_aleph0 𝕜 E
  have hlt'' : Cardinal.lift.{u, 0} ℵ₀ < ℵ₀ := hlt.trans hlt'
  rw [Cardinal.lift_aleph0] at hlt''
  exact lt_irrefl _ hlt''

/-! ### 1. Explicit Banach-space witness of $(\dagger')$ on `ℓ²(ℕ)` -/

/-- Explicit witness of property $(\dagger')$ on the infinite-dimensional real Banach space
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem satisfiesDaggerPrime_lp_two :
    CompleteSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      SatisfiesDaggerPrime ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  ⟨inferInstance, prop_daggerprim not_finiteDimensional_lp_two⟩

/-! ### 2. Main theorem and dimension lower bound (`cor:covN`) -/

/-- Dense-span main theorem (generalizing `thm:main` to all infinite-dimensional normed spaces, in
particular Banach spaces): if `A` is a subset of an infinite-dimensional normed space `E` whose
linear span is barrelled and dense in `E`, then `#A ≥ Cardinal.lift covLebesgueNull`. -/
theorem thm_main_dense {𝕜 : Type*} {E : Type u} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) (A : Set E)
    (hb : BarrelledSpace 𝕜 (Submodule.span 𝕜 A)) (hd : Dense (Submodule.span 𝕜 A : Set E)) :
    Cardinal.lift.{u, 0} covLebesgueNull ≤ #A :=
  thm_main_of_daggerPrime_dense (prop_daggerprim hinf) A hb hd

/-- Every infinite-dimensional normed barrelled space `E` over `ℝ` or `ℂ` has Hamel dimension at
least `covLebesgueNull`. -/
theorem cor_covN {𝕜 : Type*} {E : Type u} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [BarrelledSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    Cardinal.lift.{u, 0} covLebesgueNull ≤ Module.rank 𝕜 E := by
  let C := UniformSpace.Completion E
  let ι : E →ₗᵢ[𝕜] C := UniformSpace.Completion.toComplₗᵢ
  have hC_inf : ¬ FiniteDimensional 𝕜 C := fun hC_fin ↦
    hinf (Module.Finite.of_injective ι.toLinearMap ι.injective)
  let b := Module.Basis.ofVectorSpace 𝕜 E
  let B := Module.Basis.ofVectorSpaceIndex 𝕜 E
  let A : Set C := Set.range fun w : B ↦ ι (b w)
  have hspan_eq : Submodule.span 𝕜 A = LinearMap.range ι.toLinearMap := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩
      exact ⟨b w, rfl⟩
    · rintro _ ⟨x, rfl⟩
      have hx : x ∈ Submodule.span 𝕜 (Set.range b) := by
        rw [b.span_eq]
        trivial
      have hmap : ι x ∈ (Submodule.span 𝕜 (Set.range b)).map ι.toLinearMap :=
        Submodule.mem_map_of_mem hx
      have himg : (ι.toLinearMap '' Set.range b) = A := by
        ext z
        exact ⟨by rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨w, rfl⟩,
          by rintro ⟨w, rfl⟩; exact ⟨b w, ⟨w, rfl⟩, rfl⟩⟩
      rw [Submodule.map_span, himg] at hmap
      exact hmap
  have hd : Dense (Submodule.span 𝕜 A : Set C) := by
    rw [hspan_eq]
    have hrange : (LinearMap.range ι.toLinearMap : Set C) =
        Set.range ((↑) : E → UniformSpace.Completion E) := by
      ext y
      exact Iff.rfl
    rw [hrange]
    exact UniformSpace.Completion.denseRange_coe
  let e : E ≃ₗ[𝕜] Submodule.span 𝕜 A :=
    (LinearEquiv.ofInjective ι.toLinearMap ι.injective).trans
      (LinearEquiv.ofEq _ _ hspan_eq.symm)
  have hb : BarrelledSpace 𝕜 (Submodule.span 𝕜 A) :=
    barrelledSpace_of_linearEquiv_isometry e fun x ↦ by
      change ‖((e x : Submodule.span 𝕜 A) : C)‖ = ‖x‖
      have hval : ((e x : Submodule.span 𝕜 A) : C) = ι x := rfl
      rw [hval, ι.norm_map]
  have hcov : Cardinal.lift.{u, 0} covLebesgueNull ≤ #A := thm_main_dense hC_inf A hb hd
  have hcard : #A ≤ #B := Cardinal.mk_range_le
  have hrank : #B = Module.rank 𝕜 E := b.mk_eq_rank''
  exact hcov.trans (hcard.trans_eq hrank)

/-- Widest sharp form of the main theorem (generalizing to arbitrary normed ambient spaces): if `A`
is a subset of a normed space `E` whose linear span is barrelled and infinite-dimensional, then
`#A ≥ Cardinal.lift covLebesgueNull`. -/
theorem thm_main {𝕜 : Type*} {E : Type u} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (A : Set E) (hb : BarrelledSpace 𝕜 (Submodule.span 𝕜 A))
    (hAinf : ¬ FiniteDimensional 𝕜 (Submodule.span 𝕜 A)) :
    Cardinal.lift.{u, 0} covLebesgueNull ≤ #A :=
  (cor_covN hAinf).trans (by simpa using (rank_span_le (R := 𝕜) A))

/-! ### 3. Non-vacuity witnesses -/

/-- Non-vacuity witness for `cor_covN`: `lp (fun _ : ℕ ↦ ℝ) 2` is an infinite-dimensional
barrelled normed space. -/
theorem cor_covN_nonvacuity :
    BarrelledSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧ ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  ⟨BaireSpace.instBarrelledSpace, not_finiteDimensional_lp_two⟩

/-- Non-vacuity witness for `thm_main` and `thm_main_dense`: on `E = lp (fun _ : ℕ ↦ ℝ) 2`, the
strictly proper subset `A = {x : E | x 0 ≠ 0}` is nonempty and spans `⊤`, hence has dense,
infinite-dimensional, barrelled span. -/
theorem thm_main_nonvacuity :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (A : Set E),
      A.Nonempty ∧ A ≠ Set.univ ∧ ¬ FiniteDimensional ℝ E ∧
        BarrelledSpace ℝ (Submodule.span ℝ A) ∧
        Dense (Submodule.span ℝ A : Set E) ∧
        ¬ FiniteDimensional ℝ (Submodule.span ℝ A) := by
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let A : Set E := {x : E | x 0 ≠ 0}
  let e₀ : E := lp.single 2 0 (1 : ℝ)
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_mem : e₀ ∈ A := by
    change e₀ 0 ≠ 0
    rw [he₀_0]
    exact one_ne_zero
  have hA_ne : A.Nonempty := ⟨e₀, he₀_mem⟩
  have hA_proper : A ≠ Set.univ := by
    intro h
    have h0 : (0 : E) ∈ A := h ▸ Set.mem_univ 0
    exact h0 (by simp)
  have hspan_top : Submodule.span ℝ A = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx0 : x 0 = 0
    · have hsum_mem : x + e₀ ∈ A := by
        change (x + e₀) 0 ≠ 0
        rw [lp.coeFn_add, Pi.add_apply, hx0, he₀_0, zero_add]
        exact one_ne_zero
      have hsub : x = (x + e₀) - e₀ := by abel
      rw [hsub]
      exact Submodule.sub_mem _ (Submodule.subset_span hsum_mem)
        (Submodule.subset_span he₀_mem)
    · exact Submodule.subset_span hx0
  have hd : Dense (Submodule.span ℝ A : Set E) := by
    rw [hspan_top]
    exact dense_univ
  let e : E ≃ₗ[ℝ] Submodule.span ℝ A :=
    Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ (Submodule.span ℝ A) hspan_top.symm)
  have hb_E : BarrelledSpace ℝ E := cor_covN_nonvacuity.1
  have hb_span : BarrelledSpace ℝ (Submodule.span ℝ A) :=
    barrelledSpace_of_linearEquiv_isometry e fun x ↦ by
      change ‖((e x : Submodule.span ℝ A) : E)‖ = ‖x‖
      rfl
  have hAinf : ¬ FiniteDimensional ℝ (Submodule.span ℝ A) := fun hfin ↦
    not_finiteDimensional_lp_two (Module.Finite.equiv e.symm)
  exact ⟨E, inferInstance, inferInstance, inferInstance, A,
    hA_ne, hA_proper, not_finiteDimensional_lp_two, hb_span, hd, hAinf⟩

/-! ### 4. Cardinal bounds on `𝔶`, Question 1, and consistency corollaries -/

/-- The minimum Hamel dimension of an infinite-dimensional normed barrelled space is at least
`covLebesgueNull`. -/
theorem covLebesgueNull_le_normBarrelledDim (𝕜 : Type) [RCLike 𝕜] :
    covLebesgueNull ≤ NormedSpace.normBarrelledDim 𝕜 := by
  obtain ⟨E, _, _, hBar, hinf, hrank⟩ :=
    NormedSpace.exists_barrelledSpace_rank_eq_normBarrelledDim 𝕜
  have h := cor_covN (𝕜 := 𝕜) (E := E) hinf
  simpa [hrank] using h

/-- Standard-axioms sandwich: `cov(𝓝) ≤ 𝔶 ≤ non(𝓜)`. -/
theorem covLebesgueNull_le_normBarrelledDim_le_nonMeager (𝕜 : Type) [RCLike 𝕜] :
    covLebesgueNull ≤ NormedSpace.normBarrelledDim 𝕜 ∧
      NormedSpace.normBarrelledDim 𝕜 ≤ nonMeager :=
  ⟨covLebesgueNull_le_normBarrelledDim 𝕜, NormedSpace.normBarrelledDim_le_nonMeager 𝕜⟩

/-- **Corollary `cor:y_covN`**: `max(𝔟, cov(𝓝)) ≤ 𝔶 ≤ non(𝓜)`. -/
theorem cor_y_covN (𝕜 : Type) [RCLike 𝕜] :
    max boundingNumber covLebesgueNull ≤ NormedSpace.normBarrelledDim 𝕜 ∧
      NormedSpace.normBarrelledDim 𝕜 ≤ nonMeager :=
  ⟨max_le (NormedSpace.boundingNumber_le_normBarrelledDim 𝕜)
      (covLebesgueNull_le_normBarrelledDim 𝕜),
    NormedSpace.normBarrelledDim_le_nonMeager 𝕜⟩

/-- Affirmative answer to **Question 1**: every infinite-dimensional barrelled subspace of an
infinite-dimensional Banach space has Hamel dimension at least `cov(𝓝)`, and hence
`cov(𝓝) ≤ 𝔶`. -/
theorem question_one_affirmative (𝕜 : Type) [RCLike 𝕜] :
    (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
      ¬ FiniteDimensional 𝕜 E →
        ∀ Y : Submodule 𝕜 E, BarrelledSpace 𝕜 Y → ¬ FiniteDimensional 𝕜 Y →
          Cardinal.lift.{u, 0} covLebesgueNull ≤ Module.rank 𝕜 Y) ∧
      covLebesgueNull ≤ NormedSpace.normBarrelledDim 𝕜 := by
  refine ⟨fun {E} _ _ _ hinf Y hYb hYinf ↦ ?_, covLebesgueNull_le_normBarrelledDim 𝕜⟩
  let b := Module.Basis.ofVectorSpace 𝕜 Y
  let B := Module.Basis.ofVectorSpaceIndex 𝕜 Y
  let A : Set E := Set.range fun w : B ↦ (b w : E)
  have hspan_eq : Submodule.span 𝕜 A = Y := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩
      exact (b w).2
    · intro y hy
      have hy' : (⟨y, hy⟩ : Y) ∈ Submodule.span 𝕜 (Set.range b) := by
        rw [b.span_eq]
        trivial
      have hmap : Y.subtype ⟨y, hy⟩ ∈ (Submodule.span 𝕜 (Set.range b)).map Y.subtype :=
        Submodule.mem_map_of_mem hy'
      have himg : (Y.subtype '' Set.range b) = A := by
        ext z
        exact ⟨by rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨w, rfl⟩,
          by rintro ⟨w, rfl⟩; exact ⟨b w, ⟨w, rfl⟩, rfl⟩⟩
      rw [Submodule.map_span, himg] at hmap
      exact hmap
  let e : Y ≃ₗ[𝕜] Submodule.span 𝕜 A := LinearEquiv.ofEq Y (Submodule.span 𝕜 A) hspan_eq.symm
  have hb_span : BarrelledSpace 𝕜 (Submodule.span 𝕜 A) :=
    barrelledSpace_of_linearEquiv_isometry e fun x ↦ by
      change ‖((e x : Submodule.span 𝕜 A) : E)‖ = ‖(x : E)‖
      rfl
  have hAinf : ¬ FiniteDimensional 𝕜 (Submodule.span 𝕜 A) := fun hfin ↦
    hYinf (Module.Finite.equiv e.symm)
  have hcov : Cardinal.lift.{u, 0} covLebesgueNull ≤ #A := thm_main A hb_span hAinf
  have hcard : #A ≤ #B := Cardinal.mk_range_le
  have hrank : #B = Module.rank 𝕜 Y := b.mk_eq_rank''
  exact hcov.trans (hcard.trans_eq hrank)

/-- First branch of **Corollary `cor:b_covN_y`** (using only standard Lean axioms): assuming
`𝔟 < cov(𝓝)`, no infinite-dimensional Banach space contains a barrelled subspace of dimension `𝔟`,
and hence `𝔟 < 𝔶`. -/
theorem cor_b_covN_y_of_bounding_lt_cov (𝕜 : Type) [RCLike 𝕜]
    (hlt : boundingNumber < covLebesgueNull) :
    (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
      ¬ FiniteDimensional 𝕜 E →
        ¬ ∃ Y : Submodule 𝕜 E,
          BarrelledSpace 𝕜 Y ∧ Module.rank 𝕜 Y = Cardinal.lift.{u, 0} boundingNumber) ∧
      boundingNumber < NormedSpace.normBarrelledDim 𝕜 := by
  refine ⟨fun {E} _ _ _ _ ⟨Y, hYb, hYrank⟩ ↦ ?_,
    hlt.trans_le (covLebesgueNull_le_normBarrelledDim 𝕜)⟩
  have hlt0 : Cardinal.lift.{u, 0} ℵ₀ < Module.rank 𝕜 Y := by
    rw [hYrank, Cardinal.lift_lt]
    exact Cardinal.aleph0_lt_aleph_one.trans_le Cardinal.aleph_one_le_boundingNumber
  have hYinf : ¬ FiniteDimensional 𝕜 Y := not_finiteDimensional_of_aleph0_lt_rank hlt0
  have hcov := cor_covN (𝕜 := 𝕜) (E := Y) hYinf
  rw [hYrank, Cardinal.lift_le] at hcov
  exact not_le_of_gt hlt hcov

/-- Second branch of **Corollary `cor:b_covN_y`**: assuming `cov(𝓝) < 𝔟`, no infinite-dimensional
Banach space contains a barrelled subspace of dimension `cov(𝓝)`, and hence `cov(𝓝) < 𝔶`. -/
theorem cor_b_covN_y_of_cov_lt_bounding (𝕜 : Type) [RCLike 𝕜]
    (hlt : covLebesgueNull < boundingNumber) :
    (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
      ¬ FiniteDimensional 𝕜 E →
        ¬ ∃ Y : Submodule 𝕜 E,
          BarrelledSpace 𝕜 Y ∧ Module.rank 𝕜 Y = Cardinal.lift.{u, 0} covLebesgueNull) ∧
      covLebesgueNull < NormedSpace.normBarrelledDim 𝕜 := by
  refine ⟨fun {E} _ _ _ _ ⟨Y, hYb, hYrank⟩ ↦ ?_,
    hlt.trans_le (NormedSpace.boundingNumber_le_normBarrelledDim 𝕜)⟩
  have hlt0 : Cardinal.lift.{u, 0} ℵ₀ < Module.rank 𝕜 Y := by
    rw [hYrank, Cardinal.lift_lt]
    exact Cardinal.aleph0_lt_aleph_one.trans_le PaperLib.Cardinal.aleph_one_le_covLebesgueNull
  have hYinf : ¬ FiniteDimensional 𝕜 Y := not_finiteDimensional_of_aleph0_lt_rank hlt0
  have hbd := NormedSpace.boundingNumber_le_rank_of_barrelledSpace (𝕜 := 𝕜) (E := Y) hYinf
  rw [hYrank, Cardinal.lift_le] at hbd
  exact not_le_of_gt hlt hbd

/-- **Corollary `cor:b_covN_y`**: conditional on the ZFC-consistent strict inequalities `𝔟 < cov(𝓝)`
or `cov(𝓝) < 𝔟`, no infinite-dimensional Banach space contains a barrelled subspace of dimension
`𝔟` (respectively `cov(𝓝)`), and therefore `𝔟 < 𝔶` (respectively `cov(𝓝) < 𝔶`). -/
theorem cor_b_covN_y (𝕜 : Type) [RCLike 𝕜] :
    (boundingNumber < covLebesgueNull →
      (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
        ¬ FiniteDimensional 𝕜 E →
          ¬ ∃ Y : Submodule 𝕜 E,
            BarrelledSpace 𝕜 Y ∧ Module.rank 𝕜 Y = Cardinal.lift.{u, 0} boundingNumber) ∧
        boundingNumber < NormedSpace.normBarrelledDim 𝕜) ∧
    (covLebesgueNull < boundingNumber →
      (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
        ¬ FiniteDimensional 𝕜 E →
          ¬ ∃ Y : Submodule 𝕜 E,
            BarrelledSpace 𝕜 Y ∧ Module.rank 𝕜 Y = Cardinal.lift.{u, 0} covLebesgueNull) ∧
        covLebesgueNull < NormedSpace.normBarrelledDim 𝕜) :=
  ⟨cor_b_covN_y_of_bounding_lt_cov 𝕜, cor_b_covN_y_of_cov_lt_bounding 𝕜⟩

/-! ### 5. Open ZFC question on `𝔶 = non(𝓜)` -/

/-- Open ZFC question (cf. Brian–Stuart): does the equality `NormedSpace.normBarrelledDim 𝕜 =
nonMeager` hold in ZFC? -/
def NormBarrelledDimEqNonMeagerQuestion (𝕜 : Type) [RCLike 𝕜] : Prop :=
  NormedSpace.normBarrelledDim 𝕜 = nonMeager

/-- Definitional unfolding lemma for `NormBarrelledDimEqNonMeagerQuestion`. -/
theorem normBarrelledDimEqNonMeagerQuestion_def (𝕜 : Type) [RCLike 𝕜] :
    NormBarrelledDimEqNonMeagerQuestion 𝕜 = (NormedSpace.normBarrelledDim 𝕜 = nonMeager) := by
  rfl

/-- Characterization of `NormBarrelledDimEqNonMeagerQuestion`. -/
@[simp]
theorem normBarrelledDimEqNonMeagerQuestion_iff (𝕜 : Type) [RCLike 𝕜] :
    NormBarrelledDimEqNonMeagerQuestion 𝕜 ↔ NormedSpace.normBarrelledDim 𝕜 = nonMeager := by
  rw [normBarrelledDimEqNonMeagerQuestion_def]

end

end Papers.arxiv_2511_13355
