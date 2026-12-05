module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.4 Infrastructure: General-Position Perturbation of Finite Halfspaces

This module perturbs any finite family of halfspaces relative to a finite point set `P` (together
with `2 D` enclosing bounding-box halfspaces) into strict linear general position while preserving
every incidence `P i ∈ S j` and keeping every point of `P` strictly off every bounding hyperplane.

## Main definitions

* `GeneralPositionHalfspaces`: strict linear general position of a finite family of halfspaces.

## Main results

* `exists_forall_linear_ne_zero`: algebraic avoidance of finitely many nonzero linear functionals.
* `exists_general_position_halfspaces`: perturbation into general position with bounding box.
-/

public section

namespace Papers.arxiv_2504_05861

/-! ### 1. General-Position Perturbation of Finite Halfspaces -/

/-- A finite family of halfspaces `H : Fin M → Halfspace D` is in **general position** if every
`k ≤ D` normals are linearly independent and every `k ≤ D + 1` augmented vectors
`(normal, -offset) ∈ ℝ^{D + 1}` are linearly independent. -/
@[expose] def GeneralPositionHalfspaces {D M : ℕ} (H : Fin M → Halfspace D) : Prop :=
  (∀ (k : ℕ), k ≤ D → ∀ (ι : Fin k ↪ Fin M),
    LinearIndependent ℝ (fun r : Fin k ↦ (H (ι r)).normal)) ∧
  (∀ (k : ℕ), k ≤ D + 1 → ∀ (ι : Fin k ↪ Fin M),
    LinearIndependent ℝ
      (fun r : Fin k ↦ (Fin.snoc (α := fun _ ↦ ℝ) (H (ι r)).normal (-(H (ι r)).offset))))

/-- Elementary algebraic avoidance: given finitely many nonzero linear functionals on `ℝ^k`,
there exists a vector on which all of them are nonzero. -/
lemma exists_forall_linear_ne_zero {ι : Type*} {k : ℕ}
    (s : Finset ι) (L : ι → ((Fin k → ℝ) →ₗ[ℝ] ℝ)) (hL : ∀ i ∈ s, L i ≠ 0) :
    ∃ w : Fin k → ℝ, ∀ i ∈ s, L i w ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a s ha ih =>
    obtain ⟨w₀, hw₀⟩ := ih (fun i hi ↦ hL i (Finset.mem_insert_of_mem hi))
    have ha_ne : L a ≠ 0 := hL a (Finset.mem_insert_self a s)
    obtain ⟨u, hu⟩ : ∃ u : Fin k → ℝ, L a u ≠ 0 := by
      by_contra hall; push Not at hall
      exact ha_ne (LinearMap.ext hall)
    let bad : Finset ℝ := (insert a s).image fun i ↦ -(L i w₀) / L i u
    let cand : Finset ℝ := (Finset.range (bad.card + 1)).image fun n : ℕ ↦ (n : ℝ) + 1
    have hcand_card : cand.card = bad.card + 1 := by
      rw [Finset.card_image_of_injective _ (fun n₁ n₂ h ↦ by
        have : (n₁ : ℝ) = (n₂ : ℝ) := by linarith
        exact Nat.cast_injective this), Finset.card_range]
    have hlt : bad.card < cand.card := by omega
    obtain ⟨t, ht_cand, ht_notbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨w₀ + t • u, fun i hi ↦ ?_⟩
    rw [map_add, map_smul, smul_eq_mul]
    intro hzero
    by_cases hiu : L i u = 0
    · rw [hiu, mul_zero, add_zero] at hzero
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hu hiu
      · exact hw₀ i his hzero
    · have ht_eq : t = -(L i w₀) / L i u := by
        rw [eq_div_iff hiu]; linarith
      exact ht_notbad (ht_eq ▸ Finset.mem_image_of_mem _ hi)

/-- Perturbation avoiding finitely many nonzero linear functionals inside any `L^∞`-ball
`∀ r, |v r - v₀ r| < ε`. -/
private lemma exists_perturb_avoid_linear {ι : Type*} {k : ℕ}
    (s : Finset ι) (L : ι → ((Fin k → ℝ) →ₗ[ℝ] ℝ)) (hL : ∀ i ∈ s, L i ≠ 0)
    (v₀ : Fin k → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Fin k → ℝ, (∀ r : Fin k, |v r - v₀ r| < ε) ∧ ∀ i ∈ s, L i v ≠ 0 := by
  classical
  obtain ⟨w, hw⟩ := exists_forall_linear_ne_zero s L hL
  let M : ℝ := (∑ r : Fin k, |w r|) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ r : Fin k, |w r| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let bad : Finset ℝ := s.image fun i ↦ -(L i v₀) / L i w
  let cand : Finset ℝ :=
    (Finset.range (bad.card + 1)).image fun n : ℕ ↦ ε / (M * ((n : ℝ) + 2))
  have hcand_inj : Function.Injective (fun n : ℕ ↦ ε / (M * ((n : ℝ) + 2))) := by
    intro n₁ n₂ h
    have h1 : M * ((n₁ : ℝ) + 2) ≠ 0 := by positivity
    have h2 : M * ((n₂ : ℝ) + 2) ≠ 0 := by positivity
    rw [div_eq_div_iff h1 h2] at h
    have hεM : ε * M ≠ 0 := mul_ne_zero hε.ne' hM_pos.ne'
    have heq2 : (n₁ : ℝ) + 2 = (n₂ : ℝ) + 2 := mul_left_cancel₀ hεM (by linarith)
    have : (n₁ : ℝ) = (n₂ : ℝ) := by linarith
    exact Nat.cast_injective this
  have hlt : bad.card < cand.card := by
    rw [Finset.card_image_of_injective _ hcand_inj, Finset.card_range]; omega
  obtain ⟨t, ht_cand, ht_notbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp ht_cand
  refine ⟨v₀ + (ε / (M * ((n : ℝ) + 2))) • w, fun r ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
      abs_of_pos (show 0 < ε / (M * ((n : ℝ) + 2)) by positivity)]
    have hwr : |w r| ≤ M := by
      have h1 : |w r| ≤ ∑ j : Fin k, |w j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (w j)) (Finset.mem_univ r)
      dsimp only [M]; linarith
    have hden : M < M * ((n : ℝ) + 2) := by
      have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    calc ε / (M * ((n : ℝ) + 2)) * |w r|
        ≤ ε / (M * ((n : ℝ) + 2)) * M :=
          mul_le_mul_of_nonneg_left hwr (by positivity)
      _ < ε / (M * ((n : ℝ) + 2)) * (M * ((n : ℝ) + 2)) :=
          mul_lt_mul_of_pos_left hden (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  · rw [map_add, map_smul, smul_eq_mul]
    intro hzero
    have ht_eq : ε / (M * ((n : ℝ) + 2)) = -(L i v₀) / L i w := by
      rw [eq_div_iff (hw i hi)]; linarith
    exact ht_notbad (ht_eq ▸ Finset.mem_image_of_mem _ hi)

/-- Any proper submodule of `Fin k → ℝ` is contained in the kernel of some nonzero linear
functional. -/
private lemma exists_nonzero_functional_vanishing_on {k : ℕ}
    (W : Submodule ℝ (Fin k → ℝ)) (hW : Module.finrank ℝ W < k) :
    ∃ L : (Fin k → ℝ) →ₗ[ℝ] ℝ, L ≠ 0 ∧ ∀ x ∈ W, L x = 0 := by
  have hne_top : W ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, Module.finrank_fin_fun] at hW
    omega
  obtain ⟨L, hLne, hLker⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.mpr hne_top)
  exact ⟨L, hLne, fun x hx ↦ hLker hx⟩

/-- Helper: adding one vector outside the span of a linearly independent family preserves linear
independence. -/
private lemma linearIndependent_snoc_of_notMem_span {k : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℝ V] {f : Fin k → V} {v : V}
    (hf : LinearIndependent ℝ f) (hv : v ∉ Submodule.span ℝ (Set.range f)) :
    LinearIndependent ℝ (Fin.snoc f v) := by
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro g hsum
  rw [Fin.sum_univ_castSucc] at hsum
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
  have hg_last : g (Fin.last k) = 0 := by
    by_contra hne
    have hv_mem : v ∈ Submodule.span ℝ (Set.range f) := by
      have heq : v = ∑ i : Fin k, (-(g (Fin.last k))⁻¹ * g i.castSucc) • f i := by
        have h1 : g (Fin.last k) • v = -(∑ i : Fin k, g i.castSucc • f i) :=
          eq_neg_of_add_eq_zero_right hsum
        calc v = (g (Fin.last k))⁻¹ • (g (Fin.last k) • v) := by
              rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = (g (Fin.last k))⁻¹ • -(∑ i : Fin k, g i.castSucc • f i) := by rw [h1]
          _ = -(g (Fin.last k))⁻¹ • (∑ i : Fin k, g i.castSucc • f i) := by rw [smul_neg, neg_smul]
          _ = ∑ i : Fin k, (-(g (Fin.last k))⁻¹ * g i.castSucc) • f i := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
      rw [heq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact hv hv_mem
  rw [hg_last, zero_smul, add_zero] at hsum
  have hcast := hf (fun i ↦ g i.castSucc) hsum
  intro i
  cases i using Fin.lastCases with
  | last => exact hg_last
  | cast r => exact hcast r

/-- Extending a family of `j` general-position halfspaces by one new halfspace near `(a₀, b₀)`
while preserving general position. -/
private lemma exists_extend_general_position {D j : ℕ} (hD : 1 ≤ D)
    (H : Fin j → Halfspace D) (hGP : GeneralPositionHalfspaces H)
    (a₀ : Fin D → ℝ) (b₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Halfspace D,
      (∀ r : Fin D, |h.normal r - a₀ r| < ε) ∧ |h.offset - b₀| < ε ∧
      GeneralPositionHalfspaces (Fin.snoc H h) := by
  classical
  let S₁ : Finset (Finset (Fin j)) := Finset.univ.filter fun I ↦ I.card < D
  let S₂ : Finset (Finset (Fin j)) := Finset.univ.filter fun I ↦ I.card ≤ D
  have hL₁ : ∀ I : Finset (Fin j), I ∈ S₁ →
      ∃ L : (Fin (D + 1) → ℝ) →ₗ[ℝ] ℝ, L ≠ 0 ∧
        (∀ v : Fin (D + 1) → ℝ, L v = L (Fin.snoc (α := fun _ ↦ ℝ) (Fin.init v) 0)) ∧
        ∀ i ∈ I, L (Fin.snoc (α := fun _ ↦ ℝ) (H i).normal 0) = 0 := by
    intro I hI
    have hcard : I.card < D := (Finset.mem_filter.mp hI).2
    let W : Submodule ℝ (Fin D → ℝ) :=
      Submodule.span ℝ ((fun i ↦ (H i).normal) '' (I : Set (Fin j)))
    have hWdim : Module.finrank ℝ W < D := by
      have hset : ((fun i ↦ (H i).normal) '' (I : Set (Fin j))) =
          ((I.image fun i ↦ (H i).normal) : Set (Fin D → ℝ)) := by simp
      have h1 : Module.finrank ℝ W ≤ (I.image fun i ↦ (H i).normal).card := by
        rw [show W = Submodule.span ℝ ((I.image fun i ↦ (H i).normal) : Set (Fin D → ℝ)) by
          rw [← hset]]
        exact finrank_span_finset_le_card _
      exact (h1.trans Finset.card_image_le).trans_lt hcard
    obtain ⟨L₀, hL₀ne, hL₀ker⟩ := exists_nonzero_functional_vanishing_on W hWdim
    let proj : (Fin (D + 1) → ℝ) →ₗ[ℝ] (Fin D → ℝ) :=
      { toFun := Fin.init, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine ⟨L₀.comp proj, ?_, fun v ↦ ?_, fun i hi ↦ ?_⟩
    · intro h0
      apply hL₀ne
      refine LinearMap.ext fun x ↦ ?_
      have h1 : (L₀.comp proj) (Fin.snoc (α := fun _ ↦ ℝ) x 0) = 0 := by rw [h0]; rfl
      have hinit : Fin.init (Fin.snoc (α := fun _ ↦ ℝ) x 0) = x :=
        Fin.init_snoc (α := fun _ ↦ ℝ) 0 x
      rw [LinearMap.comp_apply, show proj (Fin.snoc (α := fun _ ↦ ℝ) x 0) = x from hinit] at h1
      exact h1
    · change L₀ (Fin.init v) = L₀ (Fin.init (Fin.snoc (α := fun _ ↦ ℝ) (Fin.init v) 0))
      rw [Fin.init_snoc]
    · change L₀ (Fin.init (Fin.snoc (α := fun _ ↦ ℝ) (H i).normal 0)) = 0
      rw [Fin.init_snoc]
      exact hL₀ker _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  have hL₂ : ∀ I : Finset (Fin j), I ∈ S₂ →
      ∃ L : (Fin (D + 1) → ℝ) →ₗ[ℝ] ℝ, L ≠ 0 ∧
        ∀ i ∈ I, L (Fin.snoc (α := fun _ ↦ ℝ) (H i).normal (-(H i).offset)) = 0 := by
    intro I hI
    have hcard : I.card ≤ D := (Finset.mem_filter.mp hI).2
    let fAug : Fin j → (Fin (D + 1) → ℝ) := fun i ↦
      Fin.snoc (α := fun _ ↦ ℝ) (H i).normal (-(H i).offset)
    let W : Submodule ℝ (Fin (D + 1) → ℝ) :=
      Submodule.span ℝ (fAug '' (I : Set (Fin j)))
    have hWdim : Module.finrank ℝ W < D + 1 := by
      have hset : (fAug '' (I : Set (Fin j))) =
          ((I.image fAug) : Set (Fin (D + 1) → ℝ)) := by simp
      have h1 : Module.finrank ℝ W ≤ (I.image fAug).card := by
        rw [show W = Submodule.span ℝ ((I.image fAug) : Set (Fin (D + 1) → ℝ)) by
          rw [← hset]]
        exact finrank_span_finset_le_card _
      exact (h1.trans Finset.card_image_le).trans_lt (by omega)
    obtain ⟨L, hLne, hLker⟩ := exists_nonzero_functional_vanishing_on W hWdim
    exact ⟨L, hLne, fun i hi ↦ hLker _ (Submodule.subset_span ⟨i, hi, rfl⟩)⟩
  let Idx := {I // I ∈ S₁} ⊕ {I // I ∈ S₂}
  let Lall : Idx → ((Fin (D + 1) → ℝ) →ₗ[ℝ] ℝ) := fun x ↦
    match x with
    | Sum.inl ⟨I, hI⟩ => Classical.choose (hL₁ I hI)
    | Sum.inr ⟨I, hI⟩ => Classical.choose (hL₂ I hI)
  have hLall_ne : ∀ x ∈ (Finset.univ : Finset Idx), Lall x ≠ 0 := by
    rintro (⟨I, hI⟩ | ⟨I, hI⟩) _
    · exact (Classical.choose_spec (hL₁ I hI)).1
    · exact (Classical.choose_spec (hL₂ I hI)).1
  obtain ⟨v, hv_close, hv_avoid⟩ :=
    exists_perturb_avoid_linear (Finset.univ : Finset Idx) Lall hLall_ne
      (Fin.snoc (α := fun _ ↦ ℝ) a₀ (-b₀)) hε
  let a : Fin D → ℝ := Fin.init v
  let b : ℝ := -(v (Fin.last D))
  have hv_eq : v = Fin.snoc (α := fun _ ↦ ℝ) a (-b) := by
    ext r; cases r using Fin.lastCases <;> simp [a, b, Fin.init]
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hemp : (∅ : Finset (Fin j)) ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simp; omega⟩
    have hproj := (Classical.choose_spec (hL₁ ∅ hemp)).2.1 v
    have h0 : Classical.choose (hL₁ ∅ hemp) v = 0 := by
      have hsnoc0 : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin D → ℝ) (0 : ℝ) = 0 := by
        ext r; cases r using Fin.lastCases <;> simp
      rw [hproj, show Fin.init v = 0 from ha0, hsnoc0, map_zero]
    exact hv_avoid (Sum.inl ⟨∅, hemp⟩) (Finset.mem_univ _) h0
  let h : Halfspace D := { normal := a, offset := b, normal_ne_zero := ha_ne }
  refine ⟨h, fun r ↦ ?_, ?_, ?_, ?_⟩
  · simpa [h, a, Fin.init] using hv_close r.castSucc
  · have hlast := hv_close (Fin.last D)
    simp only [Fin.snoc_last] at hlast
    have : |b - b₀| = |v (Fin.last D) - -b₀| := by
      dsimp only [b]; rw [show -v (Fin.last D) - b₀ = -(v (Fin.last D) - -b₀) by ring, abs_neg]
    rwa [this]
  · -- Linear independence of every `k ≤ D` normals of `Fin.snoc H h`
    intro k hk ι
    by_cases hlast : ∃ r₀ : Fin k, ι r₀ = Fin.last j
    · obtain ⟨r₀, hr₀⟩ := hlast
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ (hk0 ▸ r₀).elim0
      let e0 : Fin (k - 1 + 1) ≃ Fin k :=
        (finCongr (by omega : k - 1 + 1 = k)).trans
          (Equiv.swap ((finCongr (by omega : k - 1 + 1 = k)) (Fin.last (k - 1))) r₀)
      have he0_last : e0 (Fin.last (k - 1)) = r₀ := by simp [e0]
      suffices hlin : LinearIndependent ℝ (fun r : Fin (k - 1 + 1) ↦
          (Fin.snoc (α := fun _ ↦ Halfspace D) H h (ι (e0 r))).normal) by
        have hcomp : ((fun r : Fin (k - 1 + 1) ↦
            (Fin.snoc (α := fun _ ↦ Halfspace D) H h (ι (e0 r))).normal) ∘ e0.symm) =
            (fun r : Fin k ↦ (Fin.snoc (α := fun _ ↦ Halfspace D) H h (ι r)).normal) := by
          ext r s; simp
        rw [← hcomp]
        exact hlin.comp e0.symm e0.symm.injective
      let ι' : Fin (k - 1) ↪ Fin j :=
        ⟨fun r ↦ ⟨(ι (e0 r.castSucc)).1, by
            have hne : ι (e0 r.castSucc) ≠ Fin.last j := by
              rw [← hr₀, ← he0_last]
              exact fun heq ↦ Fin.castSucc_ne_last r (e0.injective (ι.injective heq))
            have hlt := (ι (e0 r.castSucc)).2
            have : (ι (e0 r.castSucc)).1 ≠ j := fun eq ↦ hne (Fin.ext eq)
            omega⟩,
         fun r₁ r₂ heq ↦ by
            dsimp only at heq
            have hval : (ι (e0 r₁.castSucc)).1 = (ι (e0 r₂.castSucc)).1 :=
              congrArg (Fin.val : Fin j → ℕ) heq
            exact Fin.castSucc_injective _ (e0.injective (ι.injective (Fin.ext hval)))⟩
      have hsnoc_eq : (fun r : Fin (k - 1 + 1) ↦
            (Fin.snoc (α := fun _ ↦ Halfspace D) H h (ι (e0 r))).normal) =
          Fin.snoc (α := fun _ ↦ Fin D → ℝ) (fun r : Fin (k - 1) ↦ (H (ι' r)).normal) a := by
        ext r s
        cases r using Fin.lastCases with
        | last => rw [Fin.snoc_last, he0_last, hr₀, Fin.snoc_last]
        | cast r =>
          rw [Fin.snoc_castSucc]
          have hιeq : ι (e0 r.castSucc) = (ι' r).castSucc := Fin.ext rfl
          rw [hιeq, Fin.snoc_castSucc]
      rw [hsnoc_eq]
      refine linearIndependent_snoc_of_notMem_span (hGP.1 (k - 1) (by omega) ι') ?_
      intro ha_mem
      let I : Finset (Fin j) := Finset.univ.image ι'
      have hI_S₁ : I ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])).trans_lt
          (by omega)⟩
      let L := Classical.choose (hL₁ I hI_S₁)
      have hL_proj := (Classical.choose_spec (hL₁ I hI_S₁)).2.1
      have hL_ker := (Classical.choose_spec (hL₁ I hI_S₁)).2.2
      let emb : (Fin D → ℝ) →ₗ[ℝ] (Fin (D + 1) → ℝ) :=
        { toFun := fun x ↦ Fin.snoc (α := fun _ ↦ ℝ) x 0
          map_add' := fun x y ↦ by
            ext i; cases i using Fin.lastCases <;> simp
          map_smul' := fun c x ↦ by
            ext i; cases i using Fin.lastCases <;> simp [Pi.smul_apply] }
      have hsub : Submodule.span ℝ (Set.range fun r : Fin (k - 1) ↦ (H (ι' r)).normal) ≤
          LinearMap.ker (L.comp emb) := by
        rw [Submodule.span_le]
        rintro _ ⟨r, rfl⟩
        exact hL_ker (ι' r) (Finset.mem_image_of_mem _ (Finset.mem_univ r))
      have hLa0 : L (Fin.snoc (α := fun _ ↦ ℝ) a 0) = 0 := hsub ha_mem
      have hLv0 : L v = 0 := by rw [hL_proj v]; exact hLa0
      exact hv_avoid (Sum.inl ⟨I, hI_S₁⟩) (Finset.mem_univ _) hLv0
    · push Not at hlast
      let ι' : Fin k ↪ Fin j :=
        ⟨fun r ↦ ⟨(ι r).1, by
            have hne : (ι r).1 ≠ j := fun eq ↦ hlast r (Fin.ext eq)
            have := (ι r).2; omega⟩,
         fun r₁ r₂ heq ↦ by
            dsimp only at heq
            exact ι.injective (Fin.ext (congrArg (Fin.val : Fin j → ℕ) heq))⟩
      have heq : (fun r : Fin k ↦ (Fin.snoc (α := fun _ ↦ Halfspace D) H h (ι r)).normal) =
          (fun r : Fin k ↦ (H (ι' r)).normal) := by
        ext r s
        have : ι r = (ι' r).castSucc := Fin.ext rfl
        rw [this, Fin.snoc_castSucc]
      rw [heq]; exact hGP.1 k hk ι'
  · -- Linear independence of every `k ≤ D + 1` augmented vectors of `Fin.snoc H h`
    intro k hk ι
    by_cases hlast : ∃ r₀ : Fin k, ι r₀ = Fin.last j
    · obtain ⟨r₀, hr₀⟩ := hlast
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ (hk0 ▸ r₀).elim0
      let e0 : Fin (k - 1 + 1) ≃ Fin k :=
        (finCongr (by omega : k - 1 + 1 = k)).trans
          (Equiv.swap ((finCongr (by omega : k - 1 + 1 = k)) (Fin.last (k - 1))) r₀)
      have he0_last : e0 (Fin.last (k - 1)) = r₀ := by simp [e0]
      suffices hlin : LinearIndependent ℝ
          (fun r : Fin (k - 1 + 1) ↦
            Fin.snoc (α := fun _ ↦ ℝ)
              (Fin.snoc (α := fun _ ↦ Halfspace D) H h (ι (e0 r))).normal
              (-(Fin.snoc (α := fun _ ↦ Halfspace D) H h (ι (e0 r))).offset)) by
        have hcomp : ((fun r : Fin (k - 1 + 1) ↦
            Fin.snoc (α := fun _ ↦ ℝ)
              (Fin.snoc (α := fun _ ↦ Halfspace D) H h (ι (e0 r))).normal
              (-(Fin.snoc (α := fun _ ↦ Halfspace D) H h (ι (e0 r))).offset)) ∘ e0.symm) =
            (fun r : Fin k ↦
              Fin.snoc (α := fun _ ↦ ℝ)
                (Fin.snoc (α := fun _ ↦ Halfspace D) H h (ι r)).normal
                (-(Fin.snoc (α := fun _ ↦ Halfspace D) H h (ι r)).offset)) := by
          ext r s; simp
        rw [← hcomp]
        exact hlin.comp e0.symm e0.symm.injective
      let ι' : Fin (k - 1) ↪ Fin j :=
        ⟨fun r ↦ ⟨(ι (e0 r.castSucc)).1, by
            have hne : ι (e0 r.castSucc) ≠ Fin.last j := by
              rw [← hr₀, ← he0_last]
              exact fun heq ↦ Fin.castSucc_ne_last r (e0.injective (ι.injective heq))
            have hlt := (ι (e0 r.castSucc)).2
            have : (ι (e0 r.castSucc)).1 ≠ j := fun eq ↦ hne (Fin.ext eq)
            omega⟩,
         fun r₁ r₂ heq ↦ by
            dsimp only at heq
            have hval : (ι (e0 r₁.castSucc)).1 = (ι (e0 r₂.castSucc)).1 :=
              congrArg (Fin.val : Fin j → ℕ) heq
            exact Fin.castSucc_injective _ (e0.injective (ι.injective (Fin.ext hval)))⟩
      have hsnoc_eq : (fun r : Fin (k - 1 + 1) ↦
            Fin.snoc (α := fun _ ↦ ℝ)
              (Fin.snoc (α := fun _ ↦ Halfspace D) H h (ι (e0 r))).normal
              (-(Fin.snoc (α := fun _ ↦ Halfspace D) H h (ι (e0 r))).offset)) =
          Fin.snoc (α := fun _ ↦ (Fin (D + 1) → ℝ))
            (fun r : Fin (k - 1) ↦
              Fin.snoc (α := fun _ ↦ ℝ) (H (ι' r)).normal (-(H (ι' r)).offset)) v := by
        ext r s
        cases r using Fin.lastCases with
        | last => rw [Fin.snoc_last, he0_last, hr₀, Fin.snoc_last, hv_eq]
        | cast r =>
          rw [Fin.snoc_castSucc]
          have hιeq : ι (e0 r.castSucc) = (ι' r).castSucc := Fin.ext rfl
          rw [hιeq, Fin.snoc_castSucc]
      rw [hsnoc_eq]
      refine linearIndependent_snoc_of_notMem_span (hGP.2 (k - 1) (by omega) ι') ?_
      intro hv_mem
      let I : Finset (Fin j) := Finset.univ.image ι'
      have hI_S₂ : I ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])).trans
          (by omega)⟩
      let L := Classical.choose (hL₂ I hI_S₂)
      have hL_ker := (Classical.choose_spec (hL₂ I hI_S₂)).2
      have hsub : Submodule.span ℝ
          (Set.range fun r : Fin (k - 1) ↦
            Fin.snoc (α := fun _ ↦ ℝ) (H (ι' r)).normal (-(H (ι' r)).offset)) ≤
          LinearMap.ker L := by
        rw [Submodule.span_le]
        rintro _ ⟨r, rfl⟩
        exact hL_ker (ι' r) (Finset.mem_image_of_mem _ (Finset.mem_univ r))
      exact hv_avoid (Sum.inr ⟨I, hI_S₂⟩) (Finset.mem_univ _) (hsub hv_mem)
    · push Not at hlast
      let ι' : Fin k ↪ Fin j :=
        ⟨fun r ↦ ⟨(ι r).1, by
            have hne : (ι r).1 ≠ j := fun eq ↦ hlast r (Fin.ext eq)
            have := (ι r).2; omega⟩,
         fun r₁ r₂ heq ↦ by
            dsimp only at heq
            exact ι.injective (Fin.ext (congrArg (Fin.val : Fin j → ℕ) heq))⟩
      have heq : (fun r : Fin k ↦
            Fin.snoc (α := fun _ ↦ ℝ)
              (Fin.snoc (α := fun _ ↦ Halfspace D) H h (ι r)).normal
              (-(Fin.snoc (α := fun _ ↦ Halfspace D) H h (ι r)).offset)) =
          (fun r : Fin k ↦ Fin.snoc (α := fun _ ↦ ℝ) (H (ι' r)).normal (-(H (ι' r)).offset)) := by
        ext r s
        have : ι r = (ι' r).castSucc := Fin.ext rfl
        rw [this, Fin.snoc_castSucc]
      rw [heq]; exact hGP.2 k hk ι'

/-- **General-Position Perturbation Theorem**: given `m` points `P` and `n` halfspaces `S` in
`ℝ^D` (`D ≥ 1`), there exist `n + 2 * D` halfspaces `H` in strict general position (first `n`
perturbing `S`, last `2 * D` forming a bounded enclosing box) and `R_box > 0` such that:
- `P i ∈ (H j).toSet ↔ P i ∈ (S j).toSet` for all `i < m, j < n`,
- `∑ r, (H j).normal r * P i r ≠ (H j).offset` for all `i < m, j < n`,
- `∑ r, (H (n + k)).normal r * P i r < (H (n + k)).offset` for all `i < m, k < 2 * D`,
- every `x` inside all `2 * D` box halfspaces satisfies `∀ r, |x r| ≤ R_box`. -/
theorem exists_general_position_halfspaces {D m n : ℕ} (hD : 1 ≤ D)
    (P : Fin m → (Fin D → ℝ)) (S : Fin n → Halfspace D) :
    ∃ (H : Fin (n + 2 * D) → Halfspace D) (Rbox : ℝ),
      0 < Rbox ∧
      GeneralPositionHalfspaces H ∧
      (∀ (i : Fin m) (j : Fin n),
        P i ∈ (H ⟨j.1, by omega⟩).toSet ↔ P i ∈ (S j).toSet) ∧
      (∀ (i : Fin m) (j : Fin n),
        ∑ r : Fin D, (H ⟨j.1, by omega⟩).normal r * P i r ≠ (H ⟨j.1, by omega⟩).offset) ∧
      (∀ (i : Fin m) (k : Fin (2 * D)),
        ∑ r : Fin D, (H ⟨n + k.1, by omega⟩).normal r * P i r < (H ⟨n + k.1, by omega⟩).offset) ∧
      (∀ x : Fin D → ℝ,
        (∀ k : Fin (2 * D), x ∈ (H ⟨n + k.1, by omega⟩).toSet) →
        ∀ r : Fin D, |x r| ≤ Rbox) := by
  classical
  -- Step 1: bound coordinates of `P` by `M_P ≥ 1`.
  let MP : ℝ := (∑ i : Fin m, ∑ r : Fin D, |P i r|) + 1
  have hMP_pos : 0 < MP := by
    have : 0 ≤ ∑ i : Fin m, ∑ r : Fin D, |P i r| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hP_le : ∀ (i : Fin m) (r : Fin D), |P i r| ≤ MP := fun i r ↦ by
    have h1 : |P i r| ≤ ∑ r' : Fin D, |P i r'| :=
      Finset.single_le_sum (f := fun r' ↦ |P i r'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
    have h2 : ∑ r' : Fin D, |P i r'| ≤ ∑ i' : Fin m, ∑ r' : Fin D, |P i' r'| :=
      Finset.single_le_sum (f := fun i' ↦ ∑ r' : Fin D, |P i' r'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    dsimp only [MP]; linarith
  -- Step 2: compute strict margin `δ > 0` for all non-incidences `a_j · P i > b_j`.
  let gaps : Finset ℝ :=
    ((Finset.univ : Finset (Fin m × Fin n)).image fun q ↦
      (∑ r : Fin D, (S q.2).normal r * P q.1 r) - (S q.2).offset).filter fun x ↦ 0 < x
  let δset : Finset ℝ := insert 1 gaps
  have hδne : δset.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let δ : ℝ := δset.min' hδne
  have hδ_pos : 0 < δ := by
    have hm := Finset.min'_mem δset hδne
    simp only [δset, Finset.mem_insert, gaps, Finset.mem_filter] at hm
    rcases hm with h1 | ⟨_, h⟩
    · dsimp only [δ]; rw [h1]; exact zero_lt_one
    · exact h
  have hgap_ge : ∀ (i : Fin m) (j : Fin n),
      P i ∉ (S j).toSet → δ ≤ (∑ r : Fin D, (S j).normal r * P i r) - (S j).offset := by
    intro i j hnot
    have hgt : (S j).offset < ∑ r : Fin D, (S j).normal r * P i r := not_le.mp hnot
    exact Finset.min'_le δset _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩, sub_pos.mpr hgt⟩))
  -- Target vectors `(aTarget t, bTarget t)` and tolerances `εTarget t > 0` for `t : Fin (n + 2 *
  -- D)`.
  let Mbox : ℝ := 2 * (D : ℝ) * MP + 4
  have hMbox_pos : 0 < Mbox := by positivity
  let aTarget : Fin (n + 2 * D) → (Fin D → ℝ) := fun t ↦
    if ht : t.1 < n then (S ⟨t.1, ht⟩).normal
    else
      let k := t.1 - n
      fun r ↦ if r.1 = k / 2 then (if k % 2 = 0 then 1 else -1) else 0
  let bTarget : Fin (n + 2 * D) → ℝ := fun t ↦
    if ht : t.1 < n then (S ⟨t.1, ht⟩).offset + δ / 2
    else Mbox
  let ε : ℝ := min (δ / (4 * ((D : ℝ) * MP + 1))) (1 / (4 * ((D : ℝ) + 1)))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  -- Inductively build `H_k : Fin k → Halfspace D` for `k ≤ n + 2 * D`.
  have hbuild : ∀ (k : ℕ) (hk : k ≤ n + 2 * D),
      ∃ Hk : Fin k → Halfspace D,
        GeneralPositionHalfspaces Hk ∧
        ∀ t : Fin k,
          (∀ r : Fin D, |(Hk t).normal r - aTarget ⟨t.1, by omega⟩ r| < ε) ∧
          |(Hk t).offset - bTarget ⟨t.1, by omega⟩| < ε := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, ⟨?_, ?_⟩, fun t ↦ Fin.elim0 t⟩
      · intro r _ ι
        let _ : IsEmpty (Fin r) := ⟨fun x ↦ Fin.elim0 (ι x)⟩
        exact linearIndependent_empty_type
      · intro r _ ι
        let _ : IsEmpty (Fin r) := ⟨fun x ↦ Fin.elim0 (ι x)⟩
        exact linearIndependent_empty_type
    | succ k ih =>
      intro hk
      obtain ⟨Hk, hGPk, hclosek⟩ := ih (by omega)
      obtain ⟨hnew, ha_close, hb_close, hGP_succ⟩ :=
        exists_extend_general_position hD Hk hGPk (aTarget ⟨k, by omega⟩) (bTarget ⟨k, by omega⟩)
          hε_pos
      refine ⟨Fin.snoc Hk hnew, hGP_succ, fun t ↦ ?_⟩
      cases t using Fin.lastCases with
      | last => simpa [Fin.snoc_last] using ⟨ha_close, hb_close⟩
      | cast r => simpa [Fin.snoc_castSucc] using hclosek r
  obtain ⟨H, hGP, hclose⟩ := hbuild (n + 2 * D) le_rfl
  refine ⟨H, 2 * (Mbox + 1), by positivity, hGP, ?_, ?_, ?_, ?_⟩
  · -- Incidence preservation for `j < n`
    intro i j
    have hcj := hclose ⟨j.1, by omega⟩
    have ha : ∀ r, |(H ⟨j.1, by omega⟩).normal r - (S j).normal r| < ε := by
      intro r; simpa [aTarget, j.2] using hcj.1 r
    have hb : |(H ⟨j.1, by omega⟩).offset - ((S j).offset + δ / 2)| < ε := by
      simpa [bTarget, j.2] using hcj.2
    have hdiff : |(∑ r : Fin D, (H ⟨j.1, by omega⟩).normal r * P i r) -
        (∑ r : Fin D, (S j).normal r * P i r)| ≤ (D : ℝ) * MP * ε := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ r : Fin D, ((H ⟨j.1, by omega⟩).normal r * P i r - (S j).normal r * P i r)|
          ≤ ∑ r : Fin D, |((H ⟨j.1, by omega⟩).normal r - (S j).normal r) * P i r| := by
            simpa [sub_mul] using Finset.abs_sum_le_sum_abs
              (fun r : Fin D ↦ (H ⟨j.1, by omega⟩).normal r * P i r - (S j).normal r * P i r)
              Finset.univ
        _ ≤ ∑ _r : Fin D, ε * MP := Finset.sum_le_sum fun r _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (ha r).le (hP_le i r) (abs_nonneg _) hε_pos.le
        _ = (D : ℝ) * MP * ε := by simp; ring
    have hε_small : ((D : ℝ) * MP + 1) * ε ≤ δ / 4 := by
      have h1 : ε ≤ δ / (4 * ((D : ℝ) * MP + 1)) := min_le_left _ _
      have hpos : 0 < (D : ℝ) * MP + 1 := by positivity
      have := mul_le_mul_of_nonneg_left h1 hpos.le
      calc ((D : ℝ) * MP + 1) * ε
          ≤ ((D : ℝ) * MP + 1) * (δ / (4 * ((D : ℝ) * MP + 1))) := this
        _ = δ / 4 := by field_simp [hpos.ne']
    have hsum_err : (D : ℝ) * MP * ε + ε ≤ δ / 4 := by linarith
    constructor
    · intro hmem
      by_contra hnot
      have hgap := hgap_ge i j hnot
      have hmem' : ∑ r : Fin D, (H ⟨j.1, by omega⟩).normal r * P i r ≤
          (H ⟨j.1, by omega⟩).offset := hmem
      have h1 := (abs_le.mp hdiff).1
      have h2 := (abs_lt.mp hb).2
      linarith
    · intro hmem
      have hmem' : ∑ r : Fin D, (S j).normal r * P i r ≤ (S j).offset := hmem
      change ∑ r : Fin D, (H ⟨j.1, by omega⟩).normal r * P i r ≤ (H ⟨j.1, by omega⟩).offset
      have h1 := (abs_le.mp hdiff).2
      have h2 := (abs_lt.mp hb).1
      linarith
  · -- Strict avoidance of `P i` for all `j < n`
    intro i j
    have hcj := hclose ⟨j.1, by omega⟩
    have ha : ∀ r, |(H ⟨j.1, by omega⟩).normal r - (S j).normal r| < ε := by
      intro r; simpa [aTarget, j.2] using hcj.1 r
    have hb : |(H ⟨j.1, by omega⟩).offset - ((S j).offset + δ / 2)| < ε := by
      simpa [bTarget, j.2] using hcj.2
    have hdiff : |(∑ r : Fin D, (H ⟨j.1, by omega⟩).normal r * P i r) -
        (∑ r : Fin D, (S j).normal r * P i r)| ≤ (D : ℝ) * MP * ε := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ r : Fin D, ((H ⟨j.1, by omega⟩).normal r * P i r - (S j).normal r * P i r)|
          ≤ ∑ r : Fin D, |((H ⟨j.1, by omega⟩).normal r - (S j).normal r) * P i r| := by
            simpa [sub_mul] using Finset.abs_sum_le_sum_abs
              (fun r : Fin D ↦ (H ⟨j.1, by omega⟩).normal r * P i r - (S j).normal r * P i r)
              Finset.univ
        _ ≤ ∑ _r : Fin D, ε * MP := Finset.sum_le_sum fun r _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (ha r).le (hP_le i r) (abs_nonneg _) hε_pos.le
        _ = (D : ℝ) * MP * ε := by simp; ring
    have hε_small : ((D : ℝ) * MP + 1) * ε ≤ δ / 4 := by
      have h1 : ε ≤ δ / (4 * ((D : ℝ) * MP + 1)) := min_le_left _ _
      have hpos : 0 < (D : ℝ) * MP + 1 := by positivity
      calc ((D : ℝ) * MP + 1) * ε
          ≤ ((D : ℝ) * MP + 1) * (δ / (4 * ((D : ℝ) * MP + 1))) :=
            mul_le_mul_of_nonneg_left h1 hpos.le
        _ = δ / 4 := by field_simp [hpos.ne']
    by_cases hmem : P i ∈ (S j).toSet
    · have hmem' : ∑ r : Fin D, (S j).normal r * P i r ≤ (S j).offset := hmem
      have h1 := (abs_le.mp hdiff).2
      have h2 := (abs_lt.mp hb).1
      linarith
    · have hgap := hgap_ge i j hmem
      have h1 := (abs_le.mp hdiff).1
      have h2 := (abs_lt.mp hb).2
      linarith
  · -- Box strictly contains `P`
    intro i k
    have hck := hclose ⟨n + k.1, by omega⟩
    have hnotlt : ¬ (n + k.1 < n) := by omega
    have ha : ∀ r, |(H ⟨n + k.1, by omega⟩).normal r| ≤ 2 := by
      intro r
      have h1 := hck.1 r
      have htar : |aTarget ⟨n + k.1, by omega⟩ r| ≤ 1 := by
        dsimp only [aTarget]; rw [dite_eq_right_iff.mpr fun h ↦ (hnotlt h).elim]; split_ifs <;>
          norm_num
      have hε1 : ε ≤ 1 := (min_le_right _ _).trans (by
        rw [div_le_one (by positivity)]; linarith)
      linarith [abs_sub_abs_le_abs_sub ((H ⟨n + k.1, by omega⟩).normal r)
        (aTarget ⟨n + k.1, by omega⟩ r)]
    have hb : Mbox - 1 < (H ⟨n + k.1, by omega⟩).offset := by
      have h1 : |(H ⟨n + k.1, by omega⟩).offset - Mbox| < ε := by
        simpa [bTarget, hnotlt] using hck.2
      have hε1 : ε ≤ 1 := (min_le_right _ _).trans (by
        rw [div_le_one (by positivity)]; linarith)
      linarith [(abs_lt.mp h1).1]
    have hsum : ∑ r : Fin D, (H ⟨n + k.1, by omega⟩).normal r * P i r ≤ 2 * (D : ℝ) * MP := by
      calc ∑ r : Fin D, (H ⟨n + k.1, by omega⟩).normal r * P i r
          ≤ ∑ r : Fin D, |(H ⟨n + k.1, by omega⟩).normal r * P i r| :=
            Finset.sum_le_sum fun r _ ↦ le_abs_self _
        _ ≤ ∑ _r : Fin D, 2 * MP := Finset.sum_le_sum fun r _ ↦ by
            rw [abs_mul]; exact mul_le_mul (ha r) (hP_le i r) (abs_nonneg _) (by norm_num)
        _ = 2 * (D : ℝ) * MP := by simp; ring
    dsimp only [Mbox] at hb
    linarith
  · -- Box is bounded by `2 * (Mbox + 1)`
    intro x hbox r
    have hDne : (Finset.univ : Finset (Fin D)).Nonempty := ⟨r, Finset.mem_univ r⟩
    obtain ⟨r₀, _, hr₀_max⟩ := Finset.exists_max_image Finset.univ (fun s : Fin D ↦ |x s|) hDne
    suffices hmax : |x r₀| ≤ 2 * (Mbox + 1) from (hr₀_max r (Finset.mem_univ r)).trans hmax
    have hεD : (D : ℝ) * ε ≤ 1 / 4 := by
      have h1 : ε ≤ 1 / (4 * ((D : ℝ) + 1)) := min_le_right _ _
      calc (D : ℝ) * ε ≤ (D : ℝ) * (1 / (4 * ((D : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg D)
        _ ≤ ((D : ℝ) + 1) * (1 / (4 * ((D : ℝ) + 1))) := by
            have : 0 ≤ 1 / (4 * ((D : ℝ) + 1)) := by positivity
            nlinarith
        _ = 1 / 4 := by field_simp [(show (D : ℝ) + 1 ≠ 0 by positivity)]
    have hε1 : ε ≤ 1 := (min_le_right _ _).trans (by
      rw [div_le_one (by positivity)]; linarith)
    -- Pick the box halfspace with normal near `+e_{r₀}` if `x r₀ ≥ 0`, else near `-e_{r₀}`!
    let k : Fin (2 * D) := if 0 ≤ x r₀ then ⟨2 * r₀.1, by omega⟩ else ⟨2 * r₀.1 + 1, by omega⟩
    have hmem : ∑ s : Fin D, (H ⟨n + k.1, by omega⟩).normal s * x s ≤
        (H ⟨n + k.1, by omega⟩).offset := hbox k
    have hck := hclose ⟨n + k.1, by omega⟩
    have hnotlt : ¬ (n + k.1 < n) := by omega
    have hboff : (H ⟨n + k.1, by omega⟩).offset ≤ Mbox + 1 := by
      have h1 : |(H ⟨n + k.1, by omega⟩).offset - Mbox| < ε := by
        simpa [bTarget, hnotlt] using hck.2
      linarith [(abs_lt.mp h1).2]
    have htar_dot : ∑ s : Fin D, aTarget ⟨n + k.1, by omega⟩ s * x s = |x r₀| := by
      have hkdiv : (n + k.1 - n) / 2 = r₀.1 := by dsimp only [k]; split_ifs <;> dsimp <;> omega
      have hsum_single : ∑ s : Fin D, aTarget ⟨n + k.1, by omega⟩ s * x s =
          aTarget ⟨n + k.1, by omega⟩ r₀ * x r₀ := by
        refine Finset.sum_eq_single r₀ (fun s _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ r₀) h)
        dsimp only [aTarget]; rw [dite_eq_right_iff.mpr fun h ↦ (hnotlt h).elim, hkdiv]
        have : s.1 ≠ r₀.1 := fun eq ↦ hne (Fin.ext eq)
        simp [this]
      rw [hsum_single]
      dsimp only [aTarget]
      rw [dite_eq_right_iff.mpr fun h ↦ (hnotlt h).elim, hkdiv]
      simp only [↓reduceIte]
      by_cases hx0 : 0 ≤ x r₀
      · have hmod : (n + k.1 - n) % 2 = 0 := by
          dsimp only [k]; rw [ite_eq_left_iff.mpr fun h ↦ (h hx0).elim]; dsimp; omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h hmod).elim, one_mul, abs_of_nonneg hx0]
      · have hmod : ¬ (n + k.1 - n) % 2 = 0 := by
          dsimp only [k]; rw [ite_eq_right_iff.mpr fun h ↦ (hx0 h).elim]; dsimp; omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hmod h).elim, neg_one_mul, abs_of_neg (lt_of_not_ge hx0)]
    have hpert_diff : abs ((∑ s : Fin D, (H ⟨n + k.1, by omega⟩).normal s * x s) - |x r₀|) ≤
        (1 / 4 : ℝ) * |x r₀| := by
      have h1 : abs ((∑ s : Fin D, (H ⟨n + k.1, by omega⟩).normal s * x s) -
          (∑ s : Fin D, aTarget ⟨n + k.1, by omega⟩ s * x s)) ≤ (1 / 4 : ℝ) * |x r₀| := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ s : Fin D, ((H ⟨n + k.1, by omega⟩).normal s * x s -
                aTarget ⟨n + k.1, by omega⟩ s * x s)|
            ≤ ∑ s : Fin D, |((H ⟨n + k.1, by omega⟩).normal s -
                aTarget ⟨n + k.1, by omega⟩ s) * x s| := by
              simpa [sub_mul] using Finset.abs_sum_le_sum_abs
                (fun s : Fin D ↦ (H ⟨n + k.1, by omega⟩).normal s * x s -
                  aTarget ⟨n + k.1, by omega⟩ s * x s) Finset.univ
          _ ≤ ∑ _s : Fin D, ε * |x r₀| := Finset.sum_le_sum fun s _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (hck.1 s).le (hr₀_max s (Finset.mem_univ s))
                (abs_nonneg _) hε_pos.le
          _ = ((D : ℝ) * ε) * |x r₀| := by simp; ring
          _ ≤ (1 / 4 : ℝ) * |x r₀| := mul_le_mul_of_nonneg_right hεD (abs_nonneg _)
      rwa [htar_dot] at h1
    linarith [(abs_le.mp hpert_diff).1]


end Papers.arxiv_2504_05861
