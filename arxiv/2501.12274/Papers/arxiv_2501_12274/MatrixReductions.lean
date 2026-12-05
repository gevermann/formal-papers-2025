module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Ohad Elishco, Ryan
   Gabrys, Anina Gruica, Itzhak Tamo, Eitan Yaakobi, "Making It to First: The Random Access
   Problem in DNA Storage", arXiv:2501.12274, https://arxiv.org/abs/2501.12274, DOI:
   https://doi.org/10.1109/tit.2026.3699871. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12274.Defs

import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2501_12274.HittingFormula
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Matrix Invariances and Structural Reductions for Random Access Expectations

Establishes prime-power filter non-emptiness, finite-field isomorphism invariance for both matrix
(`Tqn`, `TqnField`) and projective-distribution (`Tbar`, `TbarField`) formulations, zero-column
elimination (`nonzeroSubmatrix`), and column replication (`replicateCols`) from Section 2
(`Preliminaries`) of Boruchovsky et al., "Making It to First: The Random Access Problem in DNA
Storage" (`arXiv:2501.12274v2`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2501_12274

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-! ### 1. Prime-power `atTop` filter non-emptiness -/

/-- The filter of prime powers tending to infinity is non-trivial. -/
theorem isPrimePow_atTop_neBot :
    (Filter.atTop ⊓ Filter.principal {q : ℕ | IsPrimePow q}).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro U hU
  rw [Filter.mem_atTop_sets] at hU
  obtain ⟨N, hN⟩ := hU
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  exact ⟨p, hN p hpN, hp.isPrimePow⟩

/-! ### 2. Field-isomorphism invariance -/

private def ringEquivLinearMap {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (k : ℕ) : (Fin k → F₁) →ₛₗ[e.toRingHom] (Fin k → F₂) where
  toFun v r := e (v r)
  map_add' u v := by ext r; exact map_add e (u r) (v r)
  map_smul' c v := by ext r; exact map_mul e c (v r)

private lemma ringEquivLinearMap_injective {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (k : ℕ) : Function.Injective (ringEquivLinearMap e k) := by
  intro u v huv
  ext r
  exact e.injective (congrFun huv r)

private lemma ringEquivLinearMap_single {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) {k : ℕ} (i : Fin k) :
    ringEquivLinearMap e k (Pi.single i (1 : F₁)) = Pi.single i (1 : F₂) := by
  ext r
  change e ((Pi.single i (1 : F₁) : Fin k → F₁) r) = (Pi.single i (1 : F₂) : Fin k → F₂) r
  by_cases hr : r = i
  · subst hr; simp
  · simp [Pi.single_eq_of_ne hr]

private lemma recoveryFamilyMatrix_map_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) {k n : ℕ} (G : Matrix (Fin k) (Fin n) F₁) (i : Fin k) :
    recoveryFamilyMatrix (G.map e) i = recoveryFamilyMatrix G i := by
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  ext S
  simp only [mem_recoveryFamilyMatrix]
  let f := ringEquivLinearMap e k
  have hf_inj : Function.Injective f := ringEquivLinearMap_injective e k
  have himg : (G.map e).col '' (S : Set (Fin n)) = f '' (G.col '' (S : Set (Fin n))) := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨G.col j, ⟨j, hj, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, hj, rfl⟩
  rw [himg, ← Submodule.map_span, ← ringEquivLinearMap_single e i, Submodule.mem_map]
  exact ⟨fun ⟨v, hv, hfv⟩ ↦ hf_inj hfv ▸ hv, fun hv ↦ ⟨_, hv, rfl⟩⟩

private lemma TmaxMatrix_map_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) {k n : ℕ} (G : Matrix (Fin k) (Fin n) F₁) :
    TmaxMatrix (G.map e) = TmaxMatrix G := by
  simp only [TmaxMatrix_def, tauExpMatrix_def, tauMatrix_def,
    recoveryFamilyMatrix_map_ringEquiv e G]

private lemma TqnField_le_of_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (n k : ℕ) :
    TqnField F₂ n k ≤ TqnField F₁ n k := by
  rw [TqnField_def (F := F₁)]
  refine le_iInf (α := ℝ≥0∞) fun G ↦ le_iInf (α := ℝ≥0∞) fun hG ↦ ?_
  have hrank : (G.map e.toRingHom).rank = k := by
    rw [Matrix.rank_map, hG]
  exact (TqnField_le_of_rank_eq hrank).trans_eq (TmaxMatrix_map_ringEquiv e G)

/-- Field isomorphisms preserve `TqnField`. -/
theorem TqnField_eq_of_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (n k : ℕ) :
    TqnField F₁ n k = TqnField F₂ n k :=
  le_antisymm (TqnField_le_of_ringEquiv e.symm n k) (TqnField_le_of_ringEquiv e n k)

/-- Finite fields of equal cardinality have the same `TqnField`. -/
theorem TqnField_eq_of_card_eq {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [Field F₂] [Fintype F₂]
    (hcard : Fintype.card F₁ = Fintype.card F₂) (n k : ℕ) :
    TqnField F₁ n k = TqnField F₂ n k :=
  TqnField_eq_of_ringEquiv (FiniteField.ringEquivOfCardEq hcard) n k

/-- Identification of `Tqn q n k` with `TqnField F n k` for any finite field `F` of cardinality
`q`. -/
theorem Tqn_eq_TqnField {F : Type*} [Field F] [Fintype F] {q n k : ℕ}
    (hcard : Fintype.card F = q) :
    Tqn q n k = TqnField F n k := by
  have hq : IsPrimePow q := hcard ▸ FiniteField.isPrimePow_card F
  rw [isPrimePow_nat_iff] at hq
  rcases hq with ⟨p, m, hp, hm, rfl⟩
  have : Fact p.Prime := ⟨hp⟩
  let F₀ : Type := GaloisField p m
  have : Fintype F₀ := Fintype.ofFinite F₀
  have hcard₀ : Fintype.card F₀ = p ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p m hm.ne'
  have heq₀ : TqnField F₀ n k = TqnField F n k :=
    TqnField_eq_of_card_eq (hcard₀.trans hcard.symm) n k
  rw [← heq₀]
  apply le_antisymm (Tqn_le_TqnField hcard₀)
  rw [Tqn_def]
  refine le_iInf (α := ℝ≥0∞) fun K ↦ le_iInf (α := ℝ≥0∞) fun _ ↦
    le_iInf (α := ℝ≥0∞) fun _ ↦ le_iInf (α := ℝ≥0∞) fun hK ↦ ?_
  exact (TqnField_eq_of_card_eq (hcard₀.trans hK.symm) n k).le

private def projEquivOfRingEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (k : ℕ) :
    Projectivization F₁ (Fin k → F₁) ≃ Projectivization F₂ (Fin k → F₂) where
  toFun := Projectivization.map (ringEquivLinearMap e k) (ringEquivLinearMap_injective e k)
  invFun := Projectivization.map (ringEquivLinearMap e.symm k)
    (ringEquivLinearMap_injective e.symm k)
  left_inv P := by
    induction P using Projectivization.ind with
    | h v hv =>
      simp only [Projectivization.map_mk]
      congr 1
      ext r
      exact e.symm_apply_apply (v r)
  right_inv P := by
    induction P using Projectivization.ind with
    | h v hv =>
      simp only [Projectivization.map_mk]
      congr 1
      ext r
      exact e.apply_symm_apply (v r)

private lemma submodule_projEquivOfRingEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) {k : ℕ} (P : Projectivization F₁ (Fin k → F₁)) :
    ∀ w : Fin k → F₂, w ∈ (projEquivOfRingEquiv e k P).submodule ↔
      ∃ v ∈ P.submodule, ringEquivLinearMap e k v = w := by
  induction P using Projectivization.ind with
  | h v hv =>
    intro w
    change w ∈ (Projectivization.map (ringEquivLinearMap e k)
      (ringEquivLinearMap_injective e k) (Projectivization.mk F₁ v hv)).submodule ↔ _
    rw [Projectivization.map_mk, Projectivization.submodule_mk, Projectivization.submodule_mk,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c₂, rfl⟩
      refine ⟨e.symm c₂ • v, Submodule.mem_span_singleton.mpr ⟨e.symm c₂, rfl⟩, ?_⟩
      ext r
      change e (e.symm c₂ * v r) = c₂ * e (v r)
      rw [map_mul, e.apply_symm_apply]
    · rintro ⟨u, hu, rfl⟩
      rcases Submodule.mem_span_singleton.mp hu with ⟨c₁, rfl⟩
      refine ⟨e c₁, ?_⟩
      ext r
      exact (map_mul e c₁ (v r)).symm

private lemma mem_recoveryFamilyPG_image_projEquiv_imp {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) {k : ℕ} (i : Fin k)
    (S : Finset (Projectivization F₁ (Fin k → F₁)))
    [DecidableEq (Projectivization F₂ (Fin k → F₂))]
    (hS : S ∈ recoveryFamilyPG i) :
    S.image (projEquivOfRingEquiv e k) ∈ recoveryFamilyPG i := by
  rw [mem_recoveryFamilyPG] at hS ⊢
  let U₂ : Submodule F₂ (Fin k → F₂) := ⨆ Q ∈ S.image (projEquivOfRingEquiv e k), Q.submodule
  let U₁' : Submodule F₁ (Fin k → F₁) :=
    { carrier := {u | ringEquivLinearMap e k u ∈ U₂}
      add_mem' := fun {a b} ha hb ↦ by
        change ringEquivLinearMap e k (a + b) ∈ U₂
        rw [map_add]; exact U₂.add_mem ha hb
      zero_mem' := by
        change ringEquivLinearMap e k 0 ∈ U₂
        rw [map_zero]; exact U₂.zero_mem
      smul_mem' := fun c {a} ha ↦ by
        change ringEquivLinearMap e k (c • a) ∈ U₂
        have hsmul : ringEquivLinearMap e k (c • a) = e c • ringEquivLinearMap e k a := by
          ext r; exact map_mul e c (a r)
        rw [hsmul]; exact U₂.smul_mem (e c) ha }
  have hle : (⨆ P ∈ S, P.submodule) ≤ U₁' := by
    rw [iSup₂_le_iff]
    intro P hP u hu
    have hu' : ringEquivLinearMap e k u ∈ (projEquivOfRingEquiv e k P).submodule :=
      (submodule_projEquivOfRingEquiv e P _).mpr ⟨u, hu, rfl⟩
    have hsub : (projEquivOfRingEquiv e k P).submodule ≤ U₂ :=
      le_iSup₂ (f := fun Q _ ↦ Q.submodule) (projEquivOfRingEquiv e k P)
        (Finset.mem_image_of_mem _ hP)
    exact hsub hu'
  have hmem : ringEquivLinearMap e k (Pi.single i (1 : F₁)) ∈ U₂ := hle hS
  rwa [ringEquivLinearMap_single e i] at hmem

private lemma mem_recoveryFamilyPG_map_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) {k : ℕ} (i : Fin k)
    (S : Finset (Projectivization F₁ (Fin k → F₁)))
    [DecidableEq (Projectivization F₂ (Fin k → F₂))] :
    S.image (projEquivOfRingEquiv e k) ∈ recoveryFamilyPG i ↔
      S ∈ recoveryFamilyPG i := by
  classical
  refine ⟨fun h ↦ ?_, mem_recoveryFamilyPG_image_projEquiv_imp e i S⟩
  have h' := mem_recoveryFamilyPG_image_projEquiv_imp e.symm i
    (S.image (projEquivOfRingEquiv e k)) h
  have himg : (S.image (projEquivOfRingEquiv e k)).image (projEquivOfRingEquiv e.symm k) = S := by
    ext P
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨R, hR, rfl⟩, rfl⟩
      have heq : projEquivOfRingEquiv e.symm k (projEquivOfRingEquiv e k R) = R :=
        (projEquivOfRingEquiv e k).left_inv R
      rwa [heq]
    · intro hP
      exact ⟨projEquivOfRingEquiv e k P, ⟨P, hP, rfl⟩, (projEquivOfRingEquiv e k).left_inv P⟩
  rwa [himg] at h'

private lemma tauDist_comp_projEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) {k : ℕ} (i : Fin k)
    (ω : ℕ → Projectivization F₁ (Fin k → F₁)) :
    tauDist i (fun m ↦ projEquivOfRingEquiv e k (ω m)) = tauDist i ω := by
  classical
  apply WithTop.eq_of_forall_le_coe_iff
  intro m
  change tauDist i (fun t ↦ projEquivOfRingEquiv e k (ω t)) ≤ (m : WithTop ℕ) ↔
    tauDist i ω ≤ (m : WithTop ℕ)
  rw [tauDist_le_coe_iff, tauDist_le_coe_iff]
  have himg : (Finset.range m).image (fun t ↦ projEquivOfRingEquiv e k (ω t)) =
      ((Finset.range m).image ω).image (projEquivOfRingEquiv e k) := by
    ext Q
    simp
  rw [himg, mem_recoveryFamilyPG_map_ringEquiv]

private lemma infinitePiNat_eq_infinitePi' {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] :
    (Measure.infinitePiNat fun _ : ℕ ↦ ν) = (Measure.infinitePi fun _ : ℕ ↦ ν) :=
  (Measure.isProjectiveLimit_infinitePiNat (fun _ : ℕ ↦ ν)).unique
    (Measure.isProjectiveLimit_infinitePi (fun _ : ℕ ↦ ν))

private lemma tauExpDist_map_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) {k : ℕ} (μ : PMF (Projectivization F₁ (Fin k → F₁))) (i : Fin k) :
    tauExpDist (μ.map (projEquivOfRingEquiv e k)) i = tauExpDist μ i := by
  let _ : MeasurableSpace (Projectivization F₁ (Fin k → F₁)) := ⊤
  let _ : MeasurableSpace (Projectivization F₂ (Fin k → F₂)) := ⊤
  rw [tauExpDist_eq_lintegral rfl, tauExpDist_eq_lintegral rfl]
  let e_m : Projectivization F₁ (Fin k → F₁) ≃ᵐ Projectivization F₂ (Fin k → F₂) :=
    { toEquiv := projEquivOfRingEquiv e k
      measurable_toFun := fun _ _ ↦ trivial
      measurable_invFun := fun _ _ ↦ trivial }
  let Φ : (ℕ → Projectivization F₁ (Fin k → F₁)) ≃ᵐ (ℕ → Projectivization F₂ (Fin k → F₂)) :=
    MeasurableEquiv.piCongrRight fun _ ↦ e_m
  have hmap_μ : (μ.map (projEquivOfRingEquiv e k)).toMeasure = μ.toMeasure.map e_m :=
    (PMF.toMeasure_map (projEquivOfRingEquiv e k) μ e_m.measurable).symm
  have hmap_pi : (Measure.infinitePiNat fun _ : ℕ ↦
        (μ.map (projEquivOfRingEquiv e k)).toMeasure) =
      (Measure.infinitePiNat fun _ : ℕ ↦ μ.toMeasure).map Φ := by
    rw [infinitePiNat_eq_infinitePi', infinitePiNat_eq_infinitePi']
    simp_rw [hmap_μ]
    exact (Measure.infinitePi_map_pi (fun _ : ℕ ↦ μ.toMeasure)
      (fun _ ↦ e_m.measurable)).symm
  rw [hmap_pi, MeasureTheory.lintegral_map_equiv]
  refine lintegral_congr fun ω ↦ ?_
  change ENat.toENNReal (tauDist i (fun m ↦ projEquivOfRingEquiv e k (ω m))) = _
  rw [tauDist_comp_projEquiv]

private lemma TmaxDist_map_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) {k : ℕ} (μ : PMF (Projectivization F₁ (Fin k → F₁))) :
    TmaxDist F₂ k (μ.map (projEquivOfRingEquiv e k)) = TmaxDist F₁ k μ := by
  simp only [TmaxDist_def]
  exact iSup_congr fun i ↦ tauExpDist_map_ringEquiv e μ i

private lemma TbarField_le_of_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (k : ℕ) :
    TbarField F₂ k ≤ TbarField F₁ k := by
  rw [TbarField_def (F := F₁)]
  refine le_iInf (α := ℝ≥0∞) fun μ ↦ ?_
  exact (TbarField_le (μ.map (projEquivOfRingEquiv e k))).trans_eq (TmaxDist_map_ringEquiv e μ)

/-- Field isomorphisms preserve `TbarField`. -/
theorem TbarField_eq_of_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (k : ℕ) :
    TbarField F₁ k = TbarField F₂ k :=
  le_antisymm (TbarField_le_of_ringEquiv e.symm k) (TbarField_le_of_ringEquiv e k)

/-- Finite fields of equal cardinality have the same `TbarField`. -/
theorem TbarField_eq_of_card_eq {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [Field F₂] [Fintype F₂]
    (hcard : Fintype.card F₁ = Fintype.card F₂) (k : ℕ) :
    TbarField F₁ k = TbarField F₂ k :=
  TbarField_eq_of_ringEquiv (FiniteField.ringEquivOfCardEq hcard) k

/-- Identification of `Tbar q k` with `TbarField F k` for any finite field `F` of cardinality
`q`. -/
theorem Tbar_eq_TbarField {F : Type*} [Field F] [Fintype F] {q k : ℕ}
    (hcard : Fintype.card F = q) :
    Tbar q k = TbarField F k := by
  have hq : IsPrimePow q := hcard ▸ FiniteField.isPrimePow_card F
  rw [isPrimePow_nat_iff] at hq
  rcases hq with ⟨p, m, hp, hm, rfl⟩
  have : Fact p.Prime := ⟨hp⟩
  let F₀ : Type := GaloisField p m
  have : Fintype F₀ := Fintype.ofFinite F₀
  have hcard₀ : Fintype.card F₀ = p ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p m hm.ne'
  have heq₀ : TbarField F₀ k = TbarField F k :=
    TbarField_eq_of_card_eq (hcard₀.trans hcard.symm) k
  rw [← heq₀]
  apply le_antisymm (Tbar_le_TbarField hcard₀)
  rw [Tbar_def]
  refine le_iInf fun K ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hK ↦ ?_
  exact (TbarField_eq_of_card_eq (hcard₀.trans hK.symm) k).le

/-! ### 3. Zero-column elimination -/

/-- Finset of column indices of `G` whose columns are nonzero. -/
noncomputable def nonzeroCols {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ G.col j ≠ 0

/-- Membership characterization for `nonzeroCols`. -/
@[simp]
theorem mem_nonzeroCols {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} {j : Fin n} :
    j ∈ nonzeroCols G ↔ G.col j ≠ 0 := by
  classical
  rw [nonzeroCols]; simp

/-- Definitional expansion of `nonzeroCols` with decidable column equality. -/
theorem nonzeroCols_def {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) [DecidablePred fun j : Fin n ↦ G.col j ≠ 0] :
    nonzeroCols G = Finset.univ.filter fun j ↦ G.col j ≠ 0 := by
  ext j; simp [mem_nonzeroCols]

/-- Submatrix obtained by retaining only the nonzero columns of `G`. -/
noncomputable def nonzeroSubmatrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Matrix (Fin k) (Fin (nonzeroCols G).card) F :=
  G.submatrix id fun c ↦ ((nonzeroCols G).orderIsoOfFin rfl c).1

/-- Definitional expansion of `nonzeroSubmatrix`. -/
theorem nonzeroSubmatrix_def {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) :
    nonzeroSubmatrix G = G.submatrix id fun c ↦ ((nonzeroCols G).orderIsoOfFin rfl c).1 := by
  rfl

/-- Entrywise evaluation of `nonzeroSubmatrix`. -/
@[simp]
theorem nonzeroSubmatrix_apply {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (c : Fin (nonzeroCols G).card) :
    nonzeroSubmatrix G i c = G i ((nonzeroCols G).orderIsoOfFin rfl c).1 := by
  rfl

/-- Every column of `nonzeroSubmatrix G` is nonzero. -/
theorem col_ne_zero_nonzeroSubmatrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (c : Fin (nonzeroCols G).card) :
    (nonzeroSubmatrix G).col c ≠ 0 := by
  change G.col ((nonzeroCols G).orderIsoOfFin rfl c).1 ≠ 0
  exact mem_nonzeroCols.mp ((nonzeroCols G).orderIsoOfFin rfl c).2

private lemma rank_submatrix_eq_of_span {F : Type*} [Field F] {k n m : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (f : Fin m → Fin n)
    (h : ∀ j, G.col j ∈ Submodule.span F (Set.range (G.submatrix id f).col)) :
    (G.submatrix id f).rank = G.rank := by
  have hspan : Submodule.span F (Set.range (G.submatrix id f).col) =
      Submodule.span F (Set.range G.col) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨c, rfl⟩; exact Submodule.subset_span ⟨f c, rfl⟩
    · rintro _ ⟨j, rfl⟩; exact h j
  rw [Matrix.rank_eq_finrank_span_cols, hspan, ← Matrix.rank_eq_finrank_span_cols]

/-- Deleting zero columns preserves full row rank `k`. -/
theorem rank_nonzeroSubmatrix {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) :
    (nonzeroSubmatrix G).rank = k := by
  refine (rank_submatrix_eq_of_span G _ fun j ↦ ?_).trans hG
  by_cases hj : G.col j = 0
  · rw [hj]; exact Submodule.zero_mem _
  · let c := ((nonzeroCols G).orderIsoOfFin rfl).symm ⟨j, mem_nonzeroCols.mpr hj⟩
    have hc : (nonzeroSubmatrix G).col c = G.col j := by
      ext r; change G r ((nonzeroCols G).orderIsoOfFin rfl c).1 = G r j; simp [c]
    rw [← hc]; exact Submodule.subset_span ⟨c, rfl⟩

private lemma pos_width_of_rank_eq' {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) (hk : 0 < k) : 0 < n := by
  by_contra hn
  obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
  have hzero : G.rank = 0 := by
    rw [Matrix.rank_eq_finrank_span_cols, Set.range_eq_empty, Submodule.span_empty, finrank_bot]
  omega

private lemma tauExpMatrix_submatrix_equiv' {F : Type*} [Field F] {k m n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (σ : Fin m ≃ Fin n) (i : Fin k) :
    tauExpMatrix (G.submatrix id σ) i = tauExpMatrix G i := by
  have hm : m = n := by simpa using Fintype.card_congr σ
  subst hm; exact tauExpMatrix_submatrix_equiv G σ i

private lemma inv_choose_add_inv_choose_succ {m s : ℕ} (hm : 1 ≤ m) (hs : s ≤ m - 1) :
    (m.choose s : ℝ)⁻¹ + (m.choose (s + 1) : ℝ)⁻¹ =
      ((m + 1 : ℝ) / m) * ((m - 1).choose s : ℝ)⁻¹ := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  have h1 : (d.choose s : ℝ) * ((d + 1 : ℕ) : ℝ) =
      ((d + 1).choose s : ℝ) * ((d + 1 - s : ℕ) : ℝ) := by exact_mod_cast Nat.choose_mul_succ_eq d s
  have h2 : ((d + 1 : ℕ) : ℝ) * (d.choose s : ℝ) =
      ((d + 1).choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq d s
  have hc : (d.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have ha : ((d + 1).choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hb : ((d + 1).choose (s + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hd : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  have hd_sub : ((d + 1 - s : ℕ) : ℝ) + ((s + 1 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  simp only [Nat.add_sub_cancel]; field_simp [ha, hb, hc, hd]
  calc (((d + 1).choose (s + 1) : ℝ) + ((d + 1).choose s : ℝ)) *
          ((d + 1 : ℕ) : ℝ) * (d.choose s : ℝ)
      = ((d + 1).choose (s + 1) : ℝ) * ((d.choose s : ℝ) * ((d + 1 : ℕ) : ℝ)) +
          ((d + 1).choose s : ℝ) * (((d + 1 : ℕ) : ℝ) * (d.choose s : ℝ)) := by ring
    _ = ((d + 1).choose (s + 1) : ℝ) * ((d + 1).choose s : ℝ) *
          (((d + 1 - s : ℕ) : ℝ) + ((s + 1 : ℕ) : ℝ)) := by rw [h1, h2]; ring
    _ = ((d + 1).choose s : ℝ) * ((d + 1).choose (s + 1) : ℝ) * (((d + 1 : ℕ) : ℝ) + 1) := by
          rw [hd_sub]; ring

private lemma rank_submatrix_castSucc_of_col_last_zero {F : Type*} [Field F] {k m : ℕ}
    {G : Matrix (Fin k) (Fin (m + 1)) F} (hG : G.rank = k) (hlast : G.col (Fin.last m) = 0) :
    (G.submatrix id Fin.castSucc).rank = k := by
  refine (rank_submatrix_eq_of_span G Fin.castSucc fun j ↦ ?_).trans hG
  cases j using Fin.lastCases with
  | last => rw [hlast]; exact Submodule.zero_mem _
  | cast j' => exact Submodule.subset_span ⟨j', rfl⟩

private lemma tauExpMatrix_drop_last_zero_le {F : Type*} [Field F] {k m : ℕ}
    {G : Matrix (Fin k) (Fin (m + 1)) F} (hG : G.rank = k)
    (hlast : G.col (Fin.last m) = 0) (i : Fin k) :
    tauExpMatrix (G.submatrix id Fin.castSucc) i ≤ tauExpMatrix G i := by
  classical
  let G' : Matrix (Fin k) (Fin m) F := G.submatrix id Fin.castSucc
  have hG' : G'.rank = k := rank_submatrix_castSucc_of_col_last_zero hG hlast
  have hm : 1 ≤ m := pos_width_of_rank_eq' hG' (Fin.pos i)
  let proj : Finset (Fin (m + 1)) → Finset (Fin m) :=
    fun S ↦ Finset.univ.filter fun j ↦ j.castSucc ∈ S
  let emb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
  let φ : Bool → Finset (Fin m) → Finset (Fin (m + 1)) :=
    fun b S' ↦ if b then insert (Fin.last m) (S'.map emb) else S'.map emb
  have hnot : ∀ S' : Finset (Fin m), Fin.last m ∉ S'.map emb := fun S' h ↦ by
    rcases Finset.mem_map.mp h with ⟨a, _, ha⟩; exact (Fin.castSucc_lt_last a).ne ha
  have hproj : ∀ b S', proj (φ b S') = S' := fun b S' ↦ by cases b <;> ext j <;> simp [φ, proj, emb]
  have hmem : ∀ S, S ∈ recoveryFamilyMatrix G i ↔ proj S ∈ recoveryFamilyMatrix G' i := by
    intro S; simp only [mem_recoveryFamilyMatrix]
    have hspan : Submodule.span F (G.col '' (S : Set (Fin (m + 1)))) =
        Submodule.span F (G'.col '' (proj S : Set (Fin m))) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨j, hj, rfl⟩
        cases j using Fin.lastCases with
        | last => rw [hlast]; exact Submodule.zero_mem _
        | cast j' => exact Submodule.subset_span ⟨j', Finset.mem_filter.mpr ⟨by simp, hj⟩, rfl⟩
      · rintro _ ⟨j, hj, rfl⟩
        exact Submodule.subset_span ⟨j.castSucc, (Finset.mem_filter.mp hj).2, rfl⟩
    rw [hspan]
  let ℱ := Finset.univ.filter fun S : Finset (Fin (m + 1)) ↦ S ∉ recoveryFamilyMatrix G i
  let ℱ' := Finset.univ.filter fun S' : Finset (Fin m) ↦ S' ∉ recoveryFamilyMatrix G' i
  have hℱ : ℱ = ℱ'.image (φ true) ∪ ℱ'.image (φ false) := by
    ext S; simp only [ℱ, ℱ', Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun hS ↦ ?_, fun h ↦ by
      rcases h with ⟨S', hS', rfl⟩ | ⟨S', hS', rfl⟩
      · exact fun h' ↦ hS' (hproj _ S' ▸ (hmem _).mp h')
      · exact fun h' ↦ hS' (hproj _ S' ▸ (hmem _).mp h')⟩
    have hS' : proj S ∉ recoveryFamilyMatrix G' i := fun h ↦ hS ((hmem S).mpr h)
    by_cases hl : Fin.last m ∈ S
    · exact Or.inl ⟨proj S, hS', Finset.ext fun x ↦ by
        cases x using Fin.lastCases <;> simp [φ, proj, emb, hl]⟩
    · exact Or.inr ⟨proj S, hS', Finset.ext fun x ↦ by
        cases x using Fin.lastCases <;> simp [φ, proj, emb, hl]⟩
  have hdisj : Disjoint (ℱ'.image (φ true)) (ℱ'.image (φ false)) := by
    rw [Finset.disjoint_left]; rintro _ h₁ h₂
    rcases Finset.mem_image.mp h₁ with ⟨S₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨S₂, _, hEq⟩
    exact hnot S₂ (hEq ▸ Finset.mem_insert_self _ _ : Fin.last m ∈ φ false S₂)
  have hsum_real : (tauExpMatrix G i).toReal =
      ((m + 1 : ℝ) / m) * (tauExpMatrix G' i).toReal := by
    rw [toReal_tauExpMatrix_eq_sum_nonRecovery_subsets hG i,
      toReal_tauExpMatrix_eq_sum_nonRecovery_subsets hG' i, Nat.add_sub_cancel]
    change ∑ S ∈ ℱ, (m.choose S.card : ℝ)⁻¹ =
      ((m + 1 : ℝ) / m) * ∑ S' ∈ ℱ', ((m - 1).choose S'.card : ℝ)⁻¹
    have hinj : ∀ b, Function.Injective (φ b) := fun b S₁ S₂ h ↦ by
      simpa [hproj] using congrArg proj h
    rw [hℱ, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hinj true h),
      Finset.sum_image (fun _ _ _ _ h ↦ hinj false h), ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' hS' ↦ ?_
    have hlt : S'.card < m := by
      have hnu : S' ≠ Finset.univ := fun hEq ↦
        (Finset.mem_filter.mp hS').2 (hEq ▸ univ_mem_recoveryFamilyMatrix_of_rank_eq hG' i)
      exact lt_of_le_of_ne (by simpa using Finset.card_le_univ S') fun hc ↦
        hnu (Finset.eq_univ_of_card S' (by simpa using hc))
    rw [show (φ true S').card = S'.card + 1 by simp [φ, Finset.card_insert_of_notMem (hnot S')],
      show (φ false S').card = S'.card by simp [φ], add_comm,
      inv_choose_add_inv_choose_succ hm (Nat.le_pred_of_lt hlt)]
  have hle_real : (tauExpMatrix G' i).toReal ≤ (tauExpMatrix G i).toReal :=
    hsum_real ▸ le_mul_of_one_le_left ENNReal.toReal_nonneg
      ((one_le_div (Nat.cast_pos.mpr hm)).mpr (by linarith))
  rw [← ENNReal.ofReal_toReal (tauExpMatrix_ne_top_of_rank_eq hG' i),
    ← ENNReal.ofReal_toReal (tauExpMatrix_ne_top_of_rank_eq hG i)]
  exact ENNReal.ofReal_le_ofReal hle_real

/-- Eliminating zero columns does not increase the expected recovery time of any strand. -/
theorem tauExpMatrix_nonzeroSubmatrix_le {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) (i : Fin k) :
    tauExpMatrix (nonzeroSubmatrix G) i ≤ tauExpMatrix G i := by
  induction n generalizing k with
  | zero => exact False.elim ((pos_width_of_rank_eq' hG (Fin.pos i)).false)
  | succ m ih =>
    by_cases hzero : ∃ j₀ : Fin (m + 1), G.col j₀ = 0
    · rcases hzero with ⟨j₀, hj₀⟩
      let τ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap j₀ (Fin.last m)
      let G₁ : Matrix (Fin k) (Fin (m + 1)) F := G.submatrix id τ
      let G' : Matrix (Fin k) (Fin m) F := G₁.submatrix id Fin.castSucc
      have hG₁ : G₁.rank = k := (rank_submatrix_eq_of_span G τ fun j ↦
        Submodule.subset_span ⟨τ.symm j, by ext r; simp [Matrix.col_apply]⟩).trans hG
      have hlast : G₁.col (Fin.last m) = 0 := by
        ext r; change G r (τ (Fin.last m)) = 0
        rw [Equiv.swap_apply_right]; exact congrFun hj₀ r
      have hG' : G'.rank = k := rank_submatrix_castSucc_of_col_last_zero hG₁ hlast
      let fCols : nonzeroCols G' → nonzeroCols G := fun x ↦ ⟨τ x.1.castSucc,
        mem_nonzeroCols.mpr (by change G'.col x.1 ≠ 0; exact mem_nonzeroCols.mp x.2)⟩
      have hbij : Function.Bijective fCols := ⟨fun x y h ↦
        Subtype.ext (Fin.castSucc_injective m (τ.injective (congrArg Subtype.val h))), fun y ↦ by
        have hne : τ.symm y.1 ≠ Fin.last m := fun hEq ↦ (mem_nonzeroCols.mp y.2) (by
          rw [(Equiv.symm_apply_eq τ).mp hEq]; simpa [τ] using hj₀)
        have hc : (⟨(τ.symm y.1).1, Fin.val_lt_last hne⟩ : Fin m).castSucc = τ.symm y.1 := rfl
        refine ⟨⟨⟨(τ.symm y.1).1, Fin.val_lt_last hne⟩, mem_nonzeroCols.mpr (by
          change G.col (τ (⟨(τ.symm y.1).1, Fin.val_lt_last hne⟩ : Fin m).castSucc) ≠ 0
          rw [hc, Equiv.apply_symm_apply]; exact mem_nonzeroCols.mp y.2)⟩,
          Subtype.ext (by simp [fCols, hc])⟩⟩
      let σ : Fin (nonzeroCols G').card ≃ Fin (nonzeroCols G).card :=
        ((nonzeroCols G').orderIsoOfFin rfl).toEquiv.trans
          ((Equiv.ofBijective fCols hbij).trans ((nonzeroCols G).orderIsoOfFin rfl).toEquiv.symm)
      have hsub_eq : (nonzeroSubmatrix G).submatrix id σ = nonzeroSubmatrix G' := by
        ext r c
        have h1 : ((nonzeroCols G).orderIsoOfFin rfl (σ c)).1 =
            τ (((nonzeroCols G').orderIsoOfFin rfl c).1.castSucc) := by
          simp [σ, fCols, Equiv.ofBijective]
        change G r ((nonzeroCols G).orderIsoOfFin rfl (σ c)).1 =
          G₁ r ((nonzeroCols G').orderIsoOfFin rfl c).1.castSucc
        rw [h1]; rfl
      calc tauExpMatrix (nonzeroSubmatrix G) i
          = tauExpMatrix (nonzeroSubmatrix G') i :=
              hsub_eq ▸ (tauExpMatrix_submatrix_equiv' (nonzeroSubmatrix G) σ i).symm
        _ ≤ tauExpMatrix G' i := ih hG' i
        _ ≤ tauExpMatrix G₁ i := tauExpMatrix_drop_last_zero_le hG₁ hlast i
        _ = tauExpMatrix G i := tauExpMatrix_submatrix_equiv G τ i
    · have hne : ∀ j : Fin (m + 1), G.col j ≠ 0 := not_exists.mp hzero
      let σ : Fin (nonzeroCols G).card ≃ Fin (m + 1) :=
        ((nonzeroCols G).orderIsoOfFin rfl).toEquiv.trans ⟨fun x ↦ x.1,
          fun j ↦ ⟨j, mem_nonzeroCols.mpr (hne j)⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
      exact (tauExpMatrix_submatrix_equiv' G σ i).le

/-- Eliminating zero columns does not increase the worst-case expectation `TmaxMatrix`. -/
theorem TmaxMatrix_nonzeroSubmatrix_le {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) :
    TmaxMatrix (nonzeroSubmatrix G) ≤ TmaxMatrix G := by
  cases k with
  | zero => simp [TmaxMatrix_def]
  | succ k =>
    rw [TmaxMatrix_def, TmaxMatrix_def]
    exact iSup_mono fun i ↦ tauExpMatrix_nonzeroSubmatrix_le hG i

/-! ### 4. Column replication -/

/-- Matrix obtained by replicating each column of `G` `r` times. -/
def replicateCols {F : Type*} {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (r : ℕ) :
    Matrix (Fin k) (Fin (n * r)) F :=
  Matrix.of fun i c ↦ G i (finProdFinEquiv.symm c).1

/-- Definitional expansion of `replicateCols`. -/
theorem replicateCols_def {F : Type*} {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (r : ℕ) :
    replicateCols G r = Matrix.of fun i c ↦ G i (finProdFinEquiv.symm c).1 := by
  rfl

/-- Entrywise evaluation of `replicateCols`. -/
@[simp]
theorem replicateCols_apply {F : Type*} {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (r : ℕ)
    (i : Fin k) (c : Fin (n * r)) :
    replicateCols G r i c = G i (finProdFinEquiv.symm c).1 := by
  rfl

/-- Replicating every column `r ≥ 1` times preserves matrix rank. -/
theorem rank_replicateCols {F : Type*} [Field F] {k n : ℕ} (G : Matrix (Fin k) (Fin n) F)
    {r : ℕ} (hr : 1 ≤ r) :
    (replicateCols G r).rank = G.rank := by
  have hrange : Set.range (replicateCols G r).col = Set.range G.col := by
    ext v; simp only [Set.mem_range]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨_, hc⟩, fun ⟨j, hj⟩ ↦ ⟨finProdFinEquiv (j, ⟨0, hr⟩), ?_⟩⟩
    rw [← hj]; ext i; simp [Matrix.col_apply]
  rw [Matrix.rank_eq_finrank_span_cols, hrange, ← Matrix.rank_eq_finrank_span_cols]

/-- Replicating every column `r ≥ 1` times preserves expected recovery time of every strand. -/
theorem tauExpMatrix_replicateCols {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) {r : ℕ} (hr : 1 ≤ r) (i : Fin k) :
    tauExpMatrix (replicateCols G r) i = tauExpMatrix G i := by
  by_cases hn : 0 < n
  · have hnr : 0 < n * r := Nat.mul_pos hn hr
    have : NeZero n := ⟨hn.ne'⟩
    have : NeZero (n * r) := ⟨hnr.ne'⟩
    rw [tauExpMatrix_eq_of_pos hnr, tauExpMatrix_eq_of_pos hn]
    let π : Fin (n * r) → Fin n := fun c ↦ (finProdFinEquiv.symm c).1
    let Φ : (ℕ → Fin (n * r)) → (ℕ → Fin n) := fun ω t ↦ π (ω t)
    have hπ_map : (uniformOn (Set.univ : Set (Fin (n * r)))).map π =
        uniformOn (Set.univ : Set (Fin n)) := by
      refine Measure.ext_of_singleton fun j ↦ ?_
      rw [Measure.map_apply (measurable_of_finite π) (measurableSet_singleton j)]
      simp_rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
      let emb : Fin r ↪ Fin (n * r) := ⟨fun b ↦ finProdFinEquiv (j, b),
        fun _ _ h ↦ congrArg Prod.snd (finProdFinEquiv.injective h)⟩
      have hpre : π ⁻¹' {j} = ((Finset.univ.map emb : Finset (Fin (n * r))) : Set _) := by
        ext c; simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_map,
          Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ ⟨(finProdFinEquiv.symm c).2, ?_⟩, fun ⟨b, hb⟩ ↦ ?_⟩
        · change finProdFinEquiv (j, (finProdFinEquiv.symm c).2) = c
          rw [← h, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
        · rw [← hb]; exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, b))
      rw [hpre, Measure.count_apply_finset, Finset.card_map, Finset.card_fin, Nat.cast_mul]
      conv_lhs => lhs; rw [← one_mul (r : ℝ≥0∞)]
      rw [ENNReal.mul_div_mul_right _ _
          (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top r)]
    have hΦ_map : (iidColMeasure (n * r)).map Φ = iidColMeasure n := by
      rw [iidColMeasure_eq_infinitePi, iidColMeasure_eq_infinitePi,
        Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_finite π)]
      simp_rw [hπ_map]
    have htau : ∀ ω, tauMatrix (replicateCols G r) i ω = tauMatrix G i (Φ ω) := fun ω ↦ by
      apply WithTop.eq_of_forall_le_coe_iff; intro m
      change tauMatrix (replicateCols G r) i ω ≤ (m : WithTop ℕ) ↔
        tauMatrix G i (Φ ω) ≤ (m : WithTop ℕ)
      rw [tauMatrix_le_coe_iff, tauMatrix_le_coe_iff, mem_recoveryFamilyMatrix,
        mem_recoveryFamilyMatrix]
      have himg : (replicateCols G r).col '' (((Finset.range m).image ω : Finset _) : Set _) =
          G.col '' (((Finset.range m).image (Φ ω) : Finset _) : Set _) := by
        ext v; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_range, Φ, π]
        exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, hv⟩ ↦ ⟨(finProdFinEquiv.symm (ω t)).1, ⟨t, ht, rfl⟩, hv⟩,
          fun ⟨_, ⟨t, ht, rfl⟩, hv⟩ ↦ ⟨ω t, ⟨t, ht, rfl⟩, hv⟩⟩
      rw [himg]
    have hmeas : Measurable fun ω : ℕ → Fin n ↦ ENat.toENNReal (tauMatrix G i ω) :=
      (measurable_of_countable _).comp (measurable_tauMatrix G i)
    simp_rw [htau]
    rw [← MeasureTheory.lintegral_map hmeas (by fun_prop : Measurable Φ), hΦ_map]
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    have hnr0 : ¬ 0 < n * r := by simp [hn0]
    rw [tauExpMatrix_def, dite_eq_right hnr0, tauExpMatrix_def, dite_eq_right hn]

/-- Replicating every column `r ≥ 1` times preserves `TmaxMatrix`. -/
theorem TmaxMatrix_replicateCols {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) {r : ℕ} (hr : 1 ≤ r) :
    TmaxMatrix (replicateCols G r) = TmaxMatrix G := by
  simp only [TmaxMatrix_def]
  exact iSup_congr fun i ↦ tauExpMatrix_replicateCols G hr i

/-- Replicating columns of a full-rank matrix `G` upper-bounds `TqnField F (n * r) k`. -/
theorem TqnField_mul_le_TmaxMatrix {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) {r : ℕ} (hr : 1 ≤ r) :
    TqnField F (n * r) k ≤ TmaxMatrix G :=
  (TqnField_le_of_rank_eq ((rank_replicateCols G hr).trans hG)).trans_eq
    (TmaxMatrix_replicateCols G hr)

end Papers.arxiv_2501_12274
