module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Doucha, Dominik Kwietniak, Maciej
   Malicki, Piotr Niemiec, "Automorphism groups of measures on the Cantor space. Part I: Good
   measures and Rokhlin properties", arXiv:2501.17098v1, https://arxiv.org/abs/2501.17098v1, DOI:
   https://doi.org/10.1090/proc/17680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17098.PartitionBackAndForth

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Nat

/-!
# Fraïssé Inverse Limit Measures, Akin's Uniqueness, and Theorem 3.4

This module formalizes the remaining main results of Section 3 (`\label{sec:good-ultra}`) of
Doucha, Kwietniak, Malicki, and Niemiec (`arXiv:2501.17098`):

1. **Proposition 3.3 (`\label{prop:fraissemeasure}`, `exists_maximal_ultrahomogeneous_measure`)**:
   for every group-like set `V ⊆ [0, 1]`, the category `\mathcal{F}_V` (`MeasPartition V`) admits
   a Fraïssé chain whose inverse limit defines a full, maximal, ultrahomogeneous Borel probability
   measure on `2^ℕ` with clopen values set `V`.
2. **Akin's uniqueness theorem (`exists_homeomorph_map_eq_of_isGoodMeasure`)**: any two good
   measures on `2^ℕ` with the same clopen values set are conjugate by a homeomorphism of `2^ℕ`.
3. **Theorem 3.4 / Theorem A (`\label{thm:fraisseisgood}`,
   `isGoodMeasure_iff_maximal_and_ultrahomogeneous`)**: a full Borel probability measure on `2^ℕ`
   is maximal and ultrahomogeneous if and only if it is good.
-/

@[expose] public section

namespace Papers.arxiv_2501_17098

open CategoryTheory Filter Function MeasureTheory Topology Set
open scoped ENNReal NNReal Topology

section AkinUniqueness

private lemma exists_next_goodMeasure_iso {μ ν : ProbabilityMeasure CantorSpace}
    (hμ : IsGoodMeasure μ) (hν : IsGoodMeasure ν)
    (hVeq : clopenValuesSet μ = clopenValuesSet ν)
    (n : ℕ) (P R : ClopenPartition) (f : P.cells ≃ R.cells)
    (hiso : ∀ p : P.cells, μ (p.1 : Set CantorSpace) = ν ((f p).1 : Set CantorSpace)) :
    ∃ (P' R' : ClopenPartition) (πP : P'.Refines P) (πR : R'.Refines R)
      (_ : P'.Refines (cylinderPartition (n + 1)))
      (_ : R'.Refines (cylinderPartition (n + 1)))
      (f' : P'.cells ≃ R'.cells),
      (∀ p' : P'.cells, μ (p'.1 : Set CantorSpace) = ν ((f' p').1 : Set CantorSpace)) ∧
      (∀ p' : P'.cells, f (πP.toFun p') = πR.toFun (f' p')) := by
  classical
  have hV : IsGroupLike (clopenValuesSet μ) := isGroupLike_clopenValuesSet hμ
  let P₁ := P.sup (cylinderPartition (n + 1))
  let ρP₁ : P₁.Refines P := P.refinesLeft (cylinderPartition (n + 1))
  let ρP₂ : P₁.Refines (cylinderPartition (n + 1)) := P.refinesRight (cylinderPartition (n + 1))
  let R₁ := R.sup (cylinderPartition (n + 1))
  let ρR₁ : R₁.Refines R := R.refinesLeft (cylinderPartition (n + 1))
  let ρR₂ : R₁.Refines (cylinderPartition (n + 1)) := R.refinesRight (cylinderPartition (n + 1))
  let S₁ (p : P.cells) : Finset P₁.cells := Finset.univ.filter (fun p₁ ↦ ρP₁.toFun p₁ = p)
  let S₂ (r : R.cells) : Finset R₁.cells := Finset.univ.filter (fun r₁ ↦ ρR₁.toFun r₁ = r)
  have hS₁_pos : ∀ p, 0 < (S₁ p).card := fun p ↦ by
    obtain ⟨p₁, hp₁⟩ := ρP₁.surjective p
    exact Finset.card_pos.mpr ⟨p₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁⟩⟩
  have hS₂_pos : ∀ r, 0 < (S₂ r).card := fun r ↦ by
    obtain ⟨r₁, hr₁⟩ := ρR₁.surjective r
    exact Finset.card_pos.mpr ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₁⟩⟩
  let e₁ (p : P.cells) : Fin (S₁ p).card ≃ S₁ p := (Finset.equivFin (S₁ p)).symm
  let e₂ (r : R.cells) : Fin (S₂ r).card ≃ S₂ r := (Finset.equivFin (S₂ r)).symm
  have hposμ : ∀ p₁ : P₁.cells, 0 < ((μ (p₁.1 : Set CantorSpace) : ℝ≥0) : ℝ) := fun p₁ ↦ by
    have hne0 := hμ.1.open_pos _ p₁.1.isClopen.isOpen (P₁.nonempty_cells p₁.1 p₁.2)
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hne0
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (ENNReal.coe_ne_zero.mp hne0))
  have hposν : ∀ r₁ : R₁.cells, 0 < ((ν (r₁.1 : Set CantorSpace) : ℝ≥0) : ℝ) := fun r₁ ↦ by
    have hne0 := hν.1.open_pos _ r₁.1.isClopen.isOpen (R₁.nonempty_cells r₁.1 r₁.2)
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hne0
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (ENNReal.coe_ne_zero.mp hne0))
  have hcommon : ∀ p : P.cells,
      ∃ (m : ℕ) (_ : 0 < m) (z : Fin m → ℝ)
        (g₁ : Fin m → Fin (S₁ p).card) (g₂ : Fin m → Fin (S₂ (f p)).card),
        (∀ s, z s ∈ clopenValuesSet μ ∧ 0 < z s) ∧
        (∀ i, ((μ ((e₁ p i).1.1 : Set CantorSpace) : ℝ≥0) : ℝ) =
          ∑ s ∈ Finset.univ.filter (fun s ↦ g₁ s = i), z s) ∧
        (∀ j, ((ν ((e₂ (f p) j).1.1 : Set CantorSpace) : ℝ≥0) : ℝ) =
          ∑ s ∈ Finset.univ.filter (fun s ↦ g₂ s = j), z s) := fun p ↦ by
    refine hV.exists_common_partition (hS₁_pos p) (hS₂_pos (f p))
      (fun i ↦ ((μ ((e₁ p i).1.1 : Set CantorSpace) : ℝ≥0) : ℝ))
      (fun i ↦ ⟨apply_clopens_mem_clopenValuesSet μ _, hposμ _⟩)
      (fun j ↦ ((ν ((e₂ (f p) j).1.1 : Set CantorSpace) : ℝ≥0) : ℝ))
      (fun j ↦ ⟨hVeq ▸ apply_clopens_mem_clopenValuesSet ν _, hposν _⟩) ?_
    have hsum1 :=
      ((e₁ p).sum_comp (fun x : S₁ p ↦ ((μ (x.1.1 : Set CantorSpace) : ℝ≥0) : ℝ))).trans
        ((Finset.sum_coe_sort (S₁ p)
          (fun x : P₁.cells ↦ ((μ (x.1 : Set CantorSpace) : ℝ≥0) : ℝ))).trans
          (measure_eq_sum_fiber_refines_real μ ρP₁ p).symm)
    have hsum2 :=
      ((e₂ (f p)).sum_comp
        (fun x : S₂ (f p) ↦ ((ν (x.1.1 : Set CantorSpace) : ℝ≥0) : ℝ))).trans
        ((Finset.sum_coe_sort (S₂ (f p))
          (fun x : R₁.cells ↦ ((ν (x.1 : Set CantorSpace) : ℝ≥0) : ℝ))).trans
          (measure_eq_sum_fiber_refines_real ν ρR₁ (f p)).symm)
    rw [hsum1, hsum2, hiso p]
  choose m _ z g₁ g₂ hz_prop hg₁_sum hg₂_sum using hcommon
  obtain ⟨P', eP', πP, πP₁, hμP', hπP, -⟩ :=
    refineClopenPartitionBySubdivision hμ.2.2 P P₁ ρP₁ hposμ e₁ m z g₁ hz_prop hg₁_sum
  have hz_congr : ∀ {p₁ p₂ : P.cells} (hp : p₁ = p₂) (s₁ : Fin (m p₁)) (s₂ : Fin (m p₂)),
      s₁.1 = s₂.1 → z p₁ s₁ = z p₂ s₂ := by
    rintro _ _ rfl s₁ s₂ hv; exact congrArg (z _) (Fin.ext hv)
  have hg₂_congr : ∀ {p₁ p₂ : P.cells} (hp : p₁ = p₂) (s₁ : Fin (m p₁)) (s₂ : Fin (m p₂)),
      s₁.1 = s₂.1 → (g₂ p₁ s₁).1 = (g₂ p₂ s₂).1 := by
    rintro _ _ rfl s₁ s₂ hv; exact congrArg (fun s ↦ (g₂ _ s).1) (Fin.ext hv)
  let mR (r : R.cells) : ℕ := m (f.symm r)
  let zR (r : R.cells) (s : Fin (mR r)) : ℝ := z (f.symm r) s
  let g₂R (r : R.cells) (s : Fin (mR r)) : Fin (S₂ r).card :=
    Fin.cast (congrArg (fun x ↦ (S₂ x).card) (f.apply_symm_apply r)) (g₂ (f.symm r) s)
  have hg₂R_sum : ∀ (r : R.cells) (j : Fin (S₂ r).card),
      ((ν ((e₂ r j).1.1 : Set CantorSpace) : ℝ≥0) : ℝ) =
        ∑ s ∈ Finset.univ.filter (fun s ↦ g₂R r s = j), zR r s := fun r j ↦ by
    generalize hp : f.symm r = p; have hr : r = f p := f.symm_apply_eq.mp hp; subst hr
    rw [hg₂_sum p j]
    refine Finset.sum_bij (fun s _ ↦ Fin.cast (congrArg m (f.symm_apply_apply p).symm) s)
      ?_ (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun x : Fin (mR (f p)) ↦ x.1) h)) ?_
      (fun s _ ↦ hz_congr (f.symm_apply_apply p).symm s _ rfl)
    · intro s hs; rw [Finset.mem_filter] at hs ⊢
      refine ⟨Finset.mem_univ _, Fin.ext ?_⟩; dsimp only [g₂R, Fin.val_cast]
      exact (hg₂_congr (f.symm_apply_apply p) _ s rfl).trans (congrArg Fin.val hs.2)
    · intro s' hs'; rw [Finset.mem_filter] at hs'
      refine ⟨Fin.cast (congrArg m (f.symm_apply_apply p)) s',
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩, Fin.ext rfl⟩
      have h2 := congrArg Fin.val hs'.2; dsimp only [g₂R, Fin.val_cast] at h2
      exact (hg₂_congr (f.symm_apply_apply p).symm _ s' rfl).trans h2
  obtain ⟨R', eR', πR, πR₁, hνR', hπR, -⟩ :=
    refineClopenPartitionBySubdivision hν.2.2 R R₁ ρR₁ hposν e₂ mR zR g₂R
      (fun r s ↦ ⟨hVeq ▸ (hz_prop _ s).1, (hz_prop _ s).2⟩) hg₂R_sum
  have hsigma_p : ∀ {p₁ p₂ : P.cells} (hp : p₁ = p₂) (s₁ : Fin (m p₁)) (s₂ : Fin (m p₂)),
      s₁.1 = s₂.1 → (⟨p₁, s₁⟩ : Σ p : P.cells, Fin (m p)) = ⟨p₂, s₂⟩ := by
    rintro _ _ rfl s₁ s₂ hv; exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))
  have hsigma_r : ∀ {r₁ r₂ : R.cells} (hr : r₁ = r₂) (s₁ : Fin (mR r₁)) (s₂ : Fin (mR r₂)),
      s₁.1 = s₂.1 → (⟨r₁, s₁⟩ : Σ r : R.cells, Fin (mR r)) = ⟨r₂, s₂⟩ := by
    rintro _ _ rfl s₁ s₂ hv; exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))
  let eIdx : (Σ p : P.cells, Fin (m p)) ≃ (Σ r : R.cells, Fin (mR r)) :=
    { toFun := fun a ↦ ⟨f a.1, Fin.cast (congrArg m (f.symm_apply_apply a.1).symm) a.2⟩
      invFun := fun b ↦ ⟨f.symm b.1, b.2⟩
      left_inv := fun ⟨p, s⟩ ↦ hsigma_p (f.symm_apply_apply p) _ _ rfl
      right_inv := fun ⟨r, s⟩ ↦ hsigma_r (f.apply_symm_apply r) _ _ rfl }
  let f' : P'.cells ≃ R'.cells := eP'.trans (eIdx.trans eR'.symm)
  refine ⟨P', R', πP, πR,
    { toFun := fun c ↦ ρP₂.toFun (πP₁.toFun c)
      subset := fun c ↦ (πP₁.subset c).trans (ρP₂.subset _) },
    { toFun := fun c ↦ ρR₂.toFun (πR₁.toFun c)
      subset := fun c ↦ (πR₁.subset c).trans (ρR₂.subset _) },
    f', fun c ↦ ?_, fun c ↦ ?_⟩
  · have h1 := hμP' (eP' c); rw [eP'.symm_apply_apply] at h1
    have h2 := hνR' (eIdx (eP' c))
    change ((ν ((eR'.symm (eIdx (eP' c))).1 : Set CantorSpace) : ℝ≥0) : ℝ) = _ at h2
    apply Subtype.ext
    change ((μ (c.1 : Set CantorSpace) : ℝ≥0) : ℝ) =
      ((ν ((eR'.symm (eIdx (eP' c))).1 : Set CantorSpace) : ℝ≥0) : ℝ)
    rw [h1, h2]; exact hz_congr (f.symm_apply_apply (eP' c).1).symm _ _ rfl
  · rw [hπP c, hπR (f' c)]; dsimp only [f', Equiv.trans_apply]; rw [eR'.apply_symm_apply]; rfl

private structure IsoChainStep (μ ν : ProbabilityMeasure CantorSpace) (n : ℕ) where
  P : ClopenPartition
  R : ClopenPartition
  cP : P.Refines (cylinderPartition n)
  cR : R.Refines (cylinderPartition n)
  f : P.cells ≃ R.cells
  hiso : ∀ p : P.cells, μ (p.1 : Set CantorSpace) = ν ((f p).1 : Set CantorSpace)

theorem exists_homeomorph_extending_partialMeasureIso
    {μ ν : ProbabilityMeasure CantorSpace}
    (hμ : IsGoodMeasure μ) (hν : IsGoodMeasure ν)
    (hVeq : clopenValuesSet μ = clopenValuesSet ν)
    (P₀ R₀ : ClopenPartition) (f₀ : P₀.cells ≃ R₀.cells)
    (hiso₀ : ∀ p : P₀.cells, μ (p.1 : Set CantorSpace) = ν ((f₀ p).1 : Set CantorSpace)) :
    ∃ φ : CantorSpace ≃ₜ CantorSpace,
      mapHomeomorph φ μ = ν ∧
      ∀ p : P₀.cells,
        (φ : CantorSpace → CantorSpace) '' (p.1 : Set CantorSpace) =
          ((f₀ p).1 : Set CantorSpace) := by
  have href (Q : ClopenPartition) : Q.Refines (cylinderPartition 0) :=
    { toFun := fun _ ↦ ⟨⟨PiNat.wordCylinder [], PiNat.isClopen_wordCylinder []⟩,
        (mem_cylinderPartition_cells_iff 0 _).mpr ⟨fun i ↦ Fin.elim0 i, by simp⟩⟩
      subset := fun _ _ _ ↦ by simp }
  let step (n : ℕ) (s : IsoChainStep μ ν n) :
      Σ' (s' : IsoChainStep μ ν (n + 1)) (πP : s'.P.Refines s.P) (πR : s'.R.Refines s.R),
        ∀ p' : s'.P.cells, s.f (πP.toFun p') = πR.toFun (s'.f p') :=
    let h := exists_next_goodMeasure_iso hμ hν hVeq n s.P s.R s.f s.hiso
    ⟨⟨h.choose, h.choose_spec.choose,
        h.choose_spec.choose_spec.choose_spec.choose_spec.choose,
        h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose,
        h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose,
        h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1⟩,
      h.choose_spec.choose_spec.choose,
      h.choose_spec.choose_spec.choose_spec.choose,
      h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2⟩
  let seq : ∀ n : ℕ, IsoChainStep μ ν n :=
    Nat.rec ⟨P₀, R₀, href P₀, href R₀, f₀, hiso₀⟩ fun n prev ↦ (step n prev).1
  obtain ⟨φ, himg⟩ := exists_homeomorph_of_partitionIsoChain
    (fun n ↦ (seq n).P) (fun n ↦ (seq n).R)
    (fun n ↦ (step n (seq n)).2.1) (fun n ↦ (step n (seq n)).2.2.1)
    (fun n ↦ (seq n).cP) (fun n ↦ (seq n).cR)
    (fun n ↦ (seq n).f) (fun n ↦ (step n (seq n)).2.2.2)
  refine ⟨φ, mapHomeomorph_eq_of_partitionIsoChain (fun n ↦ (seq n).P) (fun n ↦ (seq n).R)
    (fun n ↦ (seq n).cP) (fun n ↦ (seq n).f) (fun n ↦ (seq n).hiso) φ himg,
    fun p ↦ himg 0 p⟩

/-- **Akin's Uniqueness Theorem (1999)**: Any two good Borel probability measures `μ, ν` on
`2^ℕ` with the same clopen values set `clopenValuesSet μ = clopenValuesSet ν` are conjugate by a
homeomorphism `φ : CantorSpace ≃ₜ CantorSpace` (`mapHomeomorph φ μ = ν`). -/
theorem exists_homeomorph_map_eq_of_isGoodMeasure
    {μ ν : ProbabilityMeasure CantorSpace}
    (hμ : IsGoodMeasure μ) (hν : IsGoodMeasure ν)
    (hVeq : clopenValuesSet μ = clopenValuesSet ν) :
    ∃ φ : CantorSpace ≃ₜ CantorSpace, mapHomeomorph φ μ = ν := by
  obtain ⟨φ, hmap, -⟩ := exists_homeomorph_extending_partialMeasureIso hμ hν hVeq
    trivialClopenPartition trivialClopenPartition (Equiv.refl _) fun p ↦ by
      have hp : p.1 = ⊤ := Finset.mem_singleton.mp p.2; simp [hp]
  exact ⟨φ, hmap⟩

/-- Every good Borel probability measure on `2^ℕ` is ultrahomogeneous. -/
theorem isUltrahomogeneousMeasure_of_isGoodMeasure
    {μ : ProbabilityMeasure CantorSpace} (hμ : IsGoodMeasure μ) :
    IsUltrahomogeneousMeasure μ := by
  refine ⟨hμ.1, fun P R f hiso ↦ ?_⟩
  obtain ⟨φ, hmap, himg⟩ := exists_homeomorph_extending_partialMeasureIso hμ hμ rfl P R f hiso
  have hmp : φ ∈ MeasurePreservingHomeo μ := by
    rw [mem_measurePreservingHomeo_iff]
    refine ⟨φ.continuous.measurable, ?_⟩
    have hcoe : ((mapHomeomorph φ μ : ProbabilityMeasure CantorSpace) : Measure CantorSpace) =
        (μ : Measure CantorSpace).map φ := ProbabilityMeasure.toMeasure_map μ
    rw [← hcoe, hmap]
  exact ⟨⟨φ, hmp⟩, himg⟩

end AkinUniqueness

section FraisseMain

/-- Categorical structure on `\mathcal{F}_V` (`MeasPartition V`). -/
local instance instCategoryMeasPartitionFraisse (V : Set ℝ) :
    Category.{0, 0} (MeasPartition V) where
  Hom A B := MeasPartitionHom A B
  id A := MeasPartitionHom.id A
  comp f g := MeasPartitionHom.comp g f
  id_comp _ := MeasPartitionHom.ext fun _ ↦ rfl
  comp_id _ := MeasPartitionHom.ext fun _ ↦ rfl
  assoc _ _ _ := MeasPartitionHom.ext fun _ ↦ rfl

private lemma exists_measPartition_ofFin {V : Set ℝ} {n : ℕ} (hn : 0 < n)
    (v : Fin n → ℝ) (hv : ∀ i, v i ∈ V ∧ 0 < v i) (hsum : ∑ i, v i = 1) :
    ∃ (A : MeasPartition V) (e : Fin n ≃ A.P.cells), ∀ i, A.val (e i) = v i := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨Pn, en, -⟩ := exists_clopenPartition_equiv_fintype (Fin n)
  exact ⟨{ P := Pn, val := fun c ↦ v (en.symm c), mem_V := fun c ↦ (hv _).1,
           pos := fun c ↦ (hv _).2,
           sum_eq_one := by rw [← en.sum_comp (fun c ↦ v (en.symm c))]; simpa using hsum },
    en, fun i ↦ by simp⟩

private structure FraisseStep (V : Set ℝ)
    (ch : CatChain.{0, 0} (MeasPartition V)) (k : ℕ) where
  idx : ℕ
  Q : ClopenPartition
  e : Q.cells ≃ (ch.obj idx).P.cells
  cQ : Q.Refines (cylinderPartition k)

private noncomputable def fraisseStep0 {V : Set ℝ} (hV : IsGroupLike V)
    (ch : CatChain.{0, 0} (MeasPartition V)) (hFraisse : IsFraisseChain.{0, 0} ch) :
    FraisseStep V ch 0 := by
  classical
  let h0 := hFraisse.1 (trivialMeasPartition V hV)
  let idx₀ := h0.choose
  let r₀ := h0.choose_spec.some
  have hne : Nonempty (ch.obj idx₀).P.cells := by
    obtain ⟨c, -⟩ := r₀.surjective ⟨⊤, Finset.mem_singleton_self _⟩; exact ⟨c⟩
  let hQ := exists_clopenPartition_equiv_fintype (ch.obj idx₀).P.cells
  exact
    { idx := idx₀, Q := hQ.choose, e := hQ.choose_spec.choose.symm,
      cQ := { toFun := fun _ ↦ ⟨⟨PiNat.wordCylinder [], PiNat.isClopen_wordCylinder []⟩,
                (mem_cylinderPartition_cells_iff 0 _).mpr ⟨fun i ↦ Fin.elim0 i, by simp⟩⟩
              subset := fun _ _ _ ↦ by simp } }

private noncomputable def fraisseStepSucc {V : Set ℝ} (hV : IsGroupLike V)
    (ch : CatChain.{0, 0} (MeasPartition V)) (hFraisse : IsFraisseChain.{0, 0} ch)
    (k : ℕ) (s : FraisseStep V ch k) :
    Σ' (s' : FraisseStep V ch (k + 1)) (hidx : s.idx ≤ s'.idx) (π : s'.Q.Refines s.Q),
      ∀ q : s'.Q.cells, s.e (π.toFun q) = (ch.proj hidx).toFun (s'.e q) :=
  let h := exists_next_fraisse_clopenPartition hV ch hFraisse k s.idx s.Q s.e
  ⟨⟨h.choose, h.choose_spec.choose_spec.choose,
      h.choose_spec.choose_spec.choose_spec.choose_spec.choose,
      h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose⟩,
    Nat.le_of_lt h.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec⟩

private noncomputable def fraisseSeq {V : Set ℝ} (hV : IsGroupLike V)
    (ch : CatChain.{0, 0} (MeasPartition V)) (hFraisse : IsFraisseChain.{0, 0} ch) :
    ∀ k : ℕ, FraisseStep V ch k :=
  Nat.rec (fraisseStep0 hV ch hFraisse) fun k prev ↦ (fraisseStepSucc hV ch hFraisse k prev).1

private lemma fraisseIdxLe {V : Set ℝ} (hV : IsGroupLike V)
    (ch : CatChain.{0, 0} (MeasPartition V)) (hFraisse : IsFraisseChain.{0, 0} ch) :
    ∀ {k m : ℕ}, k ≤ m → (fraisseSeq hV ch hFraisse k).idx ≤ (fraisseSeq hV ch hFraisse m).idx
  | _, 0, hkm => by obtain rfl := Nat.eq_zero_of_le_zero hkm; exact le_rfl
  | k, m + 1, hkm => by
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact le_rfl
    · exact (fraisseIdxLe hV ch hFraisse (Nat.lt_succ_iff.mp hlt)).trans
        (fraisseStepSucc hV ch hFraisse m _).2.1

private noncomputable def fraisseRefinesLe {V : Set ℝ} (hV : IsGroupLike V)
    (ch : CatChain.{0, 0} (MeasPartition V)) (hFraisse : IsFraisseChain.{0, 0} ch) :
    ∀ {k m : ℕ}, k ≤ m →
      (fraisseSeq hV ch hFraisse m).Q.Refines (fraisseSeq hV ch hFraisse k).Q
  | _, 0, hkm => by
    have hk : _ = 0 := Nat.eq_zero_of_le_zero hkm; subst hk; exact ClopenPartition.Refines.id _
  | k, m + 1, hkm =>
    if h : k = m + 1 then h ▸ ClopenPartition.Refines.id _
    else (fraisseRefinesLe hV ch hFraisse (Nat.lt_succ_iff.mp (lt_of_le_of_ne hkm h))).comp
      (fraisseStepSucc hV ch hFraisse m _).2.2.1

private lemma fraisseCompatLe {V : Set ℝ} (hV : IsGroupLike V)
    (ch : CatChain.{0, 0} (MeasPartition V)) (hFraisse : IsFraisseChain.{0, 0} ch) :
    ∀ {k m : ℕ} (hkm : k ≤ m) (q : (fraisseSeq hV ch hFraisse m).Q.cells),
      (fraisseSeq hV ch hFraisse k).e ((fraisseRefinesLe hV ch hFraisse hkm).toFun q) =
        (ch.proj (fraisseIdxLe hV ch hFraisse hkm)).toFun ((fraisseSeq hV ch hFraisse m).e q)
  | _, 0, hkm, q => by
    obtain rfl := Nat.eq_zero_of_le_zero hkm
    simp only [fraisseRefinesLe, CatChain.proj_refl]; rfl
  | k, m + 1, hkm, q => by
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · simp only [fraisseRefinesLe, ↓reduceDIte, CatChain.proj_refl]
      rfl
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
      have hne : k ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hkm')
      have hdef : (fraisseRefinesLe hV ch hFraisse hkm).toFun q =
          (fraisseRefinesLe hV ch hFraisse hkm').toFun
            ((fraisseStepSucc hV ch hFraisse m (fraisseSeq hV ch hFraisse m)).2.2.1.toFun q) := by
        simp only [fraisseRefinesLe, hne, ↓reduceDIte]
        rfl
      have hstep := (fraisseStepSucc hV ch hFraisse m (fraisseSeq hV ch hFraisse m)).2.2.2 q
      rw [hdef, fraisseCompatLe hV ch hFraisse hkm', hstep]
      exact (congrArg
        (fun f : ch.obj (fraisseSeq hV ch hFraisse (m + 1)).idx ⟶
          ch.obj (fraisseSeq hV ch hFraisse k).idx ↦
          f.toFun ((fraisseSeq hV ch hFraisse (m + 1)).e q))
        (ch.proj_trans (fraisseIdxLe hV ch hFraisse hkm')
          (fraisseStepSucc hV ch hFraisse m (fraisseSeq hV ch hFraisse m)).2.1)).symm

private lemma exists_fraisse_limit_measure {V : Set ℝ} (hV : IsGroupLike V)
    (ch : CatChain.{0, 0} (MeasPartition V)) (hFraisse : IsFraisseChain.{0, 0} ch) :
    ∃ μ : ProbabilityMeasure CantorSpace,
      ∀ (k : ℕ), 1 ≤ k → ∀ q₀ : (fraisseSeq hV ch hFraisse k).Q.cells,
        ((μ (q₀.1 : Set CantorSpace) : ℝ≥0) : ℝ) =
          (ch.obj (fraisseSeq hV ch hFraisse k).idx).val ((fraisseSeq hV ch hFraisse k).e q₀) := by
  classical
  let st := fraisseSeq hV ch hFraisse
  let x_q (k : ℕ) (q : (st k).Q.cells) : CantorSpace := ((st k).Q.nonempty_cells q.1 q.2).choose
  have hx_q_mem (k : ℕ) (q : (st k).Q.cells) : x_q k q ∈ (q.1 : Set CantorSpace) :=
    ((st k).Q.nonempty_cells q.1 q.2).choose_spec
  let w_step {k : ℕ} (s : FraisseStep V ch k) (q : s.Q.cells) : ℝ≥0 :=
    ⟨(ch.obj s.idx).val (s.e q), ((ch.obj s.idx).pos _).le⟩
  let w_q (k : ℕ) (q : (st k).Q.cells) : ℝ≥0 := w_step (st k) q
  have hw_q_sum (k : ℕ) : ∑ q : (st k).Q.cells, w_q k q = 1 :=
    NNReal.eq (by
      rw [NNReal.coe_sum]
      dsimp only [w_q, w_step]
      exact ((st k).e.sum_comp (fun c ↦ (ch.obj (st k).idx).val c)).trans
        (ch.obj (st k).idx).sum_eq_one)
  let pt (n : ℕ) (q : (st (n + 1)).Q.cells) : ∀ i : Finset.Iic n, Bool :=
    Preorder.frestrictLe n (x_q (n + 1) q)
  let P (n : ℕ) : Measure (∀ i : Finset.Iic n, Bool) :=
    ∑ q : (st (n + 1)).Q.cells, (w_q (n + 1) q : ℝ≥0∞) • Measure.dirac (pt n q)
  have hsum_meas : ∀ {n : ℕ} {α : Type} (s : Finset α)
      (m : α → Measure (∀ i : Finset.Iic n, Bool))
      (S : Set (∀ i : Finset.Iic n, Bool)), (∑ q ∈ s, m q) S = ∑ q ∈ s, m q S := by
    intro n α s m S
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hP_prob : ∀ n, IsProbabilityMeasure (P n) := fun n ↦
    ⟨by
      dsimp only [P]
      rw [hsum_meas Finset.univ]
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
      have hcast : (∑ q : (st (n + 1)).Q.cells, (w_q (n + 1) q : ℝ≥0∞)) =
          ↑(∑ q : (st (n + 1)).Q.cells, w_q (n + 1) q) := by push_cast; rfl
      rw [hcast, hw_q_sum (n + 1), ENNReal.coe_one]⟩
  have hP_coh : ∀ n : ℕ,
      (P (n + 1)).map (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ Bool) n.le_succ) = P n := by
    intro n
    let step := fraisseStepSucc hV ch hFraisse (n + 1) (st (n + 1))
    let π_step := step.2.2.1
    have hpt_proj : ∀ q' : (st (n + 2)).Q.cells,
        Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ Bool) n.le_succ (pt (n + 1) q') =
          pt n (π_step.toFun q') := fun q' ↦ funext fun (i : Finset.Iic n) ↦
      eq_on_lt_of_refines_cylinderPartition (st (n + 1)).cQ (π_step.toFun q')
        (π_step.subset q' (hx_q_mem (n + 2) q')) (hx_q_mem (n + 1) _)
        (Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2))
    have hfib_w : ∀ q : (st (n + 1)).Q.cells,
        w_step (st (n + 1)) q = ∑ q' ∈ Finset.univ.filter (fun q' ↦ π_step.toFun q' = q),
          w_step step.1 q' := by
      intro q; apply NNReal.eq
      rw [NNReal.coe_sum]
      dsimp only [w_step]
      have h1 := (ch.proj step.2.1).sum_fiber_filter_eq ((st (n + 1)).e q)
      have h2 := sum_fiber_equiv step.1.e (ch.proj step.2.1).toFun ((st (n + 1)).e q)
        (ch.obj step.1.idx).val
      have h3 : Finset.univ.filter (fun q' : step.1.Q.cells ↦
          (ch.proj step.2.1).toFun (step.1.e q') = (st (n + 1)).e q) =
          Finset.univ.filter (fun q' : step.1.Q.cells ↦ π_step.toFun q' = q) := by
        ext q'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← step.2.2.2 q']; exact (st (n + 1)).e.injective.eq_iff
      rw [h3] at h2
      exact h1.trans h2.symm
    have hmeas_f : Measurable (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ Bool) n.le_succ) := by
      fun_prop
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply hmeas_f hS]
    dsimp only [P]
    rw [hsum_meas Finset.univ, hsum_meas Finset.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hmeas_f hS),
      Measure.dirac_apply' _ hS, Set.indicator_apply, Set.mem_preimage, Pi.one_apply, hpt_proj]
    change (∑ x : step.1.Q.cells,
        (w_step step.1 x : ℝ≥0∞) * (if pt n (π_step.toFun x) ∈ S then 1 else 0)) =
      ∑ x : (st (n + 1)).Q.cells,
        (w_step (st (n + 1)) x : ℝ≥0∞) * (if pt n x ∈ S then 1 else 0)
    rw [← Finset.sum_fiberwise_of_maps_to (g := π_step.toFun) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hsum_eq : (∑ x ∈ Finset.univ.filter (fun q' ↦ π_step.toFun q' = q),
        (w_step step.1 x : ℝ≥0∞) * (if pt n (π_step.toFun x) ∈ S then 1 else 0)) =
        (∑ x ∈ Finset.univ.filter (fun q' ↦ π_step.toFun q' = q),
          (w_step step.1 x : ℝ≥0∞)) * (if pt n q ∈ S then 1 else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [(Finset.mem_filter.mp hx).2]
    have hcast : (∑ x ∈ Finset.univ.filter (fun q' ↦ π_step.toFun q' = q),
        (w_step step.1 x : ℝ≥0∞)) =
        ↑(∑ x ∈ Finset.univ.filter (fun q' ↦ π_step.toFun q' = q), w_step step.1 x) := by
      push_cast; rfl
    rw [hsum_eq, hcast, ← hfib_w q]
  obtain ⟨μ_raw, hμ_prob_inst, hμ_proj⟩ :=
    TauCeti.Measure.exists_map_frestrictLe_eq (X := fun _ : ℕ ↦ Bool) P hP_coh
  let μ : ProbabilityMeasure CantorSpace := ⟨μ_raw, hμ_prob_inst⟩
  have hμ_cyl : ∀ (n : ℕ) (c : (cylinderPartition (n + 1)).cells),
      ((μ (c.1 : Set CantorSpace) : ℝ≥0) : ℝ) =
        ∑ q ∈ Finset.univ.filter (fun q : (st (n + 1)).Q.cells ↦ (st (n + 1)).cQ.toFun q = c),
          (ch.obj (st (n + 1)).idx).val ((st (n + 1)).e q) := by
    intro n c
    obtain ⟨w_c, hcw⟩ := (mem_cylinderPartition_cells_iff (n + 1) c.1).mp c.2
    let y_c : ∀ i : Finset.Iic n, Bool :=
      fun i ↦ w_c ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩
    have hpre_c : (c.1 : Set CantorSpace) =
        (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) n) ⁻¹' ({y_c} : Set _) := by
      ext x; rw [← hcw, mem_preimage, mem_singleton_iff]
      simp only [TopologicalSpace.Clopens.coe_mk, PiNat.mem_wordCylinder_iff,
        List.length_ofFn, List.getElem_ofFn, funext_iff, Preorder.frestrictLe_apply, y_c]
      exact ⟨fun h i ↦ h i.1 (Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)),
        fun h i hi ↦ h ⟨i, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp hi)⟩⟩
    have hpt_eq : ∀ q : (st (n + 1)).Q.cells,
        pt n q = y_c ↔ (st (n + 1)).cQ.toFun q = c := by
      intro q
      have hiff : pt n q = y_c ↔ x_q (n + 1) q ∈ (c.1 : Set CantorSpace) := by
        rw [hpre_c, mem_preimage, mem_singleton_iff]
      rw [hiff]
      refine ⟨fun hxq ↦ Subtype.ext ?_, fun hc_eq ↦ hc_eq ▸ (st (n + 1)).cQ.subset q (hx_q_mem _ q)⟩
      by_contra hne
      exact Set.disjoint_left.mp
        ((cylinderPartition (n + 1)).pairwiseDisjoint ((st (n + 1)).cQ.toFun q).2 c.2 hne)
        ((st (n + 1)).cQ.subset q (hx_q_mem _ q)) hxq
    have hm_c : (μ (c.1 : Set CantorSpace) : ℝ≥0∞) = P n {y_c} := by
      rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hpre_c, ← hμ_proj n,
        Measure.map_apply (by fun_prop) (measurableSet_singleton y_c)]
      rfl
    dsimp only [P] at hm_c
    rw [hsum_meas Finset.univ] at hm_c
    simp only [smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton y_c),
      Set.indicator_apply, mem_singleton_iff, Pi.one_apply] at hm_c
    have hsum_enn : (∑ q : (st (n + 1)).Q.cells,
        (w_q (n + 1) q : ℝ≥0∞) * (if pt n q = y_c then 1 else 0)) =
        ↑(∑ q ∈ Finset.univ.filter (fun q : (st (n + 1)).Q.cells ↦ (st (n + 1)).cQ.toFun q = c),
          w_q (n + 1) q) := by
      push_cast; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : (st (n + 1)).cQ.toFun q = c
      · simp [hq, (hpt_eq q).mpr hq]
      · have hpt : pt n q ≠ y_c := fun h ↦ hq ((hpt_eq q).mp h); simp [hq, hpt]
    rw [hsum_enn, ENNReal.coe_inj] at hm_c
    have hr := congrArg NNReal.toReal hm_c; push_cast at hr; exact hr
  refine ⟨μ, fun k hk q₀ ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_cylinderPartition_refines_clopen q₀.1
  let M : ℕ := max k (max N₀ 1)
  have hkM0 : k ≤ M := le_max_left _ _
  have hN₀M0 : N₀ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h1M : 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, M = n + 1 := ⟨M - 1, (Nat.sub_add_cancel h1M).symm⟩
  have hkM : k ≤ n + 1 := hn ▸ hkM0
  have hN₀M : N₀ ≤ n + 1 := hn ▸ hN₀M0
  let Sc : Finset (cylinderPartition (n + 1)).cells :=
    Finset.univ.filter (fun c ↦ (c.1 : Set CantorSpace) ⊆ (q₀.1 : Set CantorSpace))
  have hq₀_union : (q₀.1 : Set CantorSpace) = ⋃ c ∈ Sc, (c.1 : Set CantorSpace) := by
    ext x; simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨c, hc, hxc⟩ ↦ hc hxc⟩
    obtain ⟨c, hxc, -⟩ := (cylinderPartition (n + 1)).existsUnique_mem x; refine ⟨c, ?_, hxc⟩
    rcases hN₀ ((cylinderPartition_refines_of_le hN₀M).toFun c) with hsub | hdisj
    · exact ((cylinderPartition_refines_of_le hN₀M).subset c).trans hsub
    · exact absurd hx
        (Set.disjoint_left.mp hdisj ((cylinderPartition_refines_of_le hN₀M).subset c hxc))
  have hfib_iff : ∀ q : (st (n + 1)).Q.cells,
      (st (n + 1)).cQ.toFun q ∈ Sc ↔ (fraisseRefinesLe hV ch hFraisse hkM).toFun q = q₀ := by
    intro q; simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hsub ↦ Subtype.ext ?_, fun hπ ↦ ?_⟩
    · by_contra hne
      exact Set.disjoint_left.mp
        ((st k).Q.pairwiseDisjoint ((fraisseRefinesLe hV ch hFraisse hkM).toFun q).2 q₀.2 hne)
        ((fraisseRefinesLe hV ch hFraisse hkM).subset q (hx_q_mem _ q))
        (hsub ((st (n + 1)).cQ.subset q (hx_q_mem _ q)))
    · rcases hN₀ ((cylinderPartition_refines_of_le hN₀M).toFun ((st (n + 1)).cQ.toFun q)) with
          hsub | hdisj
      · exact ((cylinderPartition_refines_of_le hN₀M).subset _).trans hsub
      · exfalso
        have h1 : x_q (n + 1) q ∈
            (((cylinderPartition_refines_of_le hN₀M).toFun ((st (n + 1)).cQ.toFun q)).1 :
              Set CantorSpace) :=
          (cylinderPartition_refines_of_le hN₀M).subset _
            ((st (n + 1)).cQ.subset q (hx_q_mem _ q))
        have h2 : x_q (n + 1) q ∈ (q₀.1 : Set CantorSpace) :=
          hπ ▸ (fraisseRefinesLe hV ch hFraisse hkM).subset q (hx_q_mem _ q)
        exact Set.disjoint_left.mp hdisj h1 h2
  rw [hq₀_union, measure_biUnion_cells_real μ Sc]; simp_rw [hμ_cyl n]
  have hsum_part : (∑ c ∈ Sc, ∑ q ∈ Finset.univ.filter
      (fun q : (st (n + 1)).Q.cells ↦ (st (n + 1)).cQ.toFun q = c),
        (ch.obj (st (n + 1)).idx).val ((st (n + 1)).e q)) =
      ∑ q ∈ Finset.univ.filter
        (fun q : (st (n + 1)).Q.cells ↦ (fraisseRefinesLe hV ch hFraisse hkM).toFun q = q₀),
        (ch.obj (st (n + 1)).idx).val ((st (n + 1)).e q) := by
    rw [← Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
      hne (h1.symm.trans h2))]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext q; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨c, hcS, hqc⟩ ↦ (hfib_iff q).mp (hqc ▸ hcS),
      fun hq ↦ ⟨(st (n + 1)).cQ.toFun q, (hfib_iff q).mpr hq, rfl⟩⟩
  rw [hsum_part, (ch.proj (fraisseIdxLe hV ch hFraisse hkM)).sum_fiber_filter_eq ((st k).e q₀),
    ← sum_fiber_equiv (st (n + 1)).e (ch.proj (fraisseIdxLe hV ch hFraisse hkM)).toFun
      ((st k).e q₀) (ch.obj (st (n + 1)).idx).val]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← fraisseCompatLe hV ch hFraisse hkM q]; exact (st k).e.injective.eq_iff.symm

private lemma hasSubsetCondition_of_Ioo {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (hIoo : ∀ A B : TopologicalSpace.Clopens CantorSpace,
      0 < ((μ (A : Set CantorSpace) : ℝ≥0) : ℝ) →
      ((μ (A : Set CantorSpace) : ℝ≥0) : ℝ) < ((μ (B : Set CantorSpace) : ℝ≥0) : ℝ) →
      ((μ (B : Set CantorSpace) : ℝ≥0) : ℝ) < 1 →
      ∃ W : TopologicalSpace.Clopens CantorSpace,
        (W : Set CantorSpace) ⊆ (B : Set CantorSpace) ∧
        μ (W : Set CantorSpace) = μ (A : Set CantorSpace)) :
    HasSubsetCondition μ := by
  intro A B hlt
  rcases eq_or_lt_of_le (NNReal.coe_nonneg (μ (A : Set CantorSpace))) with ha0 | ha_pos
  · refine ⟨⊥, empty_subset _, Subtype.ext ?_⟩
    have hbot : ((⊥ : TopologicalSpace.Clopens CantorSpace) : Set CantorSpace) = ∅ := rfl
    rw [hbot]; simp [← ha0]
  · by_cases hb1 : ((μ (B : Set CantorSpace) : ℝ≥0) : ℝ) = 1
    · have hBuniv : (B : Set CantorSpace) = Set.univ := by
        by_contra hne
        have hc_pos := hfull.open_pos _ B.isClopen.isClosed.isOpen_compl (nonempty_compl.mpr hne)
        rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hc_pos
        have hprob := prob_compl_eq_one_sub (μ := μ) B.isClopen.isClosed.measurableSet
        have hb_nn : μ (B : Set CantorSpace) = 1 := Subtype.ext hb1
        rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
          ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hb_nn, ENNReal.coe_one,
          tsub_self] at hprob
        exact hc_pos hprob
      exact ⟨A, hBuniv ▸ subset_univ _, rfl⟩
    · exact hIoo A B ha_pos hlt (lt_of_le_of_ne (by exact_mod_cast μ.apply_le_one _) hb1)

private lemma hasSubsetCondition_of_maximal_and_ultrahomogeneous
    {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (hmax : IsMaximalMeasure μ) (hult : IsUltrahomogeneousMeasure μ) :
    HasSubsetCondition μ := by
  refine hasSubsetCondition_of_Ioo hfull fun A B ha_pos hlt hb_lt1 ↦ ?_
  set a : ℝ := ((μ (A : Set CantorSpace) : ℝ≥0) : ℝ)
  set b : ℝ := ((μ (B : Set CantorSpace) : ℝ≥0) : ℝ)
  have haV : a ∈ clopenValuesSet μ := ⟨A, rfl⟩
  have hbV : b ∈ clopenValuesSet μ := ⟨B, rfl⟩
  have hbaV : b - a ∈ clopenValuesSet μ := by
    have h := hmax.2 b hbV a haV; rwa [abs_of_pos (sub_pos.mpr hlt)] at h
  have h1bV : 1 - b ∈ clopenValuesSet μ := by
    have h := hmax.2 1 (one_mem_clopenValuesSet μ) b hbV; rwa [abs_of_pos (sub_pos.mpr hb_lt1)] at h
  let v : Fin 3 → ℝ := ![a, b - a, 1 - b]
  have hv : ∀ i : Fin 3, v i ∈ clopenValuesSet μ ∧ 0 < v i := fun i ↦ by
    fin_cases i
    · exact ⟨haV, ha_pos⟩
    · exact ⟨hbaV, sub_pos.mpr hlt⟩
    · exact ⟨h1bV, sub_pos.mpr hb_lt1⟩
  obtain ⟨P, e, he⟩ := hmax.1 3 v (by omega) hv (by rw [Fin.sum_univ_three]; dsimp [v]; ring)
  let W₀ : TopologicalSpace.Clopens CantorSpace := (e 0).1
  let B₀ : TopologicalSpace.Clopens CantorSpace := (e 0).1 ⊔ (e 1).1
  have hW₀_val : ((μ (W₀ : Set CantorSpace) : ℝ≥0) : ℝ) = a := he 0
  have hB₀_val : ((μ (B₀ : Set CantorSpace) : ℝ≥0) : ℝ) = b := by
    have hdisj : Disjoint ((e 0).1 : Set CantorSpace) ((e 1).1 : Set CantorSpace) :=
      P.pairwiseDisjoint (e 0).2 (e 1).2 (Subtype.coe_ne_coe.mpr (e.injective.ne (by decide)))
    have hm := measure_union (μ := (μ : Measure CantorSpace)) hdisj
      (e 1).1.isClopen.isClosed.measurableSet
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ENNReal.coe_add, ENNReal.coe_inj] at hm
    have hm_r := congrArg NNReal.toReal hm
    rw [NNReal.coe_add, he 0, he 1] at hm_r; dsimp [v] at hm_r
    dsimp only [B₀]; rw [TopologicalSpace.Clopens.coe_sup]; linarith
  have hne_pos : ∀ {U : TopologicalSpace.Clopens CantorSpace},
      0 < ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ) → (U : Set CantorSpace).Nonempty := by
    intro U hpos; by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hpos
  have hcompl_ne : ∀ {U : TopologicalSpace.Clopens CantorSpace},
      ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ) < 1 →
        ((Uᶜ : TopologicalSpace.Clopens CantorSpace) : Set CantorSpace).Nonempty := by
    intro U hlt1; by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hprob := prob_compl_eq_one_sub (μ := μ) U.isClopen.isClosed.measurableSet
    have hce : (U : Set CantorSpace)ᶜ = ∅ := hemp
    rw [hce, measure_empty, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hprob
    have hu1 : (1 : ℝ≥0∞) - ↑(μ (U : Set CantorSpace)) = 0 := hprob.symm
    rw [tsub_eq_zero_iff_le, ← ENNReal.coe_one, ENNReal.coe_le_coe] at hu1
    have : ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ) ≥ 1 := by exact_mod_cast hu1
    linarith
  obtain ⟨RB₀, eRB₀, heRB₀⟩ := ClopenPartition.ofFin ![B₀, B₀ᶜ]
    (fun i ↦ by fin_cases i
                · exact hne_pos (hB₀_val ▸ lt_trans ha_pos hlt)
                · exact hcompl_ne (hB₀_val ▸ hb_lt1))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [disjoint_compl_right, disjoint_compl_left])
    (by ext x; simp only [mem_iUnion, mem_univ, iff_true]
        by_cases hx : x ∈ (B₀ : Set CantorSpace)
        · exact ⟨0, hx⟩
        · exact ⟨1, hx⟩)
  obtain ⟨RB, eRB, heRB⟩ := ClopenPartition.ofFin ![B, Bᶜ]
    (fun i ↦ by fin_cases i
                · exact hne_pos (lt_trans ha_pos hlt)
                · exact hcompl_ne hb_lt1)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [disjoint_compl_right, disjoint_compl_left])
    (by ext x; simp only [mem_iUnion, mem_univ, iff_true]
        by_cases hx : x ∈ (B : Set CantorSpace)
        · exact ⟨0, hx⟩
        · exact ⟨1, hx⟩)
  let fIso : RB₀.cells ≃ RB.cells := eRB₀.symm.trans eRB
  have hfIso : IsPartialMeasureIso μ RB₀ RB fIso := by
    intro c; obtain ⟨i, rfl⟩ := eRB₀.surjective c
    have hf_i : fIso (eRB₀ i) = eRB i := by simp [fIso]
    rw [hf_i]
    have h0_nn : μ (B₀ : Set CantorSpace) = μ (B : Set CantorSpace) := Subtype.ext hB₀_val
    fin_cases i <;> dsimp only
    · simp only [Fin.zero_eta]; rw [heRB₀ 0, heRB 0]; exact h0_nn
    · simp only [Fin.mk_one]; rw [heRB₀ 1, heRB 1]
      dsimp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
      rw [TopologicalSpace.Clopens.coe_compl, TopologicalSpace.Clopens.coe_compl]
      have hcB₀ := prob_compl_eq_one_sub (μ := μ) B₀.isClopen.isClosed.measurableSet
      have hcB := prob_compl_eq_one_sub (μ := μ) B.isClopen.isClosed.measurableSet
      apply ENNReal.coe_injective
      rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hcB₀, hcB,
        ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, h0_nn]
  obtain ⟨φ, hφ⟩ := hult.2 RB₀ RB fIso hfIso
  have hsymm_img : ∀ S : Set CantorSpace,
      (φ.1 : CantorSpace → CantorSpace) '' S =
        (φ.1.symm : CantorSpace → CantorSpace) ⁻¹' S := fun S ↦ by
    ext x; simp only [mem_image, mem_preimage]
    exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy,
      fun hx ↦ ⟨φ.1.symm x, hx, φ.1.apply_symm_apply x⟩⟩
  let W : TopologicalSpace.Clopens CantorSpace :=
    ⟨(φ.1 : CantorSpace → CantorSpace) '' (W₀ : Set CantorSpace), by
      rw [hsymm_img]; exact W₀.isClopen.preimage φ.1.symm.continuous⟩
  refine ⟨W, ?_, ?_⟩
  · have hB_img := hφ (eRB₀ 0)
    have hf_0 : fIso (eRB₀ 0) = eRB 0 := by simp [fIso]
    rw [hf_0, heRB₀ 0, heRB 0] at hB_img
    dsimp [Matrix.cons_val_zero] at hB_img
    rw [← hB_img]; exact image_mono (le_sup_left : W₀ ≤ B₀)
  · have hsymm_mp : MeasurePreserving φ.1.symm (μ : Measure CantorSpace)
        (μ : Measure CantorSpace) := by
      have h1 := mem_measurePreservingHomeo_iff.mp φ.2
      exact ⟨φ.1.symm.continuous.measurable, by
        calc (μ : Measure CantorSpace).map φ.1.symm
            = ((μ : Measure CantorSpace).map φ.1).map φ.1.symm := by rw [h1.map_eq]
          _ = (μ : Measure CantorSpace).map (φ.1.symm ∘ φ.1) :=
              Measure.map_map φ.1.symm.continuous.measurable φ.1.continuous.measurable
          _ = (μ : Measure CantorSpace) := by simp⟩
    have hW_meas := hsymm_mp.measure_preimage W₀.isClopen.isClosed.measurableSet.nullMeasurableSet
    have hW_set : (W : Set CantorSpace) =
        (φ.1.symm : CantorSpace → CantorSpace) ⁻¹' (W₀ : Set CantorSpace) := hsymm_img _
    rw [← hW_set, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_inj] at hW_meas
    exact Subtype.ext ((congrArg NNReal.toReal hW_meas).trans hW₀_val)

/-- **Proposition 3.3** (`\label{prop:fraissemeasure}`): For every group-like set `V ⊆ [0, 1]`,
there exists a full, maximal, ultrahomogeneous Borel probability measure `μ` on `2^ℕ` whose
clopen values set equals `V`. -/
theorem exists_maximal_ultrahomogeneous_measure {V : Set ℝ} (hV : IsGroupLike V) :
    ∃ μ : ProbabilityMeasure CantorSpace,
      Measure.IsOpenPosMeasure (μ : Measure CantorSpace) ∧
      clopenValuesSet μ = V ∧
      IsMaximalMeasure μ ∧
      IsUltrahomogeneousMeasure μ := by
  classical
  have : Countable (MeasPartition V) := countable_measPartition hV
  have : Nonempty (MeasPartition V) := ⟨trivialMeasPartition V hV⟩
  have : ∀ X Y : MeasPartition V, Countable (X ⟶ Y) := fun X Y ↦ countable_measPartitionHom X Y
  obtain ⟨ch, hFraisse⟩ := exists_isFraisseChain
    (fun E₁ E₂ ↦ let ⟨G, p₁, p₂, _⟩ := directed_measPartition hV E₁ E₂; ⟨G, ⟨p₁⟩, ⟨p₂⟩⟩)
    (fun {E₀ E₁ E₂} f₁ f₂ ↦ amalgamation_measPartition hV E₁ E₂ E₀ f₁ f₂)
  obtain ⟨μ, hμ_cell⟩ := exists_fraisse_limit_measure hV ch hFraisse
  let st := fraisseSeq hV ch hFraisse
  have hidx_ge : ∀ m : ℕ, m ≤ (st m).idx :=
    Nat.rec (Nat.zero_le _) fun m ih ↦ Nat.succ_le_of_lt (lt_of_le_of_lt ih
      (exists_next_fraisse_clopenPartition hV ch hFraisse m
        (st m).idx (st m).Q (st m).e).choose_spec.choose)
  have hclopen_decomp : ∀ U : TopologicalSpace.Clopens CantorSpace,
      ∃ (k : ℕ) (hk : 1 ≤ k) (S : Finset (st k).Q.cells),
        (U : Set CantorSpace) = ⋃ q ∈ S, (q.1 : Set CantorSpace) := by
    intro U; obtain ⟨N₀, hN₀⟩ := exists_cylinderPartition_refines_clopen U
    refine ⟨max N₀ 1, le_max_right N₀ 1,
      Finset.univ.filter (fun q ↦ (q.1 : Set CantorSpace) ⊆ (U : Set CantorSpace)), ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨q, hq, hxq⟩ ↦ hq hxq⟩
    obtain ⟨q, hxq, -⟩ := (st (max N₀ 1)).Q.existsUnique_mem x; refine ⟨q, ?_, hxq⟩
    let ρ := cylinderPartition_refines_of_le (le_max_left N₀ 1)
    rcases hN₀ (ρ.toFun ((st (max N₀ 1)).cQ.toFun q)) with hsub | hdisj
    · exact ((st (max N₀ 1)).cQ.subset q).trans ((ρ.subset _).trans hsub)
    · exact absurd hx (Set.disjoint_left.mp hdisj (ρ.subset _ ((st (max N₀ 1)).cQ.subset q hxq)))
  have hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace) := by
    refine ⟨fun U hUo ⟨x, hxU⟩ ↦ ?_⟩
    have hnhds : U ∈ 𝓝 x := hUo.mem_nhds hxU; rw [nhds_pi] at hnhds
    obtain ⟨I, hI, t, ht_mem, ht_sub⟩ := Filter.mem_pi.mp hnhds
    let n : ℕ := hI.toFinset.sup id + 1
    let c : (cylinderPartition n).cells :=
      ⟨⟨PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ x i), PiNat.isClopen_wordCylinder _⟩,
        (mem_cylinderPartition_cells_iff n _).mpr ⟨fun i : Fin n ↦ x i, rfl⟩⟩
    have hc_sub : (c.1 : Set CantorSpace) ⊆ U := by
      intro z hz; refine ht_sub fun i hi ↦ ?_
      rw [TopologicalSpace.Clopens.coe_mk, PiNat.mem_wordCylinder_iff] at hz
      have hin : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) (hI.mem_toFinset.mpr hi))
      have hzi := hz i (by rw [List.length_ofFn]; exact hin)
      simp only [List.getElem_ofFn] at hzi; rw [hzi]; exact mem_of_mem_nhds (ht_mem i)
    obtain ⟨q, hq⟩ := (st n).cQ.surjective c
    have hq_pos : 0 < ((μ (q.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
      rw [hμ_cell n (Nat.succ_pos _) q]; exact (ch.obj (st n).idx).pos _
    intro hU0
    have hle := measure_mono (μ := (μ : Measure CantorSpace))
      (((st n).cQ.subset q).trans (hq ▸ hc_sub))
    rw [hU0, nonpos_iff_eq_zero, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ENNReal.coe_eq_zero] at hle
    simp [hle] at hq_pos
  have hmax_part : ∀ (n : ℕ) (v : Fin n → ℝ), 0 < n → (∀ i, v i ∈ V ∧ 0 < v i) →
      (∑ i, v i = 1) →
      ∃ (P_res : ClopenPartition) (e_res : Fin n ≃ P_res.cells),
        ∀ i, ((μ (e_res i).1 : ℝ≥0) : ℝ) = v i := by
    intro n v hn hv hsum
    obtain ⟨A, en, hen⟩ := exists_measPartition_ofFin (V := V) hn v hv hsum
    obtain ⟨j, ⟨rA⟩⟩ := hFraisse.1 A
    let k : ℕ := max j 1
    have hjk : j ≤ (st k).idx := (hidx_ge j).trans (fraisseIdxLe hV ch hFraisse (le_max_left j 1))
    let p : ch.obj (st k).idx ⟶ A := ch.proj hjk ≫ rA
    let S_i (i : Fin n) : Finset (st k).Q.cells :=
      Finset.univ.filter (fun q ↦ p.toFun ((st k).e q) = en i)
    let part (i : Fin n) : TopologicalSpace.Clopens CantorSpace := (S_i i).sup fun q ↦ q.1
    have hpart_set (i : Fin n) :
        (part i : Set CantorSpace) = ⋃ q ∈ S_i i, (q.1 : Set CantorSpace) :=
      finset_sup_coe_eq_iUnion (S_i i) fun q ↦ q.1
    have hpart_ne (i : Fin n) : (part i : Set CantorSpace).Nonempty := by
      obtain ⟨c, hc⟩ := p.surjective (en i)
      obtain ⟨x, hxq⟩ := (st k).Q.nonempty_cells ((st k).e.symm c).1 ((st k).e.symm c).2
      refine ⟨x, ?_⟩; rw [hpart_set i]
      exact mem_iUnion₂.mpr ⟨(st k).e.symm c,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hc]⟩, hxq⟩
    have hpart_disj : Pairwise (Disjoint on fun i ↦ (part i : Set CantorSpace)) := by
      intro i₁ i₂ hne; dsimp only [onFun]
      rw [hpart_set i₁, hpart_set i₂, Set.disjoint_iUnion_left]; intro q₁
      rw [Set.disjoint_iUnion_left]; intro hq₁; rw [Set.disjoint_iUnion_right]; intro q₂
      rw [Set.disjoint_iUnion_right]; intro hq₂
      have hqne : q₁ ≠ q₂ := fun h ↦ hne (en.injective
        ((Finset.mem_filter.mp hq₁).2.symm.trans (h ▸ (Finset.mem_filter.mp hq₂).2)))
      exact (st k).Q.pairwiseDisjoint q₁.2 q₂.2 (Subtype.coe_ne_coe.mpr hqne)
    have hpart_union : (⋃ i, (part i : Set CantorSpace)) = Set.univ := by
      ext x; simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨q, hxq, -⟩ := (st k).Q.existsUnique_mem x
      refine ⟨en.symm (p.toFun ((st k).e q)), ?_⟩; rw [hpart_set _]
      exact mem_iUnion₂.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (en.apply_symm_apply _).symm⟩, hxq⟩
    obtain ⟨P_res, e_res, he_res⟩ := ClopenPartition.ofFin part hpart_ne hpart_disj hpart_union
    refine ⟨P_res, e_res, fun i ↦ ?_⟩
    rw [he_res i, hpart_set i, measure_biUnion_cells_real μ (S_i i)]
    simp_rw [hμ_cell k (le_max_right j 1)]
    rw [sum_fiber_equiv (st k).e p.toFun (en i) (ch.obj (st k).idx).val,
      ← p.sum_fiber_filter_eq (en i), hen i]
  have hV_eq : clopenValuesSet μ = V := by
    ext r; simp only [clopenValuesSet_def, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨U, rfl⟩
      obtain ⟨k, hk, Sq, hU_union⟩ := hclopen_decomp U
      rw [hU_union, measure_biUnion_cells_real μ Sq]; simp_rw [hμ_cell k hk]
      clear hU_union
      have hsum_le : (∑ q ∈ Sq, (ch.obj (st k).idx).val ((st k).e q)) ≤ 1 :=
        (Finset.sum_le_univ_sum_of_nonneg fun q ↦ ((ch.obj (st k).idx).pos _).le).trans_eq
          (((st k).e.sum_comp (fun c ↦ (ch.obj (st k).idx).val c)).trans
            (ch.obj (st k).idx).sum_eq_one)
      induction Sq using Finset.induction_on with
      | empty => simp [hV.zero_mem]
      | @insert q S hqS ih =>
        rw [Finset.sum_insert hqS] at hsum_le ⊢
        exact hV.add_mem_of_le_one ((ch.obj (st k).idx).mem_V _)
          (ih (by linarith [((ch.obj (st k).idx).pos ((st k).e q)).le])) hsum_le
    · intro hrV
      rcases eq_or_lt_of_le (hV.nonneg hrV) with rfl | hr_pos
      · exact ⟨⊥, by simp⟩
      · rcases eq_or_lt_of_le (hV.le_one hrV) with rfl | hr_lt1
        · exact ⟨⊤, by simp⟩
        · obtain ⟨P2, e2, he2⟩ := hmax_part 2 ![r, 1 - r] (by omega)
            (fun i ↦ by fin_cases i <;> simp [hrV, hr_pos, hV.one_sub_mem hrV, sub_pos.mpr hr_lt1])
            (by simp [Fin.sum_univ_two])
          exact ⟨(e2 0).1, he2 0⟩
  have hmax : IsMaximalMeasure μ :=
    ⟨fun n v hn hv hsum ↦ hmax_part n v hn (hV_eq ▸ hv) hsum, fun v hv w hw ↦ by
      rw [hV_eq] at hv hw ⊢
      rcases le_total w v with hwv | hvw
      · rw [abs_of_nonneg (sub_nonneg.mpr hwv)]; exact hV.sub_mem_of_le hw hv hwv
      · rw [abs_of_nonpos (sub_nonpos.mpr hvw), neg_sub]; exact hV.sub_mem_of_le hv hw hvw⟩
  have hsub : HasSubsetCondition μ := by
    refine hasSubsetCondition_of_Ioo hfull fun A B ha_pos hlt _ ↦ ?_
    set a : ℝ := ((μ (A : Set CantorSpace) : ℝ≥0) : ℝ)
    set b : ℝ := ((μ (B : Set CantorSpace) : ℝ≥0) : ℝ)
    have haV : a ∈ V := hV_eq ▸ (⟨A, rfl⟩ : a ∈ clopenValuesSet μ)
    have hbV : b ∈ V := hV_eq ▸ (⟨B, rfl⟩ : b ∈ clopenValuesSet μ)
    obtain ⟨k, hk, SB, hB_union⟩ := hclopen_decomp B
    have hb_sum : (∑ q ∈ SB, (ch.obj (st k).idx).val ((st k).e q)) = b := by
      have hb1 := measure_biUnion_cells_real μ SB
      rw [← hB_union] at hb1; simp_rw [hμ_cell k hk] at hb1; exact hb1.symm
    let TB : Finset (ch.obj (st k).idx).P.cells := SB.image (st k).e
    have hTB_sum : (∑ c ∈ TB, (ch.obj (st k).idx).val c) = b := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ (st k).e.injective h)]; exact hb_sum
    have hTB_pos : 0 < TB.card := by
      rw [Finset.card_pos]; by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hTB_sum; linarith
    let eTB : Fin TB.card ≃ TB := (Finset.equivFin TB).symm
    obtain ⟨m, hm_pos, z, g₀, g₁, hz_prop, hg₀_sum, hg₁_sum⟩ :=
      hV.exists_common_partition hTB_pos (by omega : 0 < 2)
        (fun i ↦ (ch.obj (st k).idx).val (eTB i).1)
        (fun i ↦ ⟨(ch.obj (st k).idx).mem_V _, (ch.obj (st k).idx).pos _⟩)
        ![a, b - a]
        (fun j ↦ by fin_cases j <;> simp [haV, ha_pos, hV.sub_mem_of_le haV hbV hlt.le,
          sub_pos.mpr hlt])
        (by rw [Fin.sum_univ_two, eTB.sum_comp (fun x : TB ↦ (ch.obj (st k).idx).val x.1),
              Finset.sum_coe_sort TB]; dsimp; linarith)
    let fibCard (c : (ch.obj (st k).idx).P.cells) : ℕ :=
      if hc : c ∈ TB then
        (Finset.univ.filter (fun s : Fin m ↦ g₀ s = eTB.symm ⟨c, hc⟩)).card
      else 1
    have hfibCard_pos : ∀ c, 1 ≤ fibCard c := fun c ↦ by
      dsimp only [fibCard]; split_ifs with hc
      · rw [Nat.one_le_iff_ne_zero, ne_eq, Finset.card_eq_zero]; intro hemp
        have h1 := hg₀_sum (eTB.symm ⟨c, hc⟩)
        rw [hemp, Finset.sum_empty, eTB.apply_symm_apply] at h1
        linarith [(ch.obj (st k).idx).pos c]
      · exact le_rfl
    let ι := Σ c : (ch.obj (st k).idx).P.cells, Fin (fibCard c)
    have : Nonempty ι := by
      obtain ⟨c₀, -⟩ := (ch.obj (st k).idx).P.existsUnique_mem (fun _ ↦ false)
      exact ⟨⟨c₀, ⟨0, hfibCard_pos c₀⟩⟩⟩
    obtain ⟨PL, eL_symm, -⟩ := exists_clopenPartition_equiv_fintype ι
    let eL : PL.cells ≃ ι := eL_symm.symm
    let eFib (c : (ch.obj (st k).idx).P.cells) (hc : c ∈ TB) :
        Fin (fibCard c) ≃
          { s : Fin m // s ∈ Finset.univ.filter (fun s : Fin m ↦ g₀ s = eTB.symm ⟨c, hc⟩) } :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, Fintype.card_coe]; dsimp only [fibCard]
        split_ifs
        rfl)
    let valL (x : ι) : ℝ :=
      if hc : x.1 ∈ TB then z (eFib x.1 hc x.2).1 else (ch.obj (st k).idx).val x.1
    have hcell_sum : ∀ c : (ch.obj (st k).idx).P.cells,
        (∑ j : Fin (fibCard c), valL ⟨c, j⟩) = (ch.obj (st k).idx).val c := fun c ↦ by
      dsimp only [valL]; split_ifs with hc
      · rw [(eFib c hc).sum_comp (fun s ↦ z s.1),
          Finset.sum_coe_sort (Finset.univ.filter (fun s : Fin m ↦ g₀ s = eTB.symm ⟨c, hc⟩)) z]
        have h1 := hg₀_sum (eTB.symm ⟨c, hc⟩); rw [eTB.apply_symm_apply] at h1; exact h1.symm
      · have hfc : fibCard c = 1 := dite_eq_right_iff.mpr fun h ↦ absurd h hc
        rw [Finset.sum_eq_single ⟨0, hfc ▸ zero_lt_one⟩
          (fun j _ hne ↦ absurd (Fin.ext (by omega)) hne) (fun h ↦ absurd (Finset.mem_univ _) h)]
    let L : MeasPartition V :=
      { P := PL, val := fun l ↦ valL (eL l),
        mem_V := fun l ↦ by
          dsimp only [valL]; split_ifs with hc
          · exact (hz_prop _).1
          · exact (ch.obj _).mem_V _
        pos := fun l ↦ by
          dsimp only [valL]; split_ifs with hc
          · exact (hz_prop _).2
          · exact (ch.obj _).pos _
        sum_eq_one := by
          change (∑ l : PL.cells, valL (eL l)) = 1
          rw [eL.sum_comp valL, Fintype.sum_sigma]; simp_rw [hcell_sum]
          exact (ch.obj (st k).idx).sum_eq_one }
    let π_L : MeasPartitionHom L (ch.obj (st k).idx) :=
      { toFun := fun l ↦ (eL l).1
        surjective := fun c ↦ ⟨eL.symm ⟨c, ⟨0, hfibCard_pos c⟩⟩, by simp [eL]⟩
        sum_fiber_eq := fun c ↦ by
          have h1 : (∑ x : ι, if x.1 = c then valL x else 0) = (ch.obj (st k).idx).val c := by
            rw [Fintype.sum_sigma,
              Finset.sum_eq_single c
                (fun c' _ hne ↦ Finset.sum_eq_zero fun j _ ↦
                  ite_eq_right_iff.mpr fun h ↦ absurd h hne)
                (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp only [↓reduceIte, hcell_sum]
          refine h1.symm.trans
            ((eL.sum_comp (fun x : ι ↦ if x.1 = c then valL x else 0)).symm.trans ?_)
          dsimp only [L]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs <;> rfl }
    obtain ⟨j, hij, r, hr_comm⟩ := hFraisse.2 (st k).idx L π_L
    let m_step : ℕ := max k j
    have hk_m : k ≤ m_step := le_max_left k j
    have hj_m : j ≤ (st m_step).idx :=
      (hidx_ge j).trans (fraisseIdxLe hV ch hFraisse (le_max_right k j))
    let p : ch.obj (st m_step).idx ⟶ L := ch.proj hj_m ≫ r
    have hp_comm : p ≫ π_L = ch.proj (fraisseIdxLe hV ch hFraisse hk_m) := by
      dsimp only [p]; rw [Category.assoc, hr_comm]; exact (ch.proj_trans hij hj_m).symm
    let TA : Finset L.P.cells := Finset.univ.filter fun l : L.P.cells ↦
      ∃ hc : (eL l).1 ∈ TB, g₁ (eFib (eL l).1 hc (eL l).2).1 = 0
    let SW : Finset (st m_step).Q.cells :=
      Finset.univ.filter (fun q ↦ p.toFun ((st m_step).e q) ∈ TA)
    let W : TopologicalSpace.Clopens CantorSpace := SW.sup fun q ↦ q.1
    have hW_set : (W : Set CantorSpace) = ⋃ q ∈ SW, (q.1 : Set CantorSpace) :=
      finset_sup_coe_eq_iUnion SW fun q ↦ q.1
    refine ⟨W, ?_, Subtype.ext ?_⟩
    · intro x hxW; rw [hW_set, mem_iUnion₂] at hxW; obtain ⟨q, hqW, hxq⟩ := hxW
      obtain ⟨hcTB, -⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hqW).2).2
      have hπ_eq : π_L.toFun (p.toFun ((st m_step).e q)) =
          (st k).e ((fraisseRefinesLe hV ch hFraisse hk_m).toFun q) :=
        (congrArg (fun f : ch.obj (st m_step).idx ⟶ ch.obj (st k).idx ↦
          f.toFun ((st m_step).e q)) hp_comm).trans (fraisseCompatLe hV ch hFraisse hk_m q).symm
      change π_L.toFun (p.toFun ((st m_step).e q)) ∈ TB at hcTB
      rw [hπ_eq] at hcTB
      obtain ⟨q', hq'SB, hq'_eq⟩ := Finset.mem_image.mp hcTB
      rw [hB_union]
      exact mem_iUnion₂.mpr ⟨q', hq'SB,
        (st k).e.injective hq'_eq ▸ (fraisseRefinesLe hV ch hFraisse hk_m).subset q hxq⟩
    · change ((μ (W : Set CantorSpace) : ℝ≥0) : ℝ) = a
      rw [hW_set, measure_biUnion_cells_real μ SW]; simp_rw [hμ_cell m_step (le_trans hk hk_m)]
      have hsum_SW : (∑ q ∈ SW, (ch.obj (st m_step).idx).val ((st m_step).e q)) =
          ∑ l ∈ TA, L.val l := by
        have hSW_eq : SW = TA.biUnion (fun l ↦ Finset.univ.filter
            (fun q : (st m_step).Q.cells ↦ p.toFun ((st m_step).e q) = l)) := by
          ext q; simp only [SW, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ ⟨p.toFun ((st m_step).e q), h, rfl⟩, fun ⟨l, hl, hql⟩ ↦ hql ▸ hl⟩
        rw [hSW_eq, Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
          hne (h1.symm.trans h2))]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [sum_fiber_equiv (st m_step).e p.toFun l (ch.obj (st m_step).idx).val,
          ← p.sum_fiber_filter_eq l]
      have hsum_TA : (∑ l ∈ TA, L.val l) = a := by
        have ha0 : ![a, b - a] 0 = a := rfl
        rw [← ha0, hg₁_sum 0]
        refine Finset.sum_bij
          (fun l hl ↦ (eFib (eL l).1 (Finset.mem_filter.mp hl).2.1 (eL l).2).1)
          (fun l hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.2⟩)
          (fun l₁ hl₁ l₂ hl₂ h ↦ by
            have hc1 := (Finset.mem_filter.mp hl₁).2.1
            have hc2 := (Finset.mem_filter.mp hl₂).2.1
            have hg1 := (Finset.mem_filter.mp (eFib (eL l₁).1 hc1 (eL l₁).2).2).2
            have hg2 := (Finset.mem_filter.mp (eFib (eL l₂).1 hc2 (eL l₂).2).2).2
            rw [h] at hg1
            have hc_eq : (eL l₁).1 = (eL l₂).1 :=
              congrArg Subtype.val (eTB.symm.injective (hg1.symm.trans hg2))
            apply eL.injective
            have hfib_congr : ∀ {x₁ x₂ : ι} (hx1 : x₁.1 ∈ TB) (hx2 : x₂.1 ∈ TB),
                x₁.1 = x₂.1 → (eFib x₁.1 hx1 x₁.2).1 = (eFib x₂.1 hx2 x₂.2).1 → x₁ = x₂ := by
              rintro ⟨c₁, j₁⟩ ⟨c₂, j₂⟩ hx1 hx2 rfl hf
              have hj : j₁ = j₂ := (eFib c₁ hx1).injective (Subtype.ext hf)
              subst hj; rfl
            exact hfib_congr hc1 hc2 hc_eq h)
          (fun s hs ↦ by
            have hs0 : g₁ s = 0 := (Finset.mem_filter.mp hs).2
            let c : (ch.obj (st k).idx).P.cells := (eTB (g₀ s)).1
            have hcTB : c ∈ TB := (eTB (g₀ s)).2
            have hs_fib : s ∈ Finset.univ.filter (fun s' : Fin m ↦ g₀ s' = eTB.symm ⟨c, hcTB⟩) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have heq : (⟨c, hcTB⟩ : TB) = eTB (g₀ s) := Subtype.ext rfl
                rw [heq, eTB.symm_apply_apply]⟩
            let j := (eFib c hcTB).symm ⟨s, hs_fib⟩
            let l := eL.symm ⟨c, j⟩
            have hl_eq : eL l = ⟨c, j⟩ := eL.apply_symm_apply _
            have hfib_val : (eFib (eL l).1 (hl_eq ▸ hcTB) (eL l).2).1 = s := by
              have hcongr : ∀ {c₁ c₂ : (ch.obj (st k).idx).P.cells} (hc1 : c₁ ∈ TB)
                  (hc2 : c₂ ∈ TB) (hcc : c₁ = c₂) (j₁ : Fin (fibCard c₁))
                  (j₂ : Fin (fibCard c₂)),
                  j₁.1 = j₂.1 → (eFib c₁ hc1 j₁).1 = (eFib c₂ hc2 j₂).1 := by
                rintro _ _ hc1 hc2 rfl j₁ j₂ hv
                exact congrArg Subtype.val (congrArg (eFib _ hc1) (Fin.ext hv))
              have hj_val : (eL l).2.1 = j.1 := by rw [hl_eq]
              exact (hcongr _ hcTB (congrArg Sigma.fst hl_eq) (eL l).2 j hj_val).trans
                (congrArg Subtype.val ((eFib c hcTB).apply_symm_apply ⟨s, hs_fib⟩))
            refine ⟨l,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hl_eq ▸ hcTB, hfib_val.symm ▸ hs0⟩⟩,
              hfib_val⟩)
          (fun l hl ↦ by
            have hc1 : (eL l).1 ∈ TB := (Finset.mem_filter.mp hl).2.1
            dsimp only [L, valL]
            split_ifs
            rfl)
      exact hsum_SW.trans hsum_TA
  have hgood : IsGoodMeasure μ :=
    isGoodMeasure_of_isOpenPosMeasure_and_hasSubsetCondition hfull hsub
  exact ⟨μ, hfull, hV_eq, hmax, isUltrahomogeneousMeasure_of_isGoodMeasure hgood⟩

/-- **Theorem 3.4 / Theorem A** (`\label{thm:fraisseisgood}`): A full Borel probability measure `μ`
on `2^ℕ` is maximal and ultrahomogeneous if and only if it is good. -/
theorem isGoodMeasure_iff_maximal_and_ultrahomogeneous
    {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace)) :
    (IsMaximalMeasure μ ∧ IsUltrahomogeneousMeasure μ) ↔ IsGoodMeasure μ := by
  refine ⟨fun ⟨hmax, hult⟩ ↦ ?_, fun hgood ↦ ?_⟩
  · exact isGoodMeasure_of_isOpenPosMeasure_and_hasSubsetCondition hfull
      (hasSubsetCondition_of_maximal_and_ultrahomogeneous hfull hmax hult)
  · obtain ⟨ν, hfull_ν, hV_ν, hmax_ν, hult_ν⟩ :=
      exists_maximal_ultrahomogeneous_measure (isGroupLike_clopenValuesSet hgood)
    have hgood_ν : IsGoodMeasure ν :=
      isGoodMeasure_of_isOpenPosMeasure_and_hasSubsetCondition hfull_ν
        (hasSubsetCondition_of_maximal_and_ultrahomogeneous hfull_ν hmax_ν hult_ν)
    obtain ⟨φ, hmap⟩ := exists_homeomorph_map_eq_of_isGoodMeasure hgood_ν hgood hV_ν
    rw [← hmap]
    exact ⟨isMaximalMeasure_mapHomeomorph φ hmax_ν,
      isUltrahomogeneousMeasure_mapHomeomorph φ hult_ν⟩

end FraisseMain

end Papers.arxiv_2501_17098
