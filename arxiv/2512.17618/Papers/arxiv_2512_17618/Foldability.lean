module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Baskov, "Isomorphic Loday functors of
   non-homeomorphic spaces", arXiv:2512.17618 (v1), https://arxiv.org/abs/2512.17618. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17618.Ensembles
public import PaperLib.Topology.Metrizable.Submetrizable
public import Mathlib.Topology.UnitInterval

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Order.ProjIcc

/-!
# Coherence, Foldability Criteria, and Loday Compatibility

This module formalizes $r$-coherence of ensembles, restrictions $A|_T$ to finite subsets
$T \subseteq X$, Baskov's foldability criteria (`foldabilityCriteria_forward`,
`foldabilityCriteria_converse_nonempty`, `foldabilityCriteria_iff`) for completely Hausdorff
spaces, and the commutation formula `(1)` between `Ensemble.inducedMap` and `nonUnitalLodayMap`
(Baskov, *Isomorphic Loday functors of non-homeomorphic spaces*, Section 2).

## Main definitions

- `Papers.«arxiv-2512.17618».Ensemble.IsCoherent`: $r$-coherence ($A^{(r)} = 0$).
- `Papers.«arxiv-2512.17618».Ensemble.restrict`: restriction $A|_T \in \langle Y^T \rangle$ to a
  finite subset $T \subseteq X$.

## Main statements

- `Papers.«arxiv-2512.17618».isFunctionallyHausdorff_iff_unitInterval`: equivalence of functional
  Hausdorff separation with separation by continuous maps into `[0, 1]`.
- `Papers.«arxiv-2512.17618».foldabilityCriteria_forward`,
  `Papers.«arxiv-2512.17618».foldabilityCriteria_converse_nonempty`,
  `Papers.«arxiv-2512.17618».foldabilityCriteria_iff`: foldability criteria characterizing
  $r$-coherence via finite restrictions.
- `Papers.«arxiv-2512.17618».inducedMap_comp_nonUnitalLodayMap`: naturality of
  `Ensemble.inducedMap` with respect to `nonUnitalLodayMap` (equation `(1)`).

Verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17618

open scoped TensorProduct

section CoherenceAndFoldability

/-- An ensemble `A : Ensemble X Y` is `r`-coherent if its induced map `A.inducedMap r` is `0`. -/
def Ensemble.IsCoherent {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (r : ℕ) (A : Ensemble X Y) : Prop :=
  A.inducedMap r = 0

/-- An ensemble `A` is `r`-coherent if and only if `A.inducedMap r = 0`. -/
@[simp, grind =]
lemma Ensemble.isCoherent_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (r : ℕ) (A : Ensemble X Y) : A.IsCoherent r ↔ A.inducedMap r = 0 :=
  Iff.rfl

/-- The zero ensemble is `r`-coherent. -/
lemma Ensemble.IsCoherent.zero (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    (r : ℕ) : (0 : Ensemble X Y).IsCoherent r := by
  simp

/-- Sum of two `r`-coherent ensembles is `r`-coherent. -/
lemma Ensemble.IsCoherent.add {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {r : ℕ} {A B : Ensemble X Y} (hA : A.IsCoherent r) (hB : B.IsCoherent r) :
    (A + B).IsCoherent r := by
  simp only [Ensemble.isCoherent_iff] at hA hB ⊢
  simp [hA, hB]

/-- Difference of two `r`-coherent ensembles is `r`-coherent. -/
lemma Ensemble.IsCoherent.sub {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {r : ℕ} {A B : Ensemble X Y} (hA : A.IsCoherent r) (hB : B.IsCoherent r) :
    (A - B).IsCoherent r := by
  simp only [Ensemble.isCoherent_iff] at hA hB ⊢
  simp [hA, hB]

/-- Scalar multiple of an `r`-coherent ensemble is `r`-coherent. -/
lemma Ensemble.IsCoherent.smul {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {r : ℕ} (c : ℂ) {A : Ensemble X Y} (hA : A.IsCoherent r) :
    (c • A).IsCoherent r := by
  simp only [Ensemble.isCoherent_iff] at hA ⊢
  simp [hA]

/-- Left composition preserves `r`-coherence. -/
lemma Ensemble.IsCoherent.comp_left {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {r : ℕ} (P : Ensemble Y Z) {Q : Ensemble X Y}
    (hQ : Q.IsCoherent r) : (P.comp Q).IsCoherent r := by
  simp only [Ensemble.isCoherent_iff] at hQ ⊢
  rw [Ensemble.inducedMap_comp, hQ, LinearMap.zero_comp]

/-- Right composition preserves `r`-coherence. -/
lemma Ensemble.IsCoherent.comp_right {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {r : ℕ} {P : Ensemble Y Z} (Q : Ensemble X Y)
    (hP : P.IsCoherent r) : (P.comp Q).IsCoherent r := by
  simp only [Ensemble.isCoherent_iff] at hP ⊢
  rw [Ensemble.inducedMap_comp, hP, LinearMap.comp_zero]

/-- A topological space `Y` is functionally Hausdorff if and only if distinct points can be
separated by continuous maps `Y → unitInterval` taking values `0` and `1`. -/
lemma isFunctionallyHausdorff_iff_unitInterval (Y : Type*) [TopologicalSpace Y] :
    TopologicalSpace.IsFunctionallyHausdorff Y ↔
      ∀ ⦃y₁ y₂ : Y⦄, y₁ ≠ y₂ → ∃ f : C(Y, unitInterval), f y₁ = 0 ∧ f y₂ = 1 := by
  rw [TopologicalSpace.isFunctionallyHausdorff_iff]
  constructor
  · intro hY y₁ y₂ hne
    rcases hY hne with ⟨f, hf⟩
    have hdenom : f y₂ - f y₁ ≠ 0 := sub_ne_zero.2 hf.symm
    let g : Y → ℝ := fun y ↦ (f y - f y₁) / (f y₂ - f y₁)
    have hg_cont : Continuous g := (f.continuous.sub continuous_const).div_const _
    refine ⟨⟨fun y ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (g y), continuous_projIcc.comp hg_cont⟩,
      ?_, ?_⟩
    · have hg0 : g y₁ = 0 := by simp [g]
      exact Subtype.ext <| by simp [hg0]
    · have hg1 : g y₂ = 1 := div_self hdenom
      exact Subtype.ext <| by simp [hg1]
  · intro h y₁ y₂ hne
    rcases h hne with ⟨f, h0, h1⟩
    refine ⟨⟨fun y ↦ (f y : ℝ), continuous_subtype_val.comp f.continuous⟩, ?_⟩
    simp [h0, h1]

/-- Restriction of an ensemble `A : Ensemble X Y` to a finite subset `T : Finset X`, defined by
pushing forward along map restriction `a ↦ (fun t : ↥T ↦ a t.1)`. -/
noncomputable def Ensemble.restrict {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (T : Finset X) (A : Ensemble X Y) : (↥T → Y) →₀ ℂ :=
  Finsupp.mapDomain (fun a : C(X, Y) ↦ fun t : ↥T ↦ a t.1) A

/-- Definitional characterization of `Ensemble.restrict`. -/
lemma Ensemble.restrict_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (T : Finset X) (A : Ensemble X Y) :
    A.restrict T = Finsupp.mapDomain (fun a : C(X, Y) ↦ fun t : ↥T ↦ a t.1) A := by rfl

/-- Restriction of the zero ensemble is zero. -/
@[simp]
lemma Ensemble.restrict_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (T : Finset X) : (0 : Ensemble X Y).restrict T = 0 := by
  simp [Ensemble.restrict_def]

/-- Restriction commutes with addition of ensembles. -/
@[simp]
lemma Ensemble.restrict_add {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (T : Finset X) (A B : Ensemble X Y) :
    (A + B).restrict T = A.restrict T + B.restrict T := by
  simp [Ensemble.restrict_def, Finsupp.mapDomain_add]

/-- Restriction commutes with subtraction of ensembles. -/
@[simp]
lemma Ensemble.restrict_sub {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (T : Finset X) (A B : Ensemble X Y) :
    (A - B).restrict T = A.restrict T - B.restrict T :=
  eq_sub_iff_add_eq.2 <| by rw [← Ensemble.restrict_add, sub_add_cancel]

/-- Restriction commutes with scalar multiplication. -/
@[simp]
lemma Ensemble.restrict_smul {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (T : Finset X) (c : ℂ) (A : Ensemble X Y) :
    (c • A).restrict T = c • A.restrict T := by
  simp [Ensemble.restrict_def, Finsupp.mapDomain_smul]

/-- Restriction of a single-term ensemble `Finsupp.single a u`. -/
@[simp]
lemma Ensemble.restrict_single {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (T : Finset X) (a : C(X, Y)) (u : ℂ) :
    Ensemble.restrict T (Finsupp.single a u) = Finsupp.single (fun t : ↥T ↦ a t.1) u := by
  simp [Ensemble.restrict_def]

/-- Restriction of an embedded map `Ensemble.ofMap a`. -/
@[simp]
lemma Ensemble.restrict_ofMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (T : Finset X) (a : C(X, Y)) :
    (Ensemble.ofMap a).restrict T = Finsupp.single (fun t : ↥T ↦ a t.1) 1 := by
  simp [Ensemble.ofMap_def]

/-- Restriction distributes over finite sums of ensembles. -/
lemma Ensemble.restrict_sum {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (T : Finset X) (s : Finset ι) (A : ι → Ensemble X Y) :
    (∑ i ∈ s, A i).restrict T = ∑ i ∈ s, (A i).restrict T := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => simp [ih]

/-- If `A.restrict T = 0` and `S ⊆ T`, then `A.restrict S = 0`. -/
lemma Ensemble.restrict_eq_zero_of_subset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S T : Finset X} (hST : S ⊆ T) {A : Ensemble X Y} (hA : A.restrict T = 0) :
    A.restrict S = 0 := by
  have hcomp :
      A.restrict S =
        Finsupp.mapDomain (fun (ψ : ↥T → Y) (s : ↥S) ↦ ψ ⟨s.1, hST s.2⟩) (A.restrict T) := by
    rw [Ensemble.restrict_def, Ensemble.restrict_def, ← Finsupp.mapDomain_comp]
    rfl
  rw [hcomp, hA, Finsupp.mapDomain_zero]

/-- If `Q.restrict T = 0`, then `(P.comp Q).restrict T = 0` for any `P : Ensemble Y Z`. -/
lemma restrict_comp_eq_zero_of_restrict_eq_zero {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {T : Finset X} (P : Ensemble Y Z)
    {Q : Ensemble X Y} (hQ : Q.restrict T = 0) :
    (P.comp Q).restrict T = 0 := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
  | single b v =>
      have hformula : ∀ Q' : Ensemble X Y,
          (Ensemble.comp (Finsupp.single b v) Q').restrict T =
            v • Finsupp.mapDomain (fun (ψ : ↥T → Y) (t : ↥T) ↦ b (ψ t)) (Q'.restrict T) := by
        intro Q'
        induction Q' using Finsupp.induction_linear with
        | zero => simp
        | add Q₁ Q₂ h₁ h₂ =>
            rw [Ensemble.comp_add, Ensemble.restrict_add, Ensemble.restrict_add,
              Finsupp.mapDomain_add, smul_add, h₁, h₂]
        | single a u =>
            simp only [Ensemble.comp_single, Ensemble.restrict_single, Finsupp.mapDomain_single,
              Finsupp.smul_single, smul_eq_mul]
            rfl
      rw [hformula Q, hQ, Finsupp.mapDomain_zero, smul_zero]

/-- If `p : C(X, X)` fixes every point of `T`, then
`(Ensemble.id X - Ensemble.ofMap p).restrict T = 0`. -/
lemma restrict_id_sub_ofMap_eq_zero_of_disjoint {X : Type*} [TopologicalSpace X]
    {T : Finset X} {p : C(X, X)} (hp : ∀ x ∈ T, p x = x) :
    (Ensemble.id X - Ensemble.ofMap p).restrict T = 0 := by
  have heq : (fun t : ↥T ↦ p t.1) = fun t : ↥T ↦ t.1 := by
    funext t
    exact hp t.1 t.2
  rw [Ensemble.restrict_sub, Ensemble.id_def, Ensemble.restrict_single,
    Ensemble.restrict_ofMap]
  simp only [ContinuousMap.id_apply]
  rw [heq, sub_self]

/-- Forward direction of Baskov's foldability criterion (`lem:FoldabilityCriteria`): if
`A.restrict T = 0` for all `T : Finset X` with `T.card ≤ r`, then `A` is `r`-coherent. -/
theorem foldabilityCriteria_forward {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {r : ℕ} {A : Ensemble X Y} (h : ∀ T : Finset X, T.card ≤ r → A.restrict T = 0) :
    A.IsCoherent r := by
  classical
  rw [Ensemble.isCoherent_iff]
  apply LinearMap.ext
  intro t
  apply evalPiTensorProduct_injective X r
  rw [LinearMap.zero_apply, map_zero]
  ext x
  rw [Pi.zero_apply, evalPiTensorProduct_inducedMap]
  let T : Finset X := Finset.univ.image x
  have hT_card : T.card ≤ r := by
    calc
      T.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := Finset.card_fin r
  have hres : A.restrict T = 0 := h T hT_card
  let x' : Fin r → ↥T := fun j ↦ ⟨x j, Finset.mem_image_of_mem x (Finset.mem_univ j)⟩
  have hsum_eq :
      ∑ a ∈ A.support, A a * evalPiTensorProduct Y r t (fun j ↦ a (x j)) =
        (A.restrict T).sum
          fun (ψ : ↥T → Y) v ↦ v * evalPiTensorProduct Y r t (fun j ↦ ψ (x' j)) := by
    rw [Ensemble.restrict_def, Finsupp.sum_mapDomain_index]
    · rfl
    · intro _; ring
    · intro _ _ _; ring
  rw [hsum_eq, hres, Finsupp.sum_zero_index]

/-- Converse direction of Baskov's foldability criterion (`lem:FoldabilityCriteria`) for nonempty
finite subsets `T`: when `Y` is functionally Hausdorff, `r`-coherence implies `A.restrict T = 0`
for all nonempty `T : Finset X` with `T.card ≤ r`. -/
theorem foldabilityCriteria_converse_nonempty {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hY : TopologicalSpace.IsFunctionallyHausdorff Y) {r : ℕ}
    {A : Ensemble X Y} (hA : A.IsCoherent r) {T : Finset X} (hT : T.Nonempty)
    (hcard : T.card ≤ r) : A.restrict T = 0 := by
  classical
  ext φ
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hmem : φ ∈ (A.restrict T).support
  swap
  · exact Finsupp.notMem_support_iff.1 hmem
  have hT_pos : 0 < T.card := hT.card_pos
  have hr_pos : 0 < r := hT_pos.trans_le hcard
  let e : ↥T ≃ Fin T.card := T.equivFin
  let x : Fin r → ↥T := fun j ↦ e.symm ⟨min j.1 (T.card - 1), by omega⟩
  have hx_surj : Function.Surjective x := by
    intro t
    have hlt : (e t).1 < r := (e t).2.trans_le hcard
    refine ⟨⟨(e t).1, hlt⟩, ?_⟩
    have hmin : min (e t).1 (T.card - 1) = (e t).1 := Nat.min_eq_left (Nat.le_pred_of_lt (e t).2)
    simp only [x]
    exact (Equiv.symm_apply_eq e).2 (Fin.ext hmin)
  let S : Fin r → Finset Y := fun j ↦ (A.restrict T).support.image fun ψ ↦ ψ (x j)
  have hsep :
      ∀ j : Fin r, ∃ f : C(Y, ℂ),
        f (φ (x j)) = 1 ∧ ∀ y ∈ S j, y ≠ φ (x j) → f y = 0 := by
    intro j
    have hfh := (isFunctionallyHausdorff_iff_unitInterval Y).1 hY
    choose g hg0 hg1 using fun (y : Y) (hy : y ≠ φ (x j)) ↦ hfh hy
    let factor : ∀ y ∈ (S j).erase (φ (x j)), C(Y, ℂ) := fun y hy ↦
      ⟨fun z ↦ ((g y (Finset.mem_erase.1 hy).1 z : ℝ) : ℂ),
        Complex.continuous_ofReal.comp
          (continuous_subtype_val.comp (g y (Finset.mem_erase.1 hy).1).continuous)⟩
    refine ⟨∏ y ∈ ((S j).erase (φ (x j))).attach, factor y.1 y.2, ?_, ?_⟩
    · simp only [ContinuousMap.prod_apply, factor]
      refine Finset.prod_eq_one fun y _ ↦ ?_
      simp [hg1 y.1 (Finset.mem_erase.1 y.2).1]
    · intro y hyS hyne
      simp only [ContinuousMap.prod_apply, factor]
      have hy_erase : y ∈ (S j).erase (φ (x j)) := Finset.mem_erase.2 ⟨hyne, hyS⟩
      refine Finset.prod_eq_zero (Finset.mem_attach _ ⟨y, hy_erase⟩) ?_
      simp [hg0 y hyne]
  choose f hf1 hf0 using hsep
  have heval_zero :
      evalPiTensorProduct X r (A.inducedMap r (PiTensorProduct.tprod ℂ f)) (fun j ↦ (x j).1) =
        0 := by
    rw [(Ensemble.isCoherent_iff r A).1 hA, LinearMap.zero_apply, map_zero, Pi.zero_apply]
  have heval_sum :
      evalPiTensorProduct X r (A.inducedMap r (PiTensorProduct.tprod ℂ f)) (fun j ↦ (x j).1) =
        ∑ ψ ∈ (A.restrict T).support, (A.restrict T) ψ * ∏ j : Fin r, f j (ψ (x j)) := by
    rw [evalPiTensorProduct_inducedMap]
    have hsum_eq :
        ∑ a ∈ A.support,
            A a * evalPiTensorProduct Y r (PiTensorProduct.tprod ℂ f) (fun j ↦ a (x j).1) =
          (A.restrict T).sum fun ψ v ↦ v * ∏ j : Fin r, f j (ψ (x j)) := by
      rw [Ensemble.restrict_def, Finsupp.sum_mapDomain_index]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [evalPiTensorProduct_tprod]
      · intro _; ring
      · intro _ _ _; ring
    exact hsum_eq
  rw [heval_sum] at heval_zero
  have hsingle :
      ∑ ψ ∈ (A.restrict T).support, (A.restrict T) ψ * ∏ j : Fin r, f j (ψ (x j)) =
        (A.restrict T) φ * ∏ j : Fin r, f j (φ (x j)) := by
    refine Finset.sum_eq_single φ (fun ψ hψ hne ↦ ?_) (fun hnot ↦ False.elim (hnot hmem))
    have hdiff : ∃ j : Fin r, ψ (x j) ≠ φ (x j) := by
      by_contra hall
      push Not at hall
      apply hne
      funext t
      obtain ⟨j, rfl⟩ := hx_surj t
      exact hall j
    rcases hdiff with ⟨j, hj⟩
    have hprod_zero : ∏ k : Fin r, f k (ψ (x k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hf0 j (ψ (x j)) (Finset.mem_image_of_mem _ hψ) hj)
    simp [hprod_zero]
  rw [hsingle] at heval_zero
  have hprod1 : ∏ j : Fin r, f j (φ (x j)) = 1 :=
    Finset.prod_eq_one fun j _ ↦ hf1 j
  simpa [hprod1] using heval_zero

/-- Full characterization of `r`-coherence (`lem:FoldabilityCriteria`) when `Y` is functionally
Hausdorff and `X` is nonempty: `A` is `r`-coherent if and only if `A.restrict T = 0` for all
`T : Finset X` with `T.card ≤ r`. -/
theorem foldabilityCriteria_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hY : TopologicalSpace.IsFunctionallyHausdorff Y) [Nonempty X] {r : ℕ} (A : Ensemble X Y) :
    A.IsCoherent r ↔ ∀ T : Finset X, T.card ≤ r → A.restrict T = 0 := by
  constructor
  · intro hA T hcard
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rcases r with _ | k
      · have hzero :=
          congrFun
            (congrArg (evalPiTensorProduct X 0)
              (LinearMap.congr_fun ((Ensemble.isCoherent_iff 0 A).1 hA)
                (PiTensorProduct.tprod ℂ Fin.elim0)))
            Fin.elim0
        rw [LinearMap.zero_apply, map_zero, Pi.zero_apply, evalPiTensorProduct_inducedMap] at hzero
        simp only [evalPiTensorProduct_tprod, Finset.univ_eq_empty, Finset.prod_empty,
          mul_one] at hzero
        refine Finsupp.ext fun ψ ↦ ?_
        rw [Finsupp.coe_zero, Pi.zero_apply]
        have hsub : Subsingleton (↥(∅ : Finset X) → Y) :=
          ⟨fun _ _ ↦ funext fun t ↦ False.elim (Finset.notMem_empty t.1 t.2)⟩
        have hval : (A.restrict ∅) ψ = ∑ a ∈ A.support, A a := by
          have h1 :
              (A.restrict ∅) ψ =
                (A.restrict ∅).sum fun (_ : ↥(∅ : Finset X) → Y) v ↦ v := by
            rw [Finsupp.sum]
            by_cases hsupp : ψ ∈ (A.restrict ∅).support
            · refine (Finset.sum_eq_single ψ
                  (fun _ _ hne ↦ False.elim (hne (Subsingleton.elim _ _)))
                  (fun hnot ↦ False.elim (hnot hsupp))).symm
            · rw [Finsupp.notMem_support_iff.1 hsupp]
              refine (Finset.sum_eq_zero fun ψ' hψ' ↦ ?_).symm
              exact False.elim (hsupp (Subsingleton.elim ψ' ψ ▸ hψ'))
          rw [h1, Ensemble.restrict_def,
            Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
          rfl
        simpa [hval] using hzero
      · obtain ⟨x₀⟩ := ‹Nonempty X›
        have hres_single : A.restrict {x₀} = 0 :=
          foldabilityCriteria_converse_nonempty hY hA (Finset.singleton_nonempty x₀) (by simp)
        exact Ensemble.restrict_eq_zero_of_subset (Finset.empty_subset {x₀}) hres_single
    · exact foldabilityCriteria_converse_nonempty hY hA hT hcard
  · exact foldabilityCriteria_forward

end CoherenceAndFoldability

section LodayCompatibility

/-- Formula `(1)` (`eq:1`): for any ensemble `A : Ensemble X Y` and surjection
`σ : A₀ ⟶ B₀` in `SurjectionCat`, `A.inducedMap` commutes with `nonUnitalLodayMap`. -/
theorem inducedMap_comp_nonUnitalLodayMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Ensemble X Y) {A₀ B₀ : SurjectionCat} (σ : A₀ ⟶ B₀) :
    (A.inducedMap (B₀.down + 1)).comp (nonUnitalLodayMap ℂ C(Y, ℂ) σ) =
      (nonUnitalLodayMap ℂ C(X, ℂ) σ).comp (A.inducedMap (A₀.down + 1)) := by
  induction A using Finsupp.induction_linear with
  | zero => simp
  | add A₁ A₂ h₁ h₂ => simp [LinearMap.add_comp, LinearMap.comp_add, h₁, h₂]
  | single a u =>
      apply PiTensorProduct.ext
      ext f
      dsimp only [LinearMap.compMultilinearMap_apply, MultilinearMap.coe_mk,
        LinearMap.comp_apply, LinearMap.smul_apply]
      simp only [nonUnitalLodayMap_tprod, Ensemble.inducedMap_single, LinearMap.smul_apply,
        PiTensorProduct.map_tprod, ContinuousLinearMap.coe_coe, ContinuousMap.compCLM_apply,
        map_smul]
      congr 2
      funext j
      calc
        (nonUnitalLodayFiberProd σ f j).comp a
          = (lodayFiberProd σ.down.1 f j).comp a := by
              rw [nonUnitalLodayFiberProd_eq_lodayFiberProd]
        _ = ContinuousMap.compRightAlgHom ℂ ℂ a
              (∏ i ∈ Finset.univ.filter fun i ↦ σ.down.1 i = j, f i) := by
              rw [lodayFiberProd_def]
              rfl
        _ = ∏ i ∈ Finset.univ.filter fun i ↦ σ.down.1 i = j, (f i).comp a := by
              rw [map_prod]
              rfl
        _ = nonUnitalLodayFiberProd σ (fun i ↦ (f i).comp a) j := by
              rw [nonUnitalLodayFiberProd_eq_lodayFiberProd, lodayFiberProd_def]

end LodayCompatibility

end Papers.arxiv_2512_17618
