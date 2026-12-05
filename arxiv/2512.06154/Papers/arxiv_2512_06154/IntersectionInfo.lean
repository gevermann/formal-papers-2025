module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barproda Halder, Pasan Dissanayake,
   Sanghamitra Dutta, "Learning Invariant Graph Representations Through Redundant Information",
   arXiv:2512.06154 (v1), https://arxiv.org/abs/2512.06154v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06154.PID
public import PaperLib.InformationTheory.MutualInformation.PartialInformation.CommonInfo

/-!
# Intersection Information Lower Bound and Non-Vacuity Witnesses

Fiberwise product coupling $Q^* \in \Delta_P$, shared-feature and Griffith–Koch intersection
information ($I_\cap$) lower bounds on BROJA redundant information, equivalence with deterministic
set-intersection redundancy, and `Bool` benchmark witnesses (`arXiv:2512.06154v1`).

## Main declarations

- `fiberProductWeight`, `fiberProductCoupling`, `fiberProductCoupling_mem_brojaMarginalSet`,
  `condMutualInfoRVReal_fiberProductCoupling_le`,
  `toReal_mutualInfoRV_comp_le_brojaRedundantInfo`:
  fiberwise product coupling $Q^* \in \Delta_P$ and $I(Y; f_A(A)) \le \mathrm{Red}(Y : A, B)$.
- `intersectionInfo`, `intersectionInfoRV`, `intersectionInfo_nonneg`,
  `le_intersectionInfo_of_ae_eq`, `intersectionInfo_le_brojaRedundantInfo`,
  `intersectionInfoRV_le_brojaRedundantInfoRV`,
  `intersectionInfoCanonical`, `intersectionInfoCanonicalRV`, `intersectionInfoCanonical_nonneg`,
  `le_intersectionInfoCanonical_of_ae_eq`, `intersectionInfo_le_intersectionInfoCanonical`,
  `intersectionInfoCanonical_le_brojaRedundantInfo`,
  `intersectionInfoCanonical_eq_intersectionInfo_fin`,
  `intersectionInfoCanonical_eq_setIntersectionRed`,
  `le_intersectionInfoCanonicalRV_of_ae_eq`, `intersectionInfoRV_le_intersectionInfoCanonicalRV`,
  `intersectionInfoCanonicalRV_le_brojaRedundantInfoRV`:
  Griffith–Koch intersection information (Def. 2 / Eq. (12), `\label{def:griffithRed}` and
  Eq. (13)), canonical codomain-independent formulation, equivalence with
  `InformationTheory.setIntersectionRed`, and
  $\mathrm{Red}_\cap(Y : A, B) \le \mathrm{Red}_P(Y : A, B)$.
- `exists_bool_pure_redundancy_witness`, `exists_bool_pure_unique_witness`:
  concrete `Bool` witnesses separating redundant and unique information.

## Source correspondence

In `main.tex`:
- Prop. 1 / Eq. (9): proved in `Papers.arxiv_2512_06154.PID`
  (`prop1_pid_nonneg_decomposition`, `prop1_pid_nonneg_decomposition_rv`).
- Def. 2 / Eq. (12) and Eq. (13):
  `intersectionInfo`, `intersectionInfoRV`, `intersectionInfo_le_brojaRedundantInfo`,
  `intersectionInfoRV_le_brojaRedundantInfoRV`, `intersectionInfoCanonical`,
  `intersectionInfoCanonicalRV`, `intersectionInfoCanonical_le_brojaRedundantInfo`,
  `intersectionInfoCanonicalRV_le_brojaRedundantInfoRV`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2512_06154

private lemma instIsProb_jointLaw {Ω Y A B : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace B] {y : Ω → Y} {a : Ω → A} {b : Ω → B}
    {P : Measure Ω} [IsProbabilityMeasure P] (hy : AEMeasurable y P)
    (ha : AEMeasurable a P) (hb : AEMeasurable b P) : IsProbabilityMeasure (jointLaw y a b P) := by
  have _ := hy.prodMk (ha.prodMk hb); rw [jointLaw_def]; infer_instance

section FiberProductCoupling
section FiberDefs
variable {Y A B U : Type*} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]

/-- Point mass weight of the fiberwise conditional product coupling $Q^* \in \Delta_P$ along
feature maps $f_A : A \to U$ and $f_B : B \to U$. -/
def fiberProductWeight (P : Measure (Y × A × B)) (fA : A → U) (fB : B → U) [MeasurableSpace U]
    (z : Y × A × B) : ℝ := by
  classical
  exact if fA z.2.1 = fB z.2.2 then
    (P.map projYA).real {(z.1, z.2.1)} * (P.map projYB).real {(z.1, z.2.2)} /
      (P.map fun w ↦ (w.1, fA w.2.1)).real {(z.1, fA z.2.1)}
  else 0
/-- Definitional unfolding of `fiberProductWeight`. -/
lemma fiberProductWeight_def (P : Measure (Y × A × B)) (fA : A → U) (fB : B → U)
    [MeasurableSpace U] (z : Y × A × B) :
    fiberProductWeight P fA fB z = by
      classical
      exact if fA z.2.1 = fB z.2.2 then
        (P.map projYA).real {(z.1, z.2.1)} * (P.map projYB).real {(z.1, z.2.2)} /
          (P.map fun w ↦ (w.1, fA w.2.1)).real {(z.1, fA z.2.1)}
      else 0 := rfl
/-- Every point mass weight of `fiberProductWeight` is nonnegative. -/
theorem fiberProductWeight_nonneg (P : Measure (Y × A × B)) (fA : A → U) (fB : B → U)
    [MeasurableSpace U] (z : Y × A × B) : 0 ≤ fiberProductWeight P fA fB z := by
  classical
  rw [fiberProductWeight_def]; split_ifs
  · exact div_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg
  · exact le_rfl

/-- Fiberwise product coupling measure $Q^* = \sum_{z \in Y \times A \times B} q^*(z) \delta_z$
on $Y \times A \times B$ associated with feature maps $f_A : A \to U$ and $f_B : B \to U$. -/
def fiberProductCoupling [Fintype Y] [Fintype A] [Fintype B]
    (P : Measure (Y × A × B)) (fA : A → U) (fB : B → U) [MeasurableSpace U] :
    Measure (Y × A × B) :=
  ∑ z : Y × A × B, ENNReal.ofReal (fiberProductWeight P fA fB z) • Measure.dirac z
/-- Definitional unfolding of `fiberProductCoupling`. -/
lemma fiberProductCoupling_def [Fintype Y] [Fintype A] [Fintype B]
    (P : Measure (Y × A × B)) (fA : A → U) (fB : B → U) [MeasurableSpace U] :
    fiberProductCoupling P fA fB =
      ∑ z : Y × A × B, ENNReal.ofReal (fiberProductWeight P fA fB z) • Measure.dirac z := rfl
/-- Singleton evaluation of `fiberProductCoupling` in `ℝ≥0∞`. -/
@[simp] lemma fiberProductCoupling_singleton [Fintype Y] [Fintype A] [Fintype B]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (P : Measure (Y × A × B)) (fA : A → U) (fB : B → U) [MeasurableSpace U] (z : Y × A × B) :
    fiberProductCoupling P fA fB {z} = ENNReal.ofReal (fiberProductWeight P fA fB z) := by
  classical
  rw [fiberProductCoupling_def, ← Measure.sum_fintype,
    Measure.sum_apply _ (measurableSet_singleton z), tsum_fintype, Finset.sum_eq_single z
      (fun z' _ hz' ↦ by simp [Measure.dirac_apply' z' (measurableSet_singleton z), hz'])
      (fun hz ↦ absurd (Finset.mem_univ z) hz)]
  simp [Measure.dirac_apply' z (measurableSet_singleton z)]
/-- `fiberProductCoupling P fA fB` is always a finite measure. -/
instance isFiniteMeasure_fiberProductCoupling [Fintype Y] [Fintype A] [Fintype B]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (P : Measure (Y × A × B)) (fA : A → U) (fB : B → U) [MeasurableSpace U] :
    IsFiniteMeasure (fiberProductCoupling P fA fB) := by
  refine ⟨?_⟩; rw [measure_eq_sum_singleton]
  exact ENNReal.sum_lt_top.2 fun z _ ↦ by simp [fiberProductCoupling_singleton]
/-- Real singleton evaluation of `fiberProductCoupling P fA fB`. -/
@[simp, grind =] lemma fiberProductCoupling_real_singleton [Fintype Y] [Fintype A] [Fintype B]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (P : Measure (Y × A × B)) (fA : A → U) (fB : B → U) [MeasurableSpace U] (z : Y × A × B) :
    (fiberProductCoupling P fA fB).real {z} = fiberProductWeight P fA fB z := by
  rw [Measure.real, fiberProductCoupling_singleton,
    ENNReal.toReal_ofReal (fiberProductWeight_nonneg P fA fB z)]
end FiberDefs

section FiberProofs
private lemma map_proj_comp_real_singleton {Ω Y X U : Type*} [MeasurableSpace Ω] [Finite Y]
    [Fintype X] [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace U] [MeasurableSingletonClass U]
    (P : Measure Ω) [IsFiniteMeasure P] {π : Ω → Y × X} (hπ : Measurable π)
    (f : X → U) (y : Y) (u : U) :
    (P.map fun w ↦ ((π w).1, f (π w).2)).real {(y, u)} =
      ∑ x : X, by classical exact if f x = u then (P.map π).real {(y, x)} else 0 := by
  classical
  let _ := Fintype.ofFinite Y
  have hcomp : (fun w : Ω ↦ ((π w).1, f (π w).2)) = (fun p : Y × X ↦ (p.1, f p.2)) ∘ π := rfl
  rw [hcomp, ← Measure.map_map Measurable.of_discrete hπ,
    map_real_singleton_eq_sum (P.map π) Measurable.of_discrete (y, u), Fintype.sum_prod_type,
    Finset.sum_eq_single y (fun y' _ hy' ↦ Finset.sum_eq_zero fun x _ ↦ by simp [hy'])
      (fun hy ↦ absurd (Finset.mem_univ y) hy)]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hfx : f x = u <;> simp [hfx]

private lemma proj_real_le_map_comp {Ω Y X U : Type*} [Finite Y] [Finite X] [MeasurableSpace Ω]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace U] [MeasurableSingletonClass U]
    (P : Measure Ω) [IsFiniteMeasure P] {π : Ω → Y × X} (hπ : Measurable π)
    (f : X → U) (y : Y) (x : X) :
    (P.map π).real {(y, x)} ≤ (P.map fun w ↦ ((π w).1, f (π w).2)).real {(y, f x)} := by
  classical
  let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite X
  rw [map_proj_comp_real_singleton P hπ f y (f x)]
  simpa using Finset.single_le_sum (f := fun x' : X ↦ if f x' = f x then
    (P.map π).real {(y, x')} else 0) (fun x' _ ↦ by split_ifs <;> simp [measureReal_nonneg])
    (Finset.mem_univ x)

private lemma sum_fiberProductWeight_over_B {Y A B U : Type*} [Finite Y] [Finite A] [Fintype B]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSingletonClass U] (P : Measure (Y × A × B))
    [IsFiniteMeasure P] (fA : A → U) (fB : B → U)
    (hmargin : P.map (fun z ↦ (z.1, fA z.2.1)) = P.map (fun z ↦ (z.1, fB z.2.2)))
    (y : Y) (a : A) :
    ∑ b : B, fiberProductWeight P fA fB (y, a, b) = (P.map projYA).real {(y, a)} := by
  classical
  let _ := Fintype.ofFinite Y
  have hterm : ∀ b : B, fiberProductWeight P fA fB (y, a, b) = ((P.map projYA).real {(y, a)} /
      (P.map fun w ↦ (w.1, fA w.2.1)).real {(y, fA a)}) *
      (if fB b = fA a then (P.map projYB).real {(y, b)} else 0) := fun b ↦ by
    rw [fiberProductWeight_def]; by_cases hfb : fB b = fA a
    · simp only [hfb, ↓reduceIte]; ring
    · simp only [Ne.symm hfb, hfb, ↓reduceIte, mul_zero]
  simp_rw [hterm, ← Finset.mul_sum]; rw [← map_proj_comp_real_singleton P measurable_projYB]
  change (_ / _) * (P.map fun w ↦ (w.1, fB w.2.2)).real {(y, fA a)} = _; rw [← hmargin]
  by_cases hden : (P.map fun w ↦ (w.1, fA w.2.1)).real {(y, fA a)} = 0
  · have hnum : (P.map projYA).real {(y, a)} = 0 := le_antisymm
      ((proj_real_le_map_comp P measurable_projYA fA y a).trans_eq hden) measureReal_nonneg
    simp [hden, hnum]
  · exact div_mul_cancel₀ _ hden

private lemma sum_fiberProductWeight_over_A {Y A B U : Type*} [Finite Y] [Fintype A] [Finite B]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSingletonClass U] (P : Measure (Y × A × B))
    [IsFiniteMeasure P] (fA : A → U) (fB : B → U)
    (hmargin : P.map (fun z ↦ (z.1, fA z.2.1)) = P.map (fun z ↦ (z.1, fB z.2.2)))
    (y : Y) (b : B) :
    ∑ a : A, fiberProductWeight P fA fB (y, a, b) = (P.map projYB).real {(y, b)} := by
  classical
  let _ := Fintype.ofFinite Y
  have hterm : ∀ a : A, fiberProductWeight P fA fB (y, a, b) = ((P.map projYB).real {(y, b)} /
      (P.map fun w ↦ (w.1, fA w.2.1)).real {(y, fB b)}) *
      (if fA a = fB b then (P.map projYA).real {(y, a)} else 0) := fun a ↦ by
    rw [fiberProductWeight_def]; by_cases hfa : fA a = fB b
    · simp only [hfa, ↓reduceIte]; ring
    · simp only [hfa, ↓reduceIte, mul_zero]
  simp_rw [hterm, ← Finset.mul_sum]; rw [← map_proj_comp_real_singleton P measurable_projYA]
  change (_ / _) * (P.map fun w ↦ (w.1, fA w.2.1)).real {(y, fB b)} = _
  by_cases hden : (P.map fun w ↦ (w.1, fA w.2.1)).real {(y, fB b)} = 0
  · have hden' : (P.map fun w ↦ (w.1, fB w.2.2)).real {(y, fB b)} = 0 := by rwa [← hmargin]
    have hnum : (P.map projYB).real {(y, b)} = 0 := le_antisymm
      ((proj_real_le_map_comp P measurable_projYB fB y b).trans_eq hden') measureReal_nonneg
    simp [hden, hnum]
  · exact div_mul_cancel₀ _ hden

/-- Whenever $(Y, f_A(A))$ and $(Y, f_B(B))$ have the same joint distribution under $P$, the
fiberwise product coupling `fiberProductCoupling P fA fB` belongs to $\Delta_P$. -/
theorem fiberProductCoupling_mem_brojaMarginalSet {Y A B U : Type*} [Fintype Y] [Fintype A]
    [Fintype B] [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSingletonClass U] (P : Measure (Y × A × B))
    [IsProbabilityMeasure P] (fA : A → U) (fB : B → U)
    (hmargin : P.map (fun z ↦ (z.1, fA z.2.1)) = P.map (fun z ↦ (z.1, fB z.2.2))) :
    fiberProductCoupling P fA fB ∈ brojaMarginalSet P := by
  classical
  set Q := fiberProductCoupling P fA fB
  have hYA : Q.map projYA = P.map projYA := measure_ext_of_real_singleton fun ⟨y, a⟩ ↦ by
    rw [map_real_singleton_eq_sum Q measurable_projYA (y, a), Fintype.sum_prod_type,
      Finset.sum_eq_single y (fun y' _ hy' ↦ Finset.sum_eq_zero fun ab _ ↦ by simp [hy'])
        (fun hy ↦ absurd (Finset.mem_univ y) hy), Fintype.sum_prod_type,
      Finset.sum_eq_single a (fun a' _ ha' ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha'])
        (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    simp only [projYA_apply, ↓reduceIte]
    rw [← sum_fiberProductWeight_over_B P fA fB hmargin y a]
    exact Finset.sum_congr rfl fun b _ ↦ fiberProductCoupling_real_singleton P fA fB (y, a, b)
  have hYB : Q.map projYB = P.map projYB := measure_ext_of_real_singleton fun ⟨y, b⟩ ↦ by
    rw [map_real_singleton_eq_sum Q measurable_projYB (y, b), Fintype.sum_prod_type,
      Finset.sum_eq_single y (fun y' _ hy' ↦ Finset.sum_eq_zero fun ab _ ↦ by simp [hy'])
        (fun hy ↦ absurd (Finset.mem_univ y) hy), Fintype.sum_prod_type, Finset.sum_comm,
      Finset.sum_eq_single b (fun b' _ hb' ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hb'])
        (fun hb ↦ absurd (Finset.mem_univ b) hb)]
    simp only [projYB_apply, ↓reduceIte]
    rw [← sum_fiberProductWeight_over_A P fA fB hmargin y b]
    exact Finset.sum_congr rfl fun a _ ↦ fiberProductCoupling_real_singleton P fA fB (y, a, b)
  have hprob : IsProbabilityMeasure Q := ⟨by
    have huniv : Q Set.univ = (Q.map projYA) Set.univ :=
      (Measure.map_apply measurable_projYA MeasurableSet.univ).symm
    rw [huniv, hYA, measure_univ]⟩
  exact mem_brojaMarginalSet_iff.2 ⟨hprob, hYA, hYB⟩

private lemma map_pair_eq_of_ae_eq {Y A B U : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace U] {P : Measure (Y × A × B)} {fA : A → U} {fB : B → U}
    (hae : ∀ᵐ z ∂P, fA z.2.1 = fB z.2.2) :
    P.map (fun z ↦ (z.1, fA z.2.1)) = P.map (fun z ↦ (z.1, fB z.2.2)) :=
  Measure.map_congr (hae.mono fun _ hz ↦ Prod.ext rfl hz)

/-- Whenever $f_A(A) = f_B(B)$ holds $P$-almost everywhere, `fiberProductCoupling P fA fB` belongs
to $\Delta_P$. -/
theorem fiberProductCoupling_mem_brojaMarginalSet_of_ae_eq {Y A B U : Type*}
    [Fintype Y] [Fintype A] [Fintype B] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
    [MeasurableSingletonClass B] [MeasurableSpace U] [MeasurableSingletonClass U]
    (P : Measure (Y × A × B)) [IsProbabilityMeasure P] {fA : A → U} {fB : B → U}
    (hae : ∀ᵐ z ∂P, fA z.2.1 = fB z.2.2) :
    fiberProductCoupling P fA fB ∈ brojaMarginalSet P :=
  fiberProductCoupling_mem_brojaMarginalSet P fA fB (map_pair_eq_of_ae_eq hae)

private lemma map_coordA_fB_fiberProductCoupling_eq {Y A B U : Type*} [Fintype Y] [Fintype A]
    [Fintype B] [Finite U] [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSingletonClass U] (P : Measure (Y × A × B))
    [IsProbabilityMeasure P] (fA : A → U) (fB : B → U)
    (hmargin : P.map (fun z ↦ (z.1, fA z.2.1)) = P.map (fun z ↦ (z.1, fB z.2.2))) :
    (fiberProductCoupling P fA fB).map (fun z ↦ (coordA z, fB (coordB z))) =
      P.map (fun z ↦ (coordA z, fA (coordA z))) := by
  classical
  set Q := fiberProductCoupling P fA fB
  have hQ := fiberProductCoupling_mem_brojaMarginalSet P fA fB hmargin
  have _ : IsProbabilityMeasure Q := (mem_brojaMarginalSet_iff.1 hQ).1
  have h_eq : Q.map (fun z ↦ (coordA z, fB (coordB z))) =
      Q.map (fun z ↦ (coordA z, fA (coordA z))) := by
    refine measure_ext_of_real_singleton fun ⟨a, u⟩ ↦ ?_
    rw [map_real_singleton_eq_sum Q Measurable.of_discrete (a, u),
      map_real_singleton_eq_sum Q Measurable.of_discrete (a, u)]
    refine Finset.sum_congr rfl fun ⟨y, a', b⟩ _ ↦ ?_
    rw [fiberProductCoupling_real_singleton, fiberProductWeight_def]
    by_cases hfa : fA a' = fB b <;> simp [hfa]
  rw [h_eq, show (fun z : Y × A × B ↦ (coordA z, fA (coordA z))) =
      (fun a : A ↦ (a, fA a)) ∘ coordA from rfl,
    ← Measure.map_map Measurable.of_discrete measurable_coordA,
    map_coordA_eq_of_mem_brojaMarginalSet hQ,
    Measure.map_map Measurable.of_discrete measurable_coordA]

private lemma condEntropyRVReal_coordA_coordB_fiberProductCoupling_le {Y A B U : Type*}
    [Fintype Y] [Fintype A] [Fintype B] [Fintype U] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [MeasurableSpace U]
    [MeasurableSingletonClass U] (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (fA : A → U) (fB : B → U)
    (hmargin : P.map (fun z ↦ (z.1, fA z.2.1)) = P.map (fun z ↦ (z.1, fB z.2.2))) :
    condEntropyRVReal coordA coordB (fiberProductCoupling P fA fB) ≤
      shannonEntropyRVReal coordA P - shannonEntropyRVReal (fA ∘ coordA) P := by
  set Q := fiberProductCoupling P fA fB
  have _ : IsProbabilityMeasure Q :=
    (mem_brojaMarginalSet_iff.1 (fiberProductCoupling_mem_brojaMarginalSet P fA fB hmargin)).1
  have hA : AEMeasurable (coordA : Y × A × B → A) P := measurable_coordA.aemeasurable
  have hfA : Measurable fA := Measurable.of_discrete
  have hstep := condEntropyRVReal_le_comp_right (U := coordA) (V := coordB) (P := Q)
    measurable_coordA.aemeasurable measurable_coordB.aemeasurable (Measurable.of_discrete (f := fB))
  have heq : condEntropyRVReal coordA (fB ∘ coordB) Q =
      condEntropyRVReal coordA (fA ∘ coordA) P := by
    rw [condEntropyRVReal_def, condEntropyRVReal_def]
    exact congrArg condEntropyReal (map_coordA_fB_fiberProductCoupling_eq P fA fB hmargin)
  linarith [hstep, heq, shannonEntropyRVReal_prod_eq_right hA (hfA.comp_aemeasurable hA),
    shannonEntropyRVReal_prod_eq_left hA (hfA.comp_aemeasurable hA),
    condEntropyRVReal_comp_self hfA hA]

private lemma condEntropyRVReal_coordA_coordY_fA_eq {Y A B U : Type*} [Fintype Y] [Fintype A]
    [Fintype U] [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass U] (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (fA : A → U) :
    condEntropyRVReal coordA (fun z ↦ (coordY z, fA (coordA z))) P =
      condEntropyRVReal coordA coordY P - condEntropyRVReal (fA ∘ coordA) coordY P := by
  have hY : AEMeasurable (coordY : Y × A × B → Y) P := measurable_coordY.aemeasurable
  have hA : AEMeasurable (coordA : Y × A × B → A) P := measurable_coordA.aemeasurable
  have hfA : Measurable fA := Measurable.of_discrete
  have hcomm : condEntropyRVReal coordA (fun z ↦ (coordY z, fA (coordA z))) P =
      condEntropyRVReal coordA (fun z ↦ (fA (coordA z), coordY z)) P := by
    change condEntropyRVReal coordA
      (MeasurableEquiv.prodComm ∘ fun z ↦ (fA (coordA z), coordY z)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hA
      ((hfA.comp_aemeasurable hA).prodMk hY)
  have hprod : condEntropyRVReal (fun z ↦ (coordA z, fA (coordA z))) coordY P =
      condEntropyRVReal (fA ∘ coordA) coordY P +
        condEntropyRVReal coordA (fun z ↦ (fA (coordA z), coordY z)) P :=
    condEntropyRVReal_prod_left hA (hfA.comp_aemeasurable hA) hY
  have hself : condEntropyRVReal (fun z ↦ (coordA z, fA (coordA z))) coordY P =
      condEntropyRVReal coordA coordY P := by
    have h1 := condEntropyRVReal_prod_left (U := fA ∘ coordA) (V := coordA) (W := coordY)
      (hfA.comp_aemeasurable hA) hA hY
    have h2 : condEntropyRVReal (fA ∘ coordA) (fun z ↦ (coordA z, coordY z)) P = 0 := by
      change condEntropyRVReal ((fA ∘ Prod.fst) ∘ fun z ↦ (coordA z, coordY z))
        (fun z ↦ (coordA z, coordY z)) P = 0
      exact condEntropyRVReal_comp_self (hfA.comp measurable_fst) (hA.prodMk hY)
    have h3 : condEntropyRVReal (fun z ↦ ((fA ∘ coordA) z, coordA z)) coordY P =
        condEntropyRVReal (fun z ↦ (coordA z, fA (coordA z))) coordY P := by
      change condEntropyRVReal
        (MeasurableEquiv.prodComm ∘ fun z ↦ (coordA z, fA (coordA z))) coordY P = _
      exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
        (hA.prodMk (hfA.comp_aemeasurable hA)) hY
    linarith
  linarith

private lemma condEntropyRVReal_coordA_coordY_coordB_fiberProductCoupling_eq {Y A B U : Type*}
    [Fintype Y] [Fintype A] [Fintype B] [Fintype U] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [MeasurableSpace U]
    [MeasurableSingletonClass U] (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (fA : A → U) (fB : B → U)
    (hmargin : P.map (fun z ↦ (z.1, fA z.2.1)) = P.map (fun z ↦ (z.1, fB z.2.2))) :
    condEntropyRVReal coordA (fun z ↦ (coordY z, coordB z)) (fiberProductCoupling P fA fB) =
      condEntropyRVReal coordA coordY P - condEntropyRVReal (fA ∘ coordA) coordY P := by
  classical
  set Q := fiberProductCoupling P fA fB
  have hQ := fiberProductCoupling_mem_brojaMarginalSet P fA fB hmargin
  have _ : IsProbabilityMeasure Q := (mem_brojaMarginalSet_iff.1 hQ).1
  rw [← condEntropyRVReal_coordA_coordY_fA_eq P fA,
    condEntropyRVReal_def, condEntropyRVReal_def, condEntropyReal_def, condEntropyReal_def]
  set ρQ := Q.map fun z ↦ (coordA z, (coordY z, coordB z))
  set ρP := P.map fun z ↦ (coordA z, (coordY z, fA (coordA z)))
  have hρQ_sing : ∀ (a : A) (y : Y) (b : B), ρQ.real {(a, (y, b))} = Q.real {(y, a, b)} :=
    fun a y b ↦ by
      rw [map_real_singleton_eq_sum Q Measurable.of_discrete (a, (y, b)),
        Finset.sum_eq_single (y, a, b) (fun ⟨y', a', b'⟩ _ hne ↦ ite_eq_right fun h ↦ hne <| by
          have h1 := Prod.ext_iff.1 h; have h2 := Prod.ext_iff.1 h1.2
          exact Prod.ext h2.1 (Prod.ext h1.1 h2.2)) (fun h ↦ absurd (Finset.mem_univ (y, a, b)) h)]
      simp
  have hρQ_snd : ∀ (y : Y) (b : B), ρQ.snd.real {(y, b)} = (P.map projYB).real {(y, b)} :=
    fun y b ↦ by
      have hs : ρQ.snd = Q.map projYB :=
        Measure.snd_map_prodMk₀ measurable_coordA.aemeasurable measurable_projYB.aemeasurable
      rw [hs, (mem_brojaMarginalSet_iff.1 hQ).2.2]
  have hρP_sing : ∀ (a : A) (y : Y) (u : U),
      ρP.real {(a, (y, u))} = if fA a = u then (P.map projYA).real {(y, a)} else 0 :=
    fun a y u ↦ by
      have hρP : ρP = (P.map projYA).map (fun p : Y × A ↦ (p.2, (p.1, fA p.2))) := by
        change P.map ((fun p : Y × A ↦ (p.2, (p.1, fA p.2))) ∘ projYA) = _
        rw [Measure.map_map Measurable.of_discrete measurable_projYA]
      rw [hρP, map_real_singleton_eq_sum (P.map projYA) Measurable.of_discrete (a, (y, u)),
        Finset.sum_eq_single (y, a) (fun ⟨y', a'⟩ _ hne ↦ ite_eq_right fun h ↦ hne <| by
          have h1 := Prod.ext_iff.1 h; have h2 := Prod.ext_iff.1 h1.2
          exact Prod.ext h2.1 h1.1) (fun h ↦ absurd (Finset.mem_univ (y, a)) h)]
      by_cases hfa : fA a = u <;> simp [hfa]
  have hρP_snd : ∀ (y : Y) (u : U),
      ρP.snd.real {(y, u)} = (P.map fun w ↦ (w.1, fA w.2.1)).real {(y, u)} := fun y u ↦ by
    have hs : ρP.snd = P.map (fun w ↦ (w.1, fA w.2.1)) :=
      Measure.snd_map_prodMk₀ measurable_coordA.aemeasurable Measurable.of_discrete.aemeasurable
    rw [hs]
  have hQ_term : ∀ (y : Y) (b : B) (a : A),
      ρQ.real {(a, (y, b))} * Real.log (ρQ.snd.real {(y, b)} / ρQ.real {(a, (y, b))}) =
        fiberProductWeight P fA fB (y, a, b) *
          Real.log ((P.map fun w ↦ (w.1, fA w.2.1)).real {(y, fA a)} /
            (P.map projYA).real {(y, a)}) := fun y b a ↦ by
    rw [hρQ_sing, hρQ_snd, fiberProductCoupling_real_singleton]
    by_cases hqz : fiberProductWeight P fA fB (y, a, b) = 0
    · simp [hqz]
    · have h := fiberProductWeight_def P fA fB (y, a, b)
      split_ifs at h with hfa
      · have hYB_ne : (P.map projYB).real {(y, b)} ≠ 0 := fun h0 ↦ hqz (by simp [h, h0])
        rw [h]; congr 2; field_simp [hYB_ne]
      · exact absurd h hqz
  rw [Fintype.sum_prod_type]
  simp_rw [hQ_term, Finset.sum_comm (s := Finset.univ (α := B)), ← Finset.sum_mul,
    sum_fiberProductWeight_over_B P fA fB hmargin]
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.univ (α := U))]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [hρP_sing, hρP_snd]
  rw [Finset.sum_eq_single (fA a)
      (fun u _ hu ↦ by simp [ite_eq_right (fun h ↦ absurd h hu.symm)])
      (fun h ↦ absurd (Finset.mem_univ (fA a)) h)]
  simp

/-- **Conditional mutual information bound for the fiberwise product coupling**:
under `Q^* = fiberProductCoupling P fA fB`,
$I_{Q^*}(Y; A \mid B) \le I_P(Y; A) - I_P(Y; f_A(A))$. -/
theorem condMutualInfoRVReal_fiberProductCoupling_le {Y A B U : Type*} [Fintype Y] [Fintype A]
    [Fintype B] [Finite U] [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSingletonClass U] (P : Measure (Y × A × B))
    [IsProbabilityMeasure P] (fA : A → U) (fB : B → U)
    (hmargin : P.map (fun z ↦ (z.1, fA z.2.1)) = P.map (fun z ↦ (z.1, fB z.2.2))) :
    condMutualInfoRVReal coordY coordA coordB (fiberProductCoupling P fA fB) ≤
      (mutualInfoRV coordY coordA P).toReal - (mutualInfoRV coordY (fA ∘ coordA) P).toReal := by
  let _ := Fintype.ofFinite U; set Q := fiberProductCoupling P fA fB
  have _ : IsProbabilityMeasure Q :=
    (mem_brojaMarginalSet_iff.1 (fiberProductCoupling_mem_brojaMarginalSet P fA fB hmargin)).1
  have hY : AEMeasurable (coordY : Y × A × B → Y) P := measurable_coordY.aemeasurable
  have hA : AEMeasurable (coordA : Y × A × B → A) P := measurable_coordA.aemeasurable
  have hfA : AEMeasurable (fA ∘ coordA : Y × A × B → U) P :=
    Measurable.of_discrete.comp_aemeasurable hA
  have hcommQ := condMutualInfoRVReal_comm (P := Q) measurable_coordY.aemeasurable
    measurable_coordA.aemeasurable measurable_coordB.aemeasurable
  have hsubQ := condMutualInfoRVReal_eq_cond_sub (P := Q) measurable_coordA.aemeasurable
    measurable_coordY.aemeasurable measurable_coordB.aemeasurable
  have hmiA : (mutualInfoRV coordY coordA P).toReal =
      shannonEntropyRVReal coordA P - condEntropyRVReal coordA coordY P := by
    rw [mutualInfoRV_comm hY hA, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hA hY]
  have hmifA : (mutualInfoRV coordY (fA ∘ coordA) P).toReal =
      shannonEntropyRVReal (fA ∘ coordA) P - condEntropyRVReal (fA ∘ coordA) coordY P := by
    rw [mutualInfoRV_comm hY hfA, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hfA hY]
  linarith [hcommQ, hsubQ,
    condEntropyRVReal_coordA_coordB_fiberProductCoupling_le P fA fB hmargin,
    condEntropyRVReal_coordA_coordY_coordB_fiberProductCoupling_eq P fA fB hmargin, hmiA, hmifA]

/-- **Shared-feature lower bound on BROJA redundant information**:
whenever $(Y, f_A(A))$ and $(Y, f_B(B))$ have the same joint distribution under $P$,
$I_P(Y; f_A(A)) \le \mathrm{Red}_P(Y : A, B)$. -/
theorem toReal_mutualInfoRV_comp_le_brojaRedundantInfo {Y A B U : Type*} [Finite Y] [Finite A]
    [Finite B] [Finite U] [Nonempty Y] [Nonempty A] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [MeasurableSpace U]
    [MeasurableSingletonClass U] (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (fA : A → U) (fB : B → U)
    (hmargin : P.map (fun z ↦ (z.1, fA z.2.1)) = P.map (fun z ↦ (z.1, fB z.2.2))) :
    (mutualInfoRV coordY (fA ∘ coordA) P).toReal ≤ brojaRedundantInfo P := by
  let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite B
  have hle := brojaUniqueInfo_le_of_mem_brojaMarginalSet
    (fiberProductCoupling_mem_brojaMarginalSet P fA fB hmargin)
  have hbound := condMutualInfoRVReal_fiberProductCoupling_le P fA fB hmargin
  rw [brojaRedundantInfo_def]; linarith

/-- Whenever $f_A(A) = f_B(B)$ holds $P$-almost everywhere,
$I_P(Y; f_A(A)) \le \mathrm{Red}_P(Y : A, B)$. -/
theorem toReal_mutualInfoRV_comp_le_brojaRedundantInfo_of_ae_eq {Y A B U : Type*} [Finite Y]
    [Finite A] [Finite B] [Finite U] [Nonempty Y] [Nonempty A] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [MeasurableSpace U]
    [MeasurableSingletonClass U] (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    {fA : A → U} {fB : B → U} (hae : ∀ᵐ z ∂P, fA z.2.1 = fB z.2.2) :
    (mutualInfoRV coordY (fA ∘ coordA) P).toReal ≤ brojaRedundantInfo P :=
  toReal_mutualInfoRV_comp_le_brojaRedundantInfo P fA fB (map_pair_eq_of_ae_eq hae)

private lemma mutualInfoRV_comp_jointLaw {Ω Y A B U : Type*} [MeasurableSpace Ω] [Finite A]
    [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
    [MeasurableSpace U] {y : Ω → Y} {a : Ω → A} {b : Ω → B} {P : Measure Ω}
    (hy : AEMeasurable y P) (ha : AEMeasurable a P) (hb : AEMeasurable b P) (fA : A → U) :
    mutualInfoRV y (fA ∘ a) P = mutualInfoRV coordY (fA ∘ coordA) (jointLaw y a b P) := by
  rw [mutualInfoRV_def, mutualInfoRV_def, jointLaw_def, AEMeasurable.map_map_of_aemeasurable
    (measurable_coordY.prodMk (Measurable.of_discrete.comp measurable_coordA)).aemeasurable
    (hy.prodMk (ha.prodMk hb))]; rfl

private lemma ae_eq_jointLaw {Ω Y A B U : Type*} [MeasurableSpace Ω] [Finite Y] [Finite A]
    [Finite B] [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    {y : Ω → Y} {a : Ω → A} {b : Ω → B} {P : Measure Ω}
    (hy : AEMeasurable y P) (ha : AEMeasurable a P) (hb : AEMeasurable b P)
    {fA : A → U} {fB : B → U} (hae : ∀ᵐ ω ∂P, fA (a ω) = fB (b ω)) :
    ∀ᵐ z ∂(jointLaw y a b P), fA z.2.1 = fB z.2.2 := by
  rw [jointLaw_def, ae_map_iff (hy.prodMk (ha.prodMk hb)) MeasurableSet.of_discrete]; exact hae

/-- Random-variable shared-feature lower bound on BROJA redundant information:
if $f_A(a(\omega)) = f_B(b(\omega))$ for $P$-almost every $\omega$, then
$I_P(y; f_A \circ a) \le \mathrm{Red}_P(y : a, b)$. -/
theorem toReal_mutualInfoRV_comp_le_brojaRedundantInfoRV_of_ae_eq {Ω Y A B U : Type*}
    [MeasurableSpace Ω] [Finite Y] [Finite A] [Finite B] [Finite U] [Nonempty Y] [Nonempty A]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSingletonClass U] {y : Ω → Y} {a : Ω → A} {b : Ω → B}
    {P : Measure Ω} [IsProbabilityMeasure P] (hy : AEMeasurable y P) (ha : AEMeasurable a P)
    (hb : AEMeasurable b P) {fA : A → U} {fB : B → U} (hae : ∀ᵐ ω ∂P, fA (a ω) = fB (b ω)) :
    (mutualInfoRV y (fA ∘ a) P).toReal ≤ brojaRedundantInfoRV y a b P := by
  have _ := instIsProb_jointLaw hy ha hb
  rw [mutualInfoRV_comp_jointLaw hy ha hb fA, brojaRedundantInfoRV_def]
  exact toReal_mutualInfoRV_comp_le_brojaRedundantInfo_of_ae_eq (jointLaw y a b P)
    (ae_eq_jointLaw hy ha hb hae)

end FiberProofs
end FiberProductCoupling

section IntersectionInformationSection
section IntersectionDefs
variable {Ω Y A B : Type*} [MeasurableSpace Ω]
  [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]

/-- **Definition 2 / Equation (12) (`\label{def:griffithRed}`, Griffith–Koch Intersection
Information $I_\cap$)**:
$$\mathrm{Red}_\cap(Y : A, B) = \sup \left\{ I_P(Y; f_A(A)) :
f_A : A \to U,\ f_B : B \to U \text{ measurable with } I_P(Y; f_A(A)) < \infty,\
f_A(A) = f_B(B)\ P\text{-a.e.} \right\}.$$ -/
def intersectionInfo (P : Measure (Y × A × B)) (U : Type*) [MeasurableSpace U] : ℝ :=
  sSup {r : ℝ | ∃ (fA : A → U) (fB : B → U),
    Measurable fA ∧ Measurable fB ∧ mutualInfoRV coordY (fA ∘ coordA) P ≠ ∞ ∧
      (∀ᵐ z ∂P, fA z.2.1 = fB z.2.2) ∧ r = (mutualInfoRV coordY (fA ∘ coordA) P).toReal}
/-- Definitional unfolding of `intersectionInfo`. -/
lemma intersectionInfo_def (P : Measure (Y × A × B)) (U : Type*) [MeasurableSpace U] :
    intersectionInfo P U = sSup {r : ℝ | ∃ (fA : A → U) (fB : B → U),
      Measurable fA ∧ Measurable fB ∧ mutualInfoRV coordY (fA ∘ coordA) P ≠ ∞ ∧
        (∀ᵐ z ∂P, fA z.2.1 = fB z.2.2) ∧
        r = (mutualInfoRV coordY (fA ∘ coordA) P).toReal} := rfl
/-- Random-variable interface for Griffith–Koch intersection information
$\mathrm{Red}_\cap(y : a, b)$ (Def. 2 / Eq. (12)). -/
def intersectionInfoRV (y : Ω → Y) (a : Ω → A) (b : Ω → B) (P : Measure Ω)
    (U : Type*) [MeasurableSpace U] : ℝ := intersectionInfo (jointLaw y a b P) U
/-- Definitional unfolding of `intersectionInfoRV`. -/
lemma intersectionInfoRV_def (y : Ω → Y) (a : Ω → A) (b : Ω → B) (P : Measure Ω)
    (U : Type*) [MeasurableSpace U] :
    intersectionInfoRV y a b P U = intersectionInfo (jointLaw y a b P) U := rfl
/-- Griffith–Koch intersection information is always nonnegative. -/
theorem intersectionInfo_nonneg (P : Measure (Y × A × B)) (U : Type*) [MeasurableSpace U] :
    0 ≤ intersectionInfo P U := by
  rw [intersectionInfo_def]; refine Real.sSup_nonneg ?_
  rintro r ⟨_, _, _, _, _, _, rfl⟩; exact ENNReal.toReal_nonneg
/-- Random-variable Griffith–Koch intersection information is always nonnegative. -/
theorem intersectionInfoRV_nonneg (y : Ω → Y) (a : Ω → A) (b : Ω → B) (P : Measure Ω)
    (U : Type*) [MeasurableSpace U] : 0 ≤ intersectionInfoRV y a b P U :=
  intersectionInfo_nonneg (jointLaw y a b P) U

/-- **Canonical codomain-independent Definition 2 / Equation (12) (`\label{def:griffithRed}`,
Griffith–Koch Intersection Information $I_\cap$)**:
$$\mathrm{Red}_\cap^{\mathrm{can}}(Y : A, B) = \sup_{n \in \mathbb{N}} \sup \left\{
I_P(Y; f_A(A)) : f_A : A \to \mathrm{Fin}\,(n+1),\ f_B : B \to \mathrm{Fin}\,(n+1)
\text{ measurable with } I_P(Y; f_A(A)) < \infty,\ f_A(A) = f_B(B)\ P\text{-a.e.} \right\}.$$ -/
def intersectionInfoCanonical (P : Measure (Y × A × B)) : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (fA : A → Fin (n + 1)) (fB : B → Fin (n + 1)),
    Measurable fA ∧ Measurable fB ∧ mutualInfoRV coordY (fA ∘ coordA) P ≠ ∞ ∧
      (∀ᵐ z ∂P, fA z.2.1 = fB z.2.2) ∧ r = (mutualInfoRV coordY (fA ∘ coordA) P).toReal}
/-- Definitional unfolding of `intersectionInfoCanonical`. -/
lemma intersectionInfoCanonical_def (P : Measure (Y × A × B)) :
    intersectionInfoCanonical P =
      sSup {r : ℝ | ∃ (n : ℕ) (fA : A → Fin (n + 1)) (fB : B → Fin (n + 1)),
        Measurable fA ∧ Measurable fB ∧ mutualInfoRV coordY (fA ∘ coordA) P ≠ ∞ ∧
          (∀ᵐ z ∂P, fA z.2.1 = fB z.2.2) ∧
          r = (mutualInfoRV coordY (fA ∘ coordA) P).toReal} := rfl
/-- Random-variable interface for canonical codomain-independent Griffith–Koch intersection
information $\mathrm{Red}_\cap^{\mathrm{can}}(y : a, b)$ (Def. 2 / Eq. (12)). -/
def intersectionInfoCanonicalRV (y : Ω → Y) (a : Ω → A) (b : Ω → B) (P : Measure Ω) : ℝ :=
  intersectionInfoCanonical (jointLaw y a b P)
/-- Definitional unfolding of `intersectionInfoCanonicalRV`. -/
lemma intersectionInfoCanonicalRV_def (y : Ω → Y) (a : Ω → A) (b : Ω → B) (P : Measure Ω) :
    intersectionInfoCanonicalRV y a b P = intersectionInfoCanonical (jointLaw y a b P) := rfl
/-- Canonical Griffith–Koch intersection information is always nonnegative. -/
theorem intersectionInfoCanonical_nonneg (P : Measure (Y × A × B)) :
    0 ≤ intersectionInfoCanonical P := by
  rw [intersectionInfoCanonical_def]; refine Real.sSup_nonneg ?_
  rintro r ⟨_, _, _, _, _, _, _, rfl⟩; exact ENNReal.toReal_nonneg
/-- Random-variable canonical Griffith–Koch intersection information is always nonnegative. -/
theorem intersectionInfoCanonicalRV_nonneg (y : Ω → Y) (a : Ω → A) (b : Ω → B) (P : Measure Ω) :
    0 ≤ intersectionInfoCanonicalRV y a b P := intersectionInfoCanonical_nonneg (jointLaw y a b P)
end IntersectionDefs

section IntersectionTheorems
section FiniteMutualInfoBounds
variable {Ω Y A B U : Type*} [MeasurableSpace Ω] [Finite Y] [Finite A] [Finite B]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]

private lemma brojaRedundantInfo_nonneg_of_finite [Nonempty Y] [Nonempty A]
    (P : Measure (Y × A × B)) [IsProbabilityMeasure P] : 0 ≤ brojaRedundantInfo P := by
  let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite B
  obtain ⟨⟨_, _, b₀⟩⟩ := nonempty_of_isProbabilityMeasure P; let _ : Nonempty B := ⟨b₀⟩
  exact brojaRedundantInfo_nonneg P (mutualInfoRV_ne_top_of_fintype coordY coordA P)

omit [Finite B] [MeasurableSingletonClass B] in
/-- Redundant information is bounded above by $I_P(Y; A)$. -/
theorem brojaRedundantInfo_le_toReal_mutualInfoRV_first [Nonempty Y] [Nonempty A]
    (P : Measure (Y × A × B)) :
    brojaRedundantInfo P ≤ (mutualInfoRV coordY coordA P).toReal := by
  have h1 := toReal_mutualInfoRV_coordY_coordA_eq P
  have h2 := brojaUniqueInfo_nonneg P; linarith

/-- Redundant information is bounded above by $I_P(Y; B)$. -/
theorem brojaRedundantInfo_le_toReal_mutualInfoRV_second [Nonempty Y] [Nonempty A] [Nonempty B]
    (P : Measure (Y × A × B)) [IsProbabilityMeasure P] :
    brojaRedundantInfo P ≤ (mutualInfoRV coordY coordB P).toReal := by
  let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite B
  have h1 := toReal_mutualInfoRV_coordY_coordB_eq P (mutualInfoRV_ne_top_of_fintype coordY coordA P)
    (mutualInfoRV_ne_top_of_fintype coordY coordB P)
  have h2 := brojaUniqueInfoSecond_nonneg P; linarith
end FiniteMutualInfoBounds

section FintypeUniqueZero
variable {Y A B : Type*} [Fintype Y] [Fintype A] [Fintype B]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]

/-- Unique information $\mathrm{Uni}_P(Y : A \mid B)$ vanishes whenever $I_P(Y; A \mid B) = 0$. -/
theorem brojaUniqueInfo_eq_zero_of_condMutualInfoRVReal_eq_zero [Nonempty Y] [Nonempty A]
    {P : Measure (Y × A × B)} [IsProbabilityMeasure P]
    (h0 : condMutualInfoRVReal coordY coordA coordB P = 0) : brojaUniqueInfo P = 0 :=
  le_antisymm ((brojaUniqueInfo_le_condMutualInfoRVReal P).trans_eq h0) (brojaUniqueInfo_nonneg P)

/-- Unique information $\mathrm{Uni}_P(Y : B \mid A)$ vanishes whenever $I_P(Y; B \mid A) = 0$. -/
theorem brojaUniqueInfoSecond_eq_zero_of_condMutualInfoRVReal_eq_zero [Nonempty Y] [Nonempty B]
    {P : Measure (Y × A × B)} [IsProbabilityMeasure P]
    (h0 : condMutualInfoRVReal coordY coordB coordA P = 0) : brojaUniqueInfoSecond P = 0 :=
  le_antisymm ((brojaUniqueInfoSecond_le_condMutualInfoRVReal P).trans_eq h0)
    (brojaUniqueInfoSecond_nonneg P)
end FintypeUniqueZero

section FiniteIntersectionBounds
variable {Ω Y A B U : Type*} [MeasurableSpace Ω] [Finite Y] [Finite A] [Finite B]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]

private lemma bddAbove_intersectionInfo_set
    (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (U : Type*) [Finite U] [MeasurableSpace U] [MeasurableSingletonClass U] :
    BddAbove {r : ℝ | ∃ (fA : A → U) (fB : B → U),
      Measurable fA ∧ Measurable fB ∧ mutualInfoRV coordY (fA ∘ coordA) P ≠ ∞ ∧
        (∀ᵐ z ∂P, fA z.2.1 = fB z.2.2) ∧ r = (mutualInfoRV coordY (fA ∘ coordA) P).toReal} := by
  let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite B
  obtain ⟨⟨y₀, a₀, _⟩⟩ := nonempty_of_isProbabilityMeasure P
  let _ : Nonempty Y := ⟨y₀⟩; let _ : Nonempty A := ⟨a₀⟩
  exact ⟨brojaRedundantInfo P, fun _ ⟨_, _, _, _, _, hae, hr⟩ ↦
    hr ▸ toReal_mutualInfoRV_comp_le_brojaRedundantInfo_of_ae_eq P hae⟩

/-- Any pair of deterministic functions $f_A : A \to U$, $f_B : B \to U$ agreeing $P$-almost
everywhere yields $I_P(Y; f_A(A)) \le \mathrm{Red}_\cap(Y : A, B)$
(Eq. (13)). -/
theorem le_intersectionInfo_of_ae_eq
    (P : Measure (Y × A × B)) [IsProbabilityMeasure P] [Finite U] [MeasurableSpace U]
    [MeasurableSingletonClass U] {fA : A → U} {fB : B → U} (hae : ∀ᵐ z ∂P, fA z.2.1 = fB z.2.2) :
    (mutualInfoRV coordY (fA ∘ coordA) P).toReal ≤ intersectionInfo P U := by
  have hfA : Measurable fA := Measurable.of_discrete
  have hfin : mutualInfoRV coordY (fA ∘ coordA) P ≠ ∞ :=
    ne_top_of_le_ne_top (mutualInfoRV_ne_top_of_fintype coordY coordA P)
      (mutualInfoRV_comp_le measurable_coordY.aemeasurable measurable_coordA.aemeasurable
        measurable_id hfA)
  exact le_csSup (bddAbove_intersectionInfo_set P U)
    ⟨fA, fB, hfA, Measurable.of_discrete, hfin, hae, rfl⟩

/-- **Intersection information lower-bounds BROJA redundant information**:
$\mathrm{Red}_\cap(Y : A, B) \le \mathrm{Red}_P(Y : A, B)$
(Def. 2 / Eq. (12)). -/
theorem intersectionInfo_le_brojaRedundantInfo [Nonempty Y] [Nonempty A]
    (P : Measure (Y × A × B)) [IsProbabilityMeasure P] (U : Type*) [Finite U]
    [MeasurableSpace U] [MeasurableSingletonClass U] :
    intersectionInfo P U ≤ brojaRedundantInfo P := by
  rw [intersectionInfo_def]
  exact Real.sSup_le (fun _ ⟨_, _, _, _, _, hae, hr⟩ ↦
    hr ▸ toReal_mutualInfoRV_comp_le_brojaRedundantInfo_of_ae_eq P hae)
    (brojaRedundantInfo_nonneg_of_finite P)

/-- Random-variable lower bound: any shared feature $f_A \circ a = f_B \circ b$ ($P$-a.e.) satisfies
$I_P(y; f_A \circ a) \le \mathrm{Red}_\cap(y : a, b)$ (Eq. (13)). -/
theorem le_intersectionInfoRV_of_ae_eq
    {y : Ω → Y} {a : Ω → A} {b : Ω → B} {P : Measure Ω} [IsProbabilityMeasure P] [Finite U]
    [MeasurableSpace U] [MeasurableSingletonClass U] (hy : AEMeasurable y P)
    (ha : AEMeasurable a P) (hb : AEMeasurable b P) {fA : A → U} {fB : B → U}
    (hae : ∀ᵐ ω ∂P, fA (a ω) = fB (b ω)) :
    (mutualInfoRV y (fA ∘ a) P).toReal ≤ intersectionInfoRV y a b P U := by
  have _ := instIsProb_jointLaw hy ha hb
  rw [mutualInfoRV_comp_jointLaw hy ha hb fA, intersectionInfoRV_def]
  exact le_intersectionInfo_of_ae_eq (jointLaw y a b P) (ae_eq_jointLaw hy ha hb hae)

/-- **Random-variable intersection information lower-bounds BROJA redundant information**:
$\mathrm{Red}_\cap(y : a, b) \le \mathrm{Red}_P(y : a, b)$. -/
theorem intersectionInfoRV_le_brojaRedundantInfoRV [Nonempty Y] [Nonempty A]
    {y : Ω → Y} {a : Ω → A} {b : Ω → B} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (ha : AEMeasurable a P) (hb : AEMeasurable b P)
    (U : Type*) [Finite U] [MeasurableSpace U] [MeasurableSingletonClass U] :
    intersectionInfoRV y a b P U ≤ brojaRedundantInfoRV y a b P := by
  have _ := instIsProb_jointLaw hy ha hb
  rw [intersectionInfoRV_def, brojaRedundantInfoRV_def]
  exact intersectionInfo_le_brojaRedundantInfo (jointLaw y a b P) U

omit [Finite Y] [Finite B] [MeasurableSingletonClass Y] [MeasurableSingletonClass B] in
private lemma exists_fin_factor_of_ae_eq (P : Measure (Y × A × B))
    [IsProbabilityMeasure P] [MeasurableSpace U] [MeasurableSingletonClass U]
    {fA : A → U} {fB : B → U} (hfB : Measurable fB) (hae : ∀ᵐ z ∂P, fA z.2.1 = fB z.2.2)
    (m : ℕ) (hm : Nat.card (Set.range fA) ≤ m) :
    ∃ (gA : A → Fin (m + 1)) (gB : B → Fin (m + 1)), Measurable gA ∧ Measurable gB ∧
      (∀ᵐ z ∂P, gA z.2.1 = gB z.2.2) ∧
      mutualInfoRV coordY (fA ∘ coordA) P = mutualInfoRV coordY (gA ∘ coordA) P := by
  classical
  have _ : Nonempty (Y × A × B) := nonempty_of_isProbabilityMeasure P
  let a₀ : A := (Classical.arbitrary (Y × A × B)).2.1
  let _ : Fintype ↑(Set.range fA) := (Set.finite_range fA).fintype
  let k : ℕ := Fintype.card ↑(Set.range fA)
  have hk : k ≤ m := by simpa [k, Nat.card_eq_fintype_card] using hm
  let e : ↑(Set.range fA) ≃ Fin k := Fintype.equivFin ↑(Set.range fA)
  let φ : U → Fin (m + 1) := fun u ↦
    if hu : u ∈ Set.range fA then Fin.castSucc (Fin.castLE hk (e ⟨u, hu⟩)) else Fin.last m
  let ψ : Fin (m + 1) → U := fun j ↦
    if hj : j.1 < k then (e.symm ⟨j.1, hj⟩ : U) else fA a₀
  have hφ_meas : Measurable φ := by
    refine measurable_to_countable' fun j ↦ ?_
    by_cases hj : j = Fin.last m
    · subst hj
      have hpre : φ ⁻¹' {Fin.last m} = (Set.range fA)ᶜ := by
        ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, φ]
        split_ifs with hu
        · exact iff_of_false (Fin.castSucc_lt_last _).ne (not_not.mpr hu)
        · exact iff_of_true rfl hu
      exact hpre ▸ (Set.finite_range fA).measurableSet.compl
    · refine ((Set.finite_range fA).subset fun u hu ↦ by_contra fun hu' ↦ ?_).measurableSet
      simp only [Set.mem_preimage, Set.mem_singleton_iff, φ, hu', ↓reduceDIte] at hu
      exact hj hu.symm
  have hψ_comp : ψ ∘ (φ ∘ fA) = fA := funext fun a ↦ by
    have ha : fA a ∈ Set.range fA := ⟨a, rfl⟩
    have hval : (φ (fA a)).1 = (e ⟨fA a, ha⟩).1 := by simp [φ]
    have hlt : (φ (fA a)).1 < k := hval ▸ (e ⟨fA a, ha⟩).isLt
    have heq : (⟨(φ (fA a)).1, hlt⟩ : Fin k) = e ⟨fA a, ha⟩ := Fin.ext hval
    simp [ψ, hlt, heq]
  have h1 : mutualInfoRV coordY ((φ ∘ fA) ∘ coordA) P ≤ mutualInfoRV coordY (fA ∘ coordA) P :=
    mutualInfoRV_comp_le measurable_coordY.aemeasurable
      (Measurable.of_discrete.comp measurable_coordA).aemeasurable measurable_id hφ_meas
  have h2 : mutualInfoRV coordY (fA ∘ coordA) P ≤ mutualInfoRV coordY ((φ ∘ fA) ∘ coordA) P := by
    conv_lhs => rw [show fA ∘ coordA = ψ ∘ ((φ ∘ fA) ∘ coordA) from
      (Function.comp_assoc _ _ _ ▸ congrArg (· ∘ coordA) hψ_comp).symm]
    exact mutualInfoRV_comp_le measurable_coordY.aemeasurable
      (Measurable.of_discrete.comp measurable_coordA).aemeasurable
      measurable_id Measurable.of_discrete
  exact ⟨φ ∘ fA, φ ∘ fB, Measurable.of_discrete, hφ_meas.comp hfB,
    hae.mono fun z hz ↦ congrArg φ hz, le_antisymm h2 h1⟩

private lemma bddAbove_intersectionInfoCanonical_set
    (P : Measure (Y × A × B)) [IsProbabilityMeasure P] :
    BddAbove {r : ℝ | ∃ (n : ℕ) (fA : A → Fin (n + 1)) (fB : B → Fin (n + 1)),
      Measurable fA ∧ Measurable fB ∧ mutualInfoRV coordY (fA ∘ coordA) P ≠ ∞ ∧
        (∀ᵐ z ∂P, fA z.2.1 = fB z.2.2) ∧
        r = (mutualInfoRV coordY (fA ∘ coordA) P).toReal} := by
  let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite B
  obtain ⟨⟨y₀, a₀, _⟩⟩ := nonempty_of_isProbabilityMeasure P
  let _ : Nonempty Y := ⟨y₀⟩; let _ : Nonempty A := ⟨a₀⟩
  exact ⟨brojaRedundantInfo P, fun r ⟨_, _, _, _, _, _, hae, hr⟩ ↦
    hr ▸ toReal_mutualInfoRV_comp_le_brojaRedundantInfo_of_ae_eq P hae⟩

/-- Any pair of deterministic functions $f_A : A \to U$, $f_B : B \to U$ into any measurable
singleton codomain $U$ agreeing $P$-almost everywhere satisfies
$I_P(Y; f_A(A)) \le \mathrm{Red}_\cap^{\mathrm{can}}(Y : A, B)$
(Eq. (13)). -/
theorem le_intersectionInfoCanonical_of_ae_eq
    (P : Measure (Y × A × B)) [IsProbabilityMeasure P] [MeasurableSpace U]
    [MeasurableSingletonClass U] {fA : A → U} {fB : B → U} (hae : ∀ᵐ z ∂P, fA z.2.1 = fB z.2.2) :
    (mutualInfoRV coordY (fA ∘ coordA) P).toReal ≤ intersectionInfoCanonical P := by
  obtain ⟨gA, gB, hgA, hgB, hae', hmi⟩ :=
    exists_fin_factor_of_ae_eq P Measurable.of_discrete hae (Nat.card (Set.range fA)) le_rfl
  have hfin : mutualInfoRV coordY (gA ∘ coordA) P ≠ ∞ :=
    ne_top_of_le_ne_top (mutualInfoRV_ne_top_of_fintype coordY coordA P)
      (mutualInfoRV_comp_le measurable_coordY.aemeasurable measurable_coordA.aemeasurable
        measurable_id hgA)
  rw [hmi, intersectionInfoCanonical_def]
  exact le_csSup (bddAbove_intersectionInfoCanonical_set P)
    ⟨Nat.card (Set.range fA), gA, gB, hgA, hgB, hfin, hae', rfl⟩

/-- Every fixed-alphabet intersection information $\mathrm{Red}_\cap(Y : A, B; U)$ is bounded
above by the canonical codomain-independent intersection information. -/
theorem intersectionInfo_le_intersectionInfoCanonical
    (P : Measure (Y × A × B)) [IsProbabilityMeasure P] (U : Type*) [MeasurableSpace U]
    [MeasurableSingletonClass U] : intersectionInfo P U ≤ intersectionInfoCanonical P := by
  rw [intersectionInfo_def]
  exact Real.sSup_le (fun _ ⟨_, _, _, _, _, hae, hr⟩ ↦
    hr ▸ le_intersectionInfoCanonical_of_ae_eq P hae) (intersectionInfoCanonical_nonneg P)

/-- **Canonical intersection information lower-bounds BROJA redundant information**:
$\mathrm{Red}_\cap^{\mathrm{can}}(Y : A, B) \le \mathrm{Red}_P(Y : A, B)$
(Def. 2 / Eq. (12)). -/
theorem intersectionInfoCanonical_le_brojaRedundantInfo [Nonempty Y] [Nonempty A]
    (P : Measure (Y × A × B)) [IsProbabilityMeasure P] :
    intersectionInfoCanonical P ≤ brojaRedundantInfo P := by
  rw [intersectionInfoCanonical_def]
  exact Real.sSup_le (fun _ ⟨_, _, _, _, _, _, hae, hr⟩ ↦
    hr ▸ toReal_mutualInfoRV_comp_le_brojaRedundantInfo_of_ae_eq P hae)
    (brojaRedundantInfo_nonneg_of_finite P)

omit [Finite A] in
/-- The canonical codomain-independent intersection information equals the fixed-alphabet
intersection information over `Fin (Fintype.card A + 1)`. -/
theorem intersectionInfoCanonical_eq_intersectionInfo_fin [Fintype A]
    (P : Measure (Y × A × B)) [IsProbabilityMeasure P] :
    intersectionInfoCanonical P = intersectionInfo P (Fin (Fintype.card A + 1)) := by
  let _ := Fintype.ofFinite Y
  refine le_antisymm ?_ (intersectionInfo_le_intersectionInfoCanonical P _)
  rw [intersectionInfoCanonical_def]; refine Real.sSup_le ?_ (intersectionInfo_nonneg P _)
  rintro r ⟨_, fA, fB, _, hfB, _, hae, rfl⟩
  let _ : Fintype ↑(Set.range fA) := (Set.finite_range fA).fintype
  have hcard : Nat.card (Set.range fA) ≤ Fintype.card A := by
    simpa [Nat.card_eq_fintype_card] using Fintype.card_range_le fA
  obtain ⟨gA, gB, _, _, hae', hmi⟩ :=
    exists_fin_factor_of_ae_eq P hfB hae (Fintype.card A) hcard
  exact hmi ▸ le_intersectionInfo_of_ae_eq P hae'

/-- Random-variable lower bound: any shared feature $f_A \circ a = f_B \circ b$ ($P$-a.e.) into
any measurable singleton codomain $U$ satisfies
$I_P(y; f_A \circ a) \le \mathrm{Red}_\cap^{\mathrm{can}}(y : a, b)$
(Eq. (13)). -/
theorem le_intersectionInfoCanonicalRV_of_ae_eq
    {y : Ω → Y} {a : Ω → A} {b : Ω → B} {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace U] [MeasurableSingletonClass U] (hy : AEMeasurable y P)
    (ha : AEMeasurable a P) (hb : AEMeasurable b P) {fA : A → U} {fB : B → U}
    (hae : ∀ᵐ ω ∂P, fA (a ω) = fB (b ω)) :
    (mutualInfoRV y (fA ∘ a) P).toReal ≤ intersectionInfoCanonicalRV y a b P := by
  have _ := instIsProb_jointLaw hy ha hb
  rw [mutualInfoRV_comp_jointLaw hy ha hb fA, intersectionInfoCanonicalRV_def]
  exact le_intersectionInfoCanonical_of_ae_eq (jointLaw y a b P) (ae_eq_jointLaw hy ha hb hae)

/-- Every fixed-alphabet random-variable intersection information is bounded above by
`intersectionInfoCanonicalRV`. -/
theorem intersectionInfoRV_le_intersectionInfoCanonicalRV
    {y : Ω → Y} {a : Ω → A} {b : Ω → B} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (ha : AEMeasurable a P) (hb : AEMeasurable b P)
    (U : Type*) [MeasurableSpace U] [MeasurableSingletonClass U] :
    intersectionInfoRV y a b P U ≤ intersectionInfoCanonicalRV y a b P := by
  have _ := instIsProb_jointLaw hy ha hb
  rw [intersectionInfoRV_def, intersectionInfoCanonicalRV_def]
  exact intersectionInfo_le_intersectionInfoCanonical (jointLaw y a b P) U

/-- **Random-variable canonical intersection information lower-bounds BROJA redundant
information**: $\mathrm{Red}_\cap^{\mathrm{can}}(y : a, b) \le \mathrm{Red}_P(y : a, b)$. -/
theorem intersectionInfoCanonicalRV_le_brojaRedundantInfoRV [Nonempty Y] [Nonempty A]
    {y : Ω → Y} {a : Ω → A} {b : Ω → B} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (ha : AEMeasurable a P) (hb : AEMeasurable b P) :
    intersectionInfoCanonicalRV y a b P ≤ brojaRedundantInfoRV y a b P := by
  have _ := instIsProb_jointLaw hy ha hb
  rw [intersectionInfoCanonicalRV_def, brojaRedundantInfoRV_def]
  exact intersectionInfoCanonical_le_brojaRedundantInfo (jointLaw y a b P)
end FiniteIntersectionBounds

section SetIntersectionEquivalence
variable {Ω Y A B U : Type*} [MeasurableSpace Ω] [Finite Y] [Fintype A] [Fintype B]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]

/-- Two-source projection family on `Y × A × B` into `A ⊕ B` returning `Sum.inl ∘ coordA` at
`false` and `Sum.inr ∘ coordB` at `true`. -/
def pairCoord (Y A B : Type*) : Bool → Y × A × B → A ⊕ B
  | false => Sum.inl ∘ coordA
  | true => Sum.inr ∘ coordB

omit [Finite Y] [Fintype B] [MeasurableSingletonClass Y]
  [MeasurableSingletonClass A] [MeasurableSingletonClass B] in
private lemma detRefines_comp_of_ae_eq {X : Type*} [Fintype X] [MeasurableSpace X]
    (P : Measure Ω) {V W : Ω → X} (hae : V =ᵐ[P] W) {S : Ω → A} (hdet : detRefines P W S) :
    detRefines P V S := by
  have hmap : P.map (fun ω ↦ (V ω, S ω)) = P.map (fun ω ↦ (W ω, S ω)) :=
    Measure.map_congr (hae.mono fun ω h ↦ Prod.ext h rfl)
  rw [detRefines_iff, condEntropyRVReal_def, hmap, ← condEntropyRVReal_def]
  exact (detRefines_iff P W S).1 hdet

omit [Finite Y] [Fintype A] [Fintype B] [MeasurableSingletonClass Y]
  [MeasurableSingletonClass B] in
private lemma exists_fun_ae_eq_of_detRefines [Fintype A] (P : Measure Ω) [IsProbabilityMeasure P]
    {Q : Ω → U} [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U] {S : Ω → A}
    (hQ : AEMeasurable Q P) (hS : AEMeasurable S P) (hdet : detRefines P Q S) :
    ∃ f : A → U, Q =ᵐ[P] f ∘ S := by
  classical
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have h0 := (condEntropyRVReal_eq_zero_iff_measureReal hQ hS).1 ((detRefines_iff P Q S).1 hdet)
  let f : A → U := fun a ↦ if ha : P.real (S ⁻¹' {a}) ≠ 0 then (h0 a ha).choose else Q ω₀
  refine ⟨f, ?_⟩
  have hnull : ∀ a : A, P (S ⁻¹' {a} \ (Q ⁻¹' {f a} ∩ S ⁻¹' {a})) = 0 := fun a ↦ by
    have hBm : NullMeasurableSet (Q ⁻¹' {f a} ∩ S ⁻¹' {a}) P :=
      (hQ.nullMeasurableSet_preimage (measurableSet_singleton (f a))).inter
        (hS.nullMeasurableSet_preimage (measurableSet_singleton a))
    rw [measure_sdiff Set.inter_subset_right hBm (measure_ne_top P _)]
    by_cases ha : P.real (S ⁻¹' {a}) = 0
    · have hSa : P (S ⁻¹' {a}) = 0 :=
        ((ENNReal.toReal_eq_zero_iff (x := P (S ⁻¹' {a}))).1 ha).resolve_right (measure_ne_top P _)
      rw [hSa, zero_tsub]
    · have hfa : f a = (h0 a ha).choose := dite_eq_left ha
      have hspec : P.real (Q ⁻¹' {f a} ∩ S ⁻¹' {a}) = P.real (S ⁻¹' {a}) := by
        rw [hfa]; exact (h0 a ha).choose_spec
      rw [(ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top P _)).1 hspec,
        tsub_self]
  have hsub : {ω : Ω | Q ω ≠ f (S ω)} ⊆ ⋃ a : A, (S ⁻¹' {a} \ (Q ⁻¹' {f a} ∩ S ⁻¹' {a})) :=
    fun ω hω ↦ Set.mem_iUnion.2 ⟨S ω, rfl, fun hm ↦ hω hm.1⟩
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null hsub (measure_iUnion_null hnull)

private lemma instMeasurableSingletonSum {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β] :
    MeasurableSingletonClass (α ⊕ β) :=
  ⟨fun x ↦ by
    rw [measurableSet_sum_iff]; rcases x with a | b
    · refine ⟨by convert measurableSet_singleton a; ext y; simp,
        by convert MeasurableSet.empty; ext y; simp⟩
    · refine ⟨by convert MeasurableSet.empty; ext y; simp,
        by convert measurableSet_singleton b; ext y; simp⟩⟩

omit [Finite Y] [MeasurableSingletonClass Y] in
private lemma detRefines_pairCoord (P : Measure (Y × A × B)) [IsProbabilityMeasure P] {n : ℕ}
    {fA : A → Fin (n + 1)} {fB : B → Fin (n + 1)} (hfA : Measurable fA) (hfB : Measurable fB)
    (hae : ∀ᵐ z ∂P, fA z.2.1 = fB z.2.2) :
    ∀ i : Bool, detRefines P (fA ∘ coordA) (pairCoord Y A B i) := by
  let _ : MeasurableSingletonClass (A ⊕ B) := instMeasurableSingletonSum
  rintro (_ | _)
  · have hg : (fA ∘ coordA : Y × A × B → Fin (n + 1)) =
        (Sum.elim fA fB) ∘ pairCoord Y A B false := rfl
    rw [hg]
    exact detRefines_comp_self (hfA.sumElim hfB)
      (measurable_inl.comp measurable_coordA).aemeasurable
  · have hg : (fB ∘ coordB : Y × A × B → Fin (n + 1)) =
        (Sum.elim fA fB) ∘ pairCoord Y A B true := rfl
    have hdetB : detRefines P (fB ∘ coordB) (pairCoord Y A B true) := by
      rw [hg]
      exact detRefines_comp_self (hfA.sumElim hfB)
        (measurable_inr.comp measurable_coordB).aemeasurable
    exact detRefines_comp_of_ae_eq P hae hdetB

private lemma le_setIntersectionRed_of_ae_eq (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    {n : ℕ} {fA : A → Fin (n + 1)} {fB : B → Fin (n + 1)} (hfA : Measurable fA)
    (hfB : Measurable fB) (hae : ∀ᵐ z ∂P, fA z.2.1 = fB z.2.2) :
    (mutualInfoRV coordY (fA ∘ coordA) P).toReal ≤
      setIntersectionRed P (pairCoord Y A B) coordY := by
  let _ := Fintype.ofFinite Y
  let _ : MeasurableSingletonClass (A ⊕ B) := instMeasurableSingletonSum
  have hX : ∀ i : Bool, Measurable (pairCoord Y A B i) := by
    rintro (_ | _)
    · exact measurable_inl.comp measurable_coordA
    · exact measurable_inr.comp measurable_coordB
  rw [show (mutualInfoRV coordY (fA ∘ coordA) P).toReal =
      (mutualInfoRV (fA ∘ coordA) coordY P).toReal from
    congrArg ENNReal.toReal (mutualInfoRV_comm measurable_coordY.aemeasurable
      (hfA.comp measurable_coordA).aemeasurable)]
  exact le_setIntersectionRed_of_detRefines P hX measurable_coordY
    (hfA.comp measurable_coordA) (detRefines_pairCoord P hfA hfB hae)

/-- **Equivalence with deterministic set-intersection redundancy**: on finite discrete spaces,
canonical Griffith–Koch intersection information `intersectionInfoCanonical P` coincides with
`InformationTheory.setIntersectionRed` for `(coordA, coordB)` predicting `coordY`. -/
theorem intersectionInfoCanonical_eq_setIntersectionRed (P : Measure (Y × A × B))
    [IsProbabilityMeasure P] :
    intersectionInfoCanonical P = setIntersectionRed P (pairCoord Y A B) coordY := by
  let _ := Fintype.ofFinite Y
  refine le_antisymm ?_ ?_
  · rw [intersectionInfoCanonical_def]
    refine Real.sSup_le ?_ (setIntersectionRed_nonneg P (pairCoord Y A B) coordY)
    rintro r ⟨_, _, _, hfA, hfB, _, hae, rfl⟩
    exact le_setIntersectionRed_of_ae_eq P hfA hfB hae
  · let _ : MeasurableSingletonClass (A ⊕ B) := instMeasurableSingletonSum
    rw [setIntersectionRed_def]; refine Real.sSup_le ?_ (intersectionInfoCanonical_nonneg P)
    rintro r ⟨(k : ℕ), (Q : Y × A × B → Fin (k + 1)), hQ, hdet, rfl⟩
    obtain ⟨fA, hfA_ae⟩ := exists_fun_ae_eq_of_detRefines P hQ.aemeasurable
      (measurable_inl.comp measurable_coordA).aemeasurable (hdet false)
    obtain ⟨fB, hfB_ae⟩ := exists_fun_ae_eq_of_detRefines P hQ.aemeasurable
      (measurable_inr.comp measurable_coordB).aemeasurable (hdet true)
    have hae : ∀ᵐ z ∂P, (fA ∘ Sum.inl) z.2.1 = (fB ∘ Sum.inr) z.2.2 :=
      hfA_ae.symm.trans hfB_ae
    have hmi : (mutualInfoRV Q coordY P).toReal =
        (mutualInfoRV coordY ((fA ∘ Sum.inl) ∘ coordA) P).toReal := by
      congr 1; rw [mutualInfoRV_comm hQ.aemeasurable measurable_coordY.aemeasurable,
        mutualInfoRV_def, mutualInfoRV_def]
      exact congrArg mutualInfo (Measure.map_congr (hfA_ae.mono fun z hz ↦ Prod.ext rfl hz))
    exact hmi ▸ le_intersectionInfoCanonical_of_ae_eq P hae
end SetIntersectionEquivalence
end IntersectionTheorems
end IntersectionInformationSection

section BenchmarkWitnesses
private lemma shannonEntropyReal_uniform_bool :
    shannonEntropyReal (PMF.uniformFintype Bool).toMeasure = Real.log 2 := by
  have h := (shannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool).toMeasure).2 fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      PMF.uniformFintype_apply, Fintype.card_bool]
  simpa [Fintype.card_bool] using h

private lemma mutualInfoRV_id_id_uniform_bool :
    (mutualInfoRV (id : Bool → Bool) (id : Bool → Bool)
      (PMF.uniformFintype Bool).toMeasure).toReal = Real.log 2 := by
  let μ := (PMF.uniformFintype Bool).toMeasure
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_id.aemeasurable
    measurable_id.aemeasurable,
    show condEntropyRVReal (id : Bool → Bool) (id : Bool → Bool) μ =
      condEntropyRVReal (id ∘ id) id μ from rfl,
    condEntropyRVReal_comp_self measurable_id measurable_id.aemeasurable, sub_zero,
    shannonEntropyRVReal_def, Measure.map_id, shannonEntropyReal_uniform_bool]

private lemma condMutualInfoRVReal_eq_zero_of_condEntropy_left_eq_zero {Ω X Y Z : Type*}
    [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) (hUW : condEntropyRVReal U W P = 0) :
    condMutualInfoRVReal U V W P = 0 := by
  rw [condMutualInfoRVReal_eq_cond_sub hU hV hW, hUW]
  have hle := (condEntropyRVReal_prod_right_le hU hV hW).trans_eq hUW
  linarith [condEntropyRVReal_nonneg U (fun ω ↦ (V ω, W ω)) P]

private lemma map_jointLaw_pair {Ω Y A B U V : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace V]
    {y : Ω → Y} {a : Ω → A} {b : Ω → B} (μ : Measure Ω) (hy : Measurable y) (ha : Measurable a)
    (hb : Measurable b) {π : Y × A × B → U × V} (hπ : Measurable π) :
    (jointLaw y a b μ).map π = μ.map fun ω ↦ π (y ω, a ω, b ω) := by
  rw [jointLaw_def, Measure.map_map hπ (hy.prodMk (ha.prodMk hb))]; rfl

/-- **Pure-redundancy benchmark witness on `Bool`**:
for a uniform binary target $Y = A = B \sim \mathrm{Unif}(\mathrm{Bool})$,
$\mathrm{Red}_P(Y : A, B) = \mathrm{Red}_\cap(Y : A, B) = \log 2 > 0$, while
$\mathrm{Uni}_P(Y : A \mid B) = \mathrm{Uni}_P(Y : B \mid A) = \mathrm{Syn}_P(Y : A, B) = 0$. -/
theorem exists_bool_pure_redundancy_witness :
    ∃ (P : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure P),
      brojaUniqueInfo P = 0 ∧ brojaUniqueInfoSecond P = 0 ∧
        brojaRedundantInfo P = Real.log 2 ∧ 0 < brojaRedundantInfo P ∧
        brojaSynergyInfo P = 0 ∧ intersectionInfo P Bool = Real.log 2 := by
  let μ : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let P : Measure (Bool × Bool × Bool) := jointLaw id id id μ
  have _ := instIsProb_jointLaw measurable_id.aemeasurable measurable_id.aemeasurable
    measurable_id.aemeasurable (P := μ)
  have hmiA : (mutualInfoRV coordY coordA P).toReal = Real.log 2 := by
    have heq : mutualInfoRV coordY coordA P = mutualInfoRV id id μ := by
      rw [mutualInfoRV_def, mutualInfoRV_def]
      exact congrArg mutualInfo (map_jointLaw_pair μ measurable_id measurable_id measurable_id
        (measurable_coordY.prodMk measurable_coordA))
    rw [heq, mutualInfoRV_id_id_uniform_bool]
  have hcondAB : condMutualInfoRVReal coordY coordA coordB P = 0 := by
    refine condMutualInfoRVReal_eq_zero_of_condEntropy_left_eq_zero
      measurable_coordY.aemeasurable measurable_coordA.aemeasurable
      measurable_coordB.aemeasurable ?_
    have heq : P.map (fun z ↦ (coordY z, coordB z)) = μ.map (fun b ↦ (b, b)) :=
      map_jointLaw_pair μ measurable_id measurable_id measurable_id
        (measurable_coordY.prodMk measurable_coordB)
    rw [condEntropyRVReal_def, heq, ← condEntropyRVReal_def]
    exact condEntropyRVReal_comp_self measurable_id measurable_id.aemeasurable
  have hcondBA : condMutualInfoRVReal coordY coordB coordA P = 0 := by
    refine condMutualInfoRVReal_eq_zero_of_condEntropy_left_eq_zero
      measurable_coordY.aemeasurable measurable_coordB.aemeasurable
      measurable_coordA.aemeasurable ?_
    have heq : P.map (fun z ↦ (coordY z, coordA z)) = μ.map (fun b ↦ (b, b)) :=
      map_jointLaw_pair μ measurable_id measurable_id measurable_id
        (measurable_coordY.prodMk measurable_coordA)
    rw [condEntropyRVReal_def, heq, ← condEntropyRVReal_def]
    exact condEntropyRVReal_comp_self measurable_id measurable_id.aemeasurable
  have huniA := brojaUniqueInfo_eq_zero_of_condMutualInfoRVReal_eq_zero hcondAB
  have huniB := brojaUniqueInfoSecond_eq_zero_of_condMutualInfoRVReal_eq_zero hcondBA
  have hred : brojaRedundantInfo P = Real.log 2 := by
    rw [brojaRedundantInfo_def, hmiA, huniA, sub_zero]
  have hsyn : brojaSynergyInfo P = 0 := by
    rw [brojaSynergyInfo_eq_sub_first, toReal_condMutualInfoRV_eq_condMutualInfoRVReal
      measurable_coordY.aemeasurable measurable_coordA.aemeasurable measurable_coordB.aemeasurable,
      hcondAB, huniA, sub_zero]
  have hint : intersectionInfo P Bool = Real.log 2 := by
    refine le_antisymm ((intersectionInfo_le_brojaRedundantInfo P Bool).trans_eq hred) ?_
    have hae : ∀ᵐ z ∂P, (id : Bool → Bool) z.2.1 = (id : Bool → Bool) z.2.2 := by
      dsimp only [P]; rw [jointLaw_def, ae_map_iff (measurable_id.aemeasurable.prodMk
        (measurable_id.aemeasurable.prodMk measurable_id.aemeasurable)) MeasurableSet.of_discrete]
      exact Filter.Eventually.of_forall fun _ ↦ rfl
    simpa [hmiA] using le_intersectionInfo_of_ae_eq P hae
  exact ⟨P, inferInstance, huniA, huniB, hred, hred ▸ Real.log_pos one_lt_two, hsyn, hint⟩

/-- **Pure-unique-information benchmark witness on `Bool`**:
for $Y = A \sim \mathrm{Unif}(\mathrm{Bool})$ and deterministic constant $B = \mathrm{false}$,
$\mathrm{Uni}_P(Y : A \mid B) = \log 2 > 0$, while
$\mathrm{Uni}_P(Y : B \mid A) = \mathrm{Red}_P(Y : A, B) = \mathrm{Syn}_P(Y : A, B) = 0$. -/
theorem exists_bool_pure_unique_witness :
    ∃ (P : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure P),
      brojaUniqueInfo P = Real.log 2 ∧ 0 < brojaUniqueInfo P ∧
        brojaUniqueInfoSecond P = 0 ∧ brojaRedundantInfo P = 0 ∧ brojaSynergyInfo P = 0 := by
  let μ : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let cFalse : Bool → Bool := fun _ ↦ false
  let P : Measure (Bool × Bool × Bool) := jointLaw id id cFalse μ
  have _ := instIsProb_jointLaw measurable_id.aemeasurable measurable_id.aemeasurable
    (measurable_const : Measurable cFalse).aemeasurable (P := μ)
  have hmiA : (mutualInfoRV coordY coordA P).toReal = Real.log 2 := by
    have heq : mutualInfoRV coordY coordA P = mutualInfoRV id id μ := by
      rw [mutualInfoRV_def, mutualInfoRV_def]
      exact congrArg mutualInfo (map_jointLaw_pair μ measurable_id measurable_id measurable_const
        (measurable_coordY.prodMk measurable_coordA))
    rw [heq, mutualInfoRV_id_id_uniform_bool]
  have hmiB : (mutualInfoRV coordY coordB P).toReal = 0 := by
    have heq : mutualInfoRV coordY coordB P = mutualInfoRV id cFalse μ := by
      rw [mutualInfoRV_def, mutualInfoRV_def]
      exact congrArg mutualInfo (map_jointLaw_pair μ measurable_id measurable_id measurable_const
        (measurable_coordY.prodMk measurable_coordB))
    rw [heq, toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_id.aemeasurable
      measurable_const.aemeasurable, condEntropyRVReal_const_right false measurable_id.aemeasurable,
      sub_self]
  have hred : brojaRedundantInfo P = 0 :=
    le_antisymm ((brojaRedundantInfo_le_toReal_mutualInfoRV_second P).trans_eq hmiB)
      (brojaRedundantInfo_nonneg_of_finite P)
  have huniB : brojaUniqueInfoSecond P = 0 := by
    have h1 := toReal_mutualInfoRV_coordY_coordB_eq P
      (mutualInfoRV_ne_top_of_fintype coordY coordA P)
      (mutualInfoRV_ne_top_of_fintype coordY coordB P)
    linarith
  have huniA : brojaUniqueInfo P = Real.log 2 := by
    have h1 := toReal_mutualInfoRV_coordY_coordA_eq P; linarith
  have hcondBA : condMutualInfoRVReal coordY coordB coordA P = 0 := by
    rw [condMutualInfoRVReal_comm measurable_coordY.aemeasurable
      measurable_coordB.aemeasurable measurable_coordA.aemeasurable]
    refine condMutualInfoRVReal_eq_zero_of_condEntropy_left_eq_zero
      measurable_coordB.aemeasurable measurable_coordY.aemeasurable
      measurable_coordA.aemeasurable ?_
    have heq : P.map (fun z ↦ (coordB z, coordA z)) = μ.map (fun b ↦ (false, b)) :=
      map_jointLaw_pair μ measurable_id measurable_id measurable_const
        (measurable_coordB.prodMk measurable_coordA)
    rw [condEntropyRVReal_def, heq, ← condEntropyRVReal_def]
    exact condEntropyRVReal_const_left false measurable_id.aemeasurable
  have hsyn : brojaSynergyInfo P = 0 := by
    rw [brojaSynergyInfo_eq_sub_second P (mutualInfoRV_ne_top_of_fintype _ _ _),
      toReal_condMutualInfoRV_eq_condMutualInfoRVReal measurable_coordY.aemeasurable
        measurable_coordB.aemeasurable measurable_coordA.aemeasurable,
      hcondBA, huniB, sub_zero]
  exact ⟨P, inferInstance, huniA, huniA ▸ Real.log_pos one_lt_two, huniB, hred, hsyn⟩

end BenchmarkWitnesses

end Papers.arxiv_2512_06154

end
