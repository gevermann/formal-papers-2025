module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez, "A
   Frattini theory for evolution algebras", arXiv:2507.01935, https://arxiv.org/abs/2507.01935v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01935.NilradicalFamilyT

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# The `E`-Supersolvable Nilpotent Series of an Evolution Algebra

Formalization of Section 3.2 (core definitions and `prop:nilp_super`) of Manuel Ladra and Andrés
Pérez-Rodríguez, *A Frattini theory for evolution algebras*, `arXiv:2507.01935v1`: support
projection `π_U`, the series `N^i(E)` (`eq:cond_soporte`, `eq:def_ni`, `def:super_nilp`), and
relative supersolvability and nilpotency (`prop:nilp_super`). Uses standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_01935

open EvolutionAlgebra NonAssocAlgebra

/-! ### 1. Support projection `π_U` -/

section SupportProj

variable {ι K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- The linear projection `π_U : A →ₗ[K] A` onto `span_K {b i | i ∈ supp_b(U)}`. -/
noncomputable def supportProj (b : Module.Basis ι K A) (U : Submodule K A) : A →ₗ[K] A :=
  let P : ι → Prop := fun i ↦ ∃ u ∈ U, i ∈ support b u
  let _ : DecidablePred P := Classical.decPred P
  { toFun := fun x ↦ b.repr.symm (Finsupp.filter P (b.repr x))
    map_add' := fun x y ↦ by rw [map_add, Finsupp.filter_add, map_add]
    map_smul' := fun r x ↦ by rw [map_smul, Finsupp.filter_smul, RingHom.id_apply, map_smul] }

/-- Coordinate evaluation of `supportProj b U x` at any index `i : ι`. -/
@[simp, grind =] theorem repr_supportProj_apply (b : Module.Basis ι K A) (U : Submodule K A)
    (x : A) (i : ι) :
    b.repr (supportProj b U x) i =
      @ite K (∃ u ∈ U, i ∈ support b u) (Classical.propDecidable _) (b.repr x i) 0 := by
  classical
  change b.repr (b.repr.symm (@Finsupp.filter ι K _ (fun i ↦ ∃ u ∈ U, i ∈ support b u)
    (Classical.decPred _) (b.repr x))) i = _
  rw [b.repr.apply_symm_apply, Finsupp.filter_apply]

/-- Evaluation formula for `supportProj`. -/
theorem supportProj_apply (b : Module.Basis ι K A) (U : Submodule K A) (x : A) :
    supportProj b U x =
      @Finset.sum ι A _
        (@Finset.filter ι (fun i : ι ↦ ∃ u ∈ U, i ∈ support b u) (Classical.decPred _)
          (b.repr x).support)
        fun i ↦ b.repr x i • b i := by
  classical
  apply b.repr.injective; ext i; rw [repr_supportProj_apply, map_sum, Finset.sum_apply']
  by_cases hi : ∃ u ∈ U, i ∈ support b u
  · simp only [hi, ↓reduceIte]
    by_cases hix : i ∈ (b.repr x).support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Module.Basis.repr_self, hji]
      · intro hni; exact (hni (Finset.mem_filter.mpr ⟨hix, hi⟩)).elim
    · rw [Finsupp.notMem_support_iff.mp hix]
      exact (Finset.sum_eq_zero fun j hj ↦ by
        have hji : j ≠ i := fun h ↦ hix (h ▸ (Finset.mem_filter.mp hj).1)
        simp [Module.Basis.repr_self, hji]).symm
  · simp only [hi, ↓reduceIte]
    exact (Finset.sum_eq_zero fun j hj ↦ by
      have hji : j ≠ i := fun h ↦ hi (h ▸ (Finset.mem_filter.mp hj).2)
      simp [Module.Basis.repr_self, hji]).symm

/-- For every `u ∈ U`, `supportProj b U u = u`. -/
theorem supportProj_eq_self_of_mem (b : Module.Basis ι K A) {U : Submodule K A} {u : A}
    (hu : u ∈ U) : supportProj b U u = u := by
  classical
  apply b.repr.injective; ext i; rw [repr_supportProj_apply]
  split_ifs with hi
  · rfl
  · by_contra hne; exact hi ⟨u, hu, mem_support_iff.mpr (Ne.symm hne)⟩

/-- For finite `ι`, `supportProj b U x` sums over `support b x` filtered by `submoduleSupport`. -/
theorem supportProj_eq_sum_submoduleSupport [Finite ι] (b : Module.Basis ι K A)
    (U : Submodule K A) (x : A) :
    supportProj b U x =
      @Finset.sum ι A _
        (@Finset.filter ι (· ∈ submoduleSupport b U) (Classical.decPred _) (support b x))
        fun i ↦ b.repr x i • b i := by
  rw [supportProj_apply]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext i
  rw [@Finset.mem_filter _ _ (Classical.decPred _), @Finset.mem_filter _ _ (Classical.decPred _),
    support_def, mem_submoduleSupport_iff]

/-- The support of `x - supportProj b U x` is disjoint from `submoduleSupport b U`. -/
theorem supportProj_sub_disjoint_support [Finite ι] (b : Module.Basis ι K A)
    (U : Submodule K A) (x : A) :
    Disjoint (support b (x - supportProj b U x)) (submoduleSupport b U) := by
  classical
  rw [Finset.disjoint_left]; intro i hi1 hi2
  rw [mem_support_iff, map_sub, Finsupp.sub_apply, repr_supportProj_apply] at hi1
  rw [mem_submoduleSupport_iff] at hi2
  simp only [hi2, ↓reduceIte, sub_self, ne_eq, not_true_eq_false] at hi1

end SupportProj

section SupportProjMul

variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Any two elements of `A` with disjoint supports relative to a natural basis multiply to `0`. -/
theorem mul_eq_zero_of_disjoint_support (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) {x y : A} (hxy : Disjoint (support b x) (support b y)) :
    x * y = 0 := hb.mul_eq_zero_of_disjoint_support hxy

/-- For every `u ∈ U`, `(x - supportProj b U x) * u = 0` and `u * (x - supportProj b U x) = 0`. -/
theorem mul_eq_zero_of_sub_supportProj [Finite ι] (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (U : Submodule K A) (x : A) {u : A} (hu : u ∈ U) :
    (x - supportProj b U x) * u = 0 ∧ u * (x - supportProj b U x) = 0 := by
  have hd : Disjoint (support b (x - supportProj b U x)) (support b u) :=
    Disjoint.mono_right (fun _ hi ↦ mem_submoduleSupport_iff.mpr ⟨u, hu, hi⟩)
      (supportProj_sub_disjoint_support b U x)
  exact ⟨hb.mul_eq_zero_of_disjoint_support hd, hb.mul_eq_zero_of_disjoint_support hd.symm⟩

end SupportProjMul

/-! ### 2. Inductive construction of `N^i(E)` (`eq:cond_soporte`, `eq:def_ni`, `def:super_nilp`) -/

section StepIdealAndSeries

variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- A step generator over an ideal `M`: `w ∉ M`, `w * w ∈ M`, `supp(w)` disjoint from `M`, and
`span{w} ⊔ M` is a two-sided ideal of `A`. -/
def IsStepGenerator (b : Module.Basis ι K A) (M : Ideal K A) (w : A) : Prop :=
  w ∉ M ∧ w * w ∈ M ∧ (∀ i ∈ support b w, ∀ u ∈ M, i ∉ support b u) ∧
    IsTwoSidedIdealSubmodule K ((K ∙ w) ⊔ M.toSubmodule)

/-- Unfolding characterization of `IsStepGenerator`. -/
theorem isStepGenerator_def (b : Module.Basis ι K A) (M : Ideal K A) (w : A) :
    IsStepGenerator b M w = (w ∉ M ∧ w * w ∈ M ∧ (∀ i ∈ support b w, ∀ u ∈ M, i ∉ support b u) ∧
      IsTwoSidedIdealSubmodule K ((K ∙ w) ⊔ M.toSubmodule)) := by rw [IsStepGenerator]

@[simp, grind =] theorem isStepGenerator_iff (b : Module.Basis ι K A) (M : Ideal K A) (w : A) :
    IsStepGenerator b M w ↔ w ∉ M ∧ w * w ∈ M ∧ (∀ i ∈ support b w, ∀ u ∈ M, i ∉ support b u) ∧
      IsTwoSidedIdealSubmodule K ((K ∙ w) ⊔ M.toSubmodule) := by rw [IsStepGenerator]

/-- Equivalence between `IsStepGenerator` and finset disjointness when `ι` is finite. -/
theorem isStepGenerator_iff_disjoint [Finite ι] (b : Module.Basis ι K A) (M : Ideal K A) (w : A) :
    IsStepGenerator b M w ↔
      w ∉ M ∧ w * w ∈ M ∧ Disjoint (support b w) (submoduleSupport b M.toSubmodule) ∧
        IsTwoSidedIdealSubmodule K ((K ∙ w) ⊔ M.toSubmodule) := by
  simp only [isStepGenerator_iff, Finset.disjoint_left, mem_submoduleSupport_iff, not_exists,
    not_and]; rfl

/-- Support disjointness form of `IsStepGenerator` when `ι` is finite. -/
theorem IsStepGenerator.disjoint_support [Finite ι] {b : Module.Basis ι K A} {M : Ideal K A}
    {w : A} (hw : IsStepGenerator b M w) :
    Disjoint (support b w) (submoduleSupport b M.toSubmodule) :=
  ((isStepGenerator_iff_disjoint b M w).mp hw).2.2.1

section StepIdealOps

variable [IsScalarTower K A A] [SMulCommClass K A A]

/-- A nonzero square-zero element spanning a right ideal is a step generator over `⊥`. -/
theorem isStepGenerator_bot {b : Module.Basis ι K A} (hb : IsNaturalBasis b) {w : A}
    (hw0 : w ≠ 0) (hw2 : w * w = 0) (hR : IsRightIdealSubmodule K (K ∙ w)) :
    IsStepGenerator b ⊥ w :=
  (isStepGenerator_iff b ⊥ w).mpr
    ⟨fun h ↦ hw0 (NonAssocAlgebra.Ideal.mem_bot.mp h), NonAssocAlgebra.Ideal.mem_bot.mpr hw2,
     fun _ _ u hu ↦ by simp [NonAssocAlgebra.Ideal.mem_bot.mp hu],
     by rw [Ideal.toSubmodule_bot, sup_bot_eq]
        exact (hb.isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule).mpr hR⟩

private lemma isStepGenerator_mul_disjoint_M {b : Module.Basis ι K A} {M : Ideal K A} {w : A}
    (hw : IsStepGenerator b M w) (hb : IsNaturalBasis b) {u : A} (hu : u ∈ M) :
    w * u = 0 ∧ u * w = 0 := by
  have hd : Disjoint (support b w) (support b u) := Finset.disjoint_left.mpr fun i hi ↦
    ((isStepGenerator_iff b M w).mp hw).2.2.1 i hi u hu
  exact ⟨hb.mul_eq_zero_of_disjoint_support hd, hb.mul_eq_zero_of_disjoint_support hd.symm⟩

/-- Right multiplication of `x ∈ span(b '' supp(w))` by `a : A` lands in `(K ∙ w) ⊔ M`. -/
theorem isStepGenerator_mul_eq_smul_add_mod {b : Module.Basis ι K A} {M : Ideal K A} {w : A}
    (hw : IsStepGenerator b M w) (hb : IsNaturalBasis b) {x : A}
    (hx : x ∈ Submodule.span K (b '' (support b w : Set ι))) (a : A) :
    ∃ c : K, ∃ m ∈ M, x * a = c • w + m := by
  rw [mem_span_image_iff_support_subset] at hx
  have hmem : x * a ∈ (K ∙ w) ⊔ M.toSubmodule := by
    rw [hb.mul_eq_sum_support]; refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    have hmul : b.repr w i • (b i * b i) ∈ (K ∙ w) ⊔ M.toSubmodule :=
      hb.mul_basis_eq_smul_mul_self w i ▸ ((isStepGenerator_iff b M w).mp hw).2.2.2.2 w
        (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton w))) (b i)
    simpa [inv_smul_smul₀ (mem_support_iff.mp (hx hi))] using
      ((K ∙ w) ⊔ M.toSubmodule).smul_mem (b.repr w i)⁻¹ hmul
  rcases Submodule.mem_sup.mp hmem with ⟨z, hz, m, hm, hzm⟩
  rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩; exact ⟨c, m, hm, hzm.symm⟩

private lemma stepIdeal_carrier_isTwoSided (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (M : Ideal K A) (w : A) (hw : IsStepGenerator b M w) :
    IsTwoSidedIdealSubmodule K ((Submodule.span K (b '' (support b w : Set ι)) ⊔ M.toSubmodule) ⊓
      M.toSubmodule.comap (LinearMap.mulRight K w)) := by
  refine (hb.isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule).mpr fun x hx a ↦ ?_
  rcases Submodule.mem_sup.mp hx.1 with ⟨y, hy, m, hm, rfl⟩
  have hma : m * a ∈ M := M.mul_mem_right hm a
  obtain ⟨c, m', hm', hya⟩ := isStepGenerator_mul_eq_smul_add_mod hw hb hy a
  refine ⟨Submodule.mem_sup.mpr ⟨c • w, Submodule.smul_mem _ c
      ((mem_span_image_iff_support_subset b _ w).mpr fun _ hi ↦ hi),
    m' + m * a, M.add_mem hm' hma, by rw [add_mul, hya, add_assoc]⟩, ?_⟩
  change ((y + m) * a) * w ∈ M
  rw [add_mul, hya, add_mul, add_mul, smul_mul_assoc,
    (isStepGenerator_mul_disjoint_M hw hb hm').2,
    (isStepGenerator_mul_disjoint_M hw hb hma).2, add_zero, add_zero]
  exact M.smul_mem c ((isStepGenerator_iff b M w).mp hw).2.1

private noncomputable def stepIdealAux (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (M : Ideal K A) (w : A) (hw : IsStepGenerator b M w) : Ideal K A :=
  Ideal.ofMulMem
    ((Submodule.span K (b '' (support b w : Set ι)) ⊔ M.toSubmodule) ⊓
      M.toSubmodule.comap (LinearMap.mulRight K w))
    (fun a x hx ↦ (stepIdeal_carrier_isTwoSided b hb M w hw).1 a x hx)
    (fun x hx a ↦ (stepIdeal_carrier_isTwoSided b hb M w hw).2 x hx a)

/-- Lifted ideal `{x ∈ span(b '' supp(w)) ⊔ M | x * w ∈ M}` (or `M` if `¬ IsNaturalBasis b`). -/
noncomputable def stepIdeal (b : Module.Basis ι K A) (M : Ideal K A) (w : A)
    (hw : IsStepGenerator b M w) : Ideal K A :=
  @dite (Ideal K A) (IsNaturalBasis b) (Classical.propDecidable _)
    (fun hb ↦ stepIdealAux b hb M w hw) (fun _ ↦ M)

/-- Underlying submodule of `stepIdeal`. -/
theorem toSubmodule_stepIdeal (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (M : Ideal K A) (w : A) (hw : IsStepGenerator b M w) :
    (stepIdeal b M w hw).toSubmodule =
      (Submodule.span K (b '' (support b w : Set ι)) ⊔ M.toSubmodule) ⊓
        M.toSubmodule.comap (LinearMap.mulRight K w) := by
  have h : stepIdeal b M w hw = stepIdealAux b hb M w hw := by rw [stepIdeal]; split_ifs; rfl
  rw [h, stepIdealAux, Ideal.toSubmodule_ofMulMem]

/-- Membership characterization of `stepIdeal`. -/
theorem mem_stepIdeal_iff (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (M : Ideal K A) (w : A) (hw : IsStepGenerator b M w) {x : A} :
    x ∈ stepIdeal b M w hw ↔
      x ∈ Submodule.span K (b '' (support b w : Set ι)) ⊔ M.toSubmodule ∧ x * w ∈ M := by
  rw [← Ideal.mem_toSubmodule, toSubmodule_stepIdeal b hb M w hw]; rfl

/-- `M ≤ stepIdeal b M w hw`. -/
theorem le_stepIdeal (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (M : Ideal K A)
    (w : A) (hw : IsStepGenerator b M w) : M ≤ stepIdeal b M w hw := fun _ hx ↦
  (mem_stepIdeal_iff b hb M w hw).mpr ⟨Submodule.mem_sup_right hx, M.mul_mem_right hx w⟩

/-- `w ∈ stepIdeal b M w hw`. -/
theorem mem_stepIdeal_self (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (M : Ideal K A)
    (w : A) (hw : IsStepGenerator b M w) : w ∈ stepIdeal b M w hw :=
  (mem_stepIdeal_iff b hb M w hw).mpr
    ⟨Submodule.mem_sup_left ((mem_span_image_iff_support_subset b _ w).mpr fun _ hi ↦ hi),
      ((isStepGenerator_iff b M w).mp hw).2.1⟩

/-- The quotient ideal `stepIdeal b M w hw` in `A ⧸ M`, i.e. `I_w / M`. -/
noncomputable def stepQuotientIdeal (b : Module.Basis ι K A) (M : Ideal K A) (w : A)
    (hw : IsStepGenerator b M w) : Ideal K (A ⧸ M) :=
  (stepIdeal b M w hw).mapOfSurjective M.mkQ_surjective

/-- Unfolding characterization of `stepQuotientIdeal`. -/
theorem stepQuotientIdeal_def (b : Module.Basis ι K A) (M : Ideal K A) (w : A)
    (hw : IsStepGenerator b M w) :
    stepQuotientIdeal b M w hw = (stepIdeal b M w hw).mapOfSurjective M.mkQ_surjective := by
  rw [stepQuotientIdeal]

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- Image of `span(b '' supp(w))` under `M.mkQ` equals `span(M.mkQ '' (b '' supp(w)))`. -/
theorem span_mkQ_image_eq_map (b : Module.Basis ι K A) (M : Ideal K A) (w : A) :
    Submodule.span K (M.mkQ '' (b '' (support b w : Set ι))) =
      (Submodule.span K (b '' (support b w : Set ι))).map (Ideal.homToLinearMap M.mkQ) := by
  rw [← Submodule.span_image (Ideal.homToLinearMap M.mkQ), Ideal.homToLinearMap_mkQ]; rfl

private lemma quotient_mkQ_span_isTwoSided (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (M : Ideal K A) (w : A) (hw : IsStepGenerator b M w) :
    IsTwoSidedIdealSubmodule K (Submodule.span K (M.mkQ '' (b '' (support b w : Set ι)))) := by
  have hmk := span_mkQ_image_eq_map b M w
  have hw_in : M.mkQ w ∈ Submodule.span K (M.mkQ '' (b '' (support b w : Set ι))) := hmk ▸
    Submodule.mem_map.mpr ⟨w, (mem_span_image_iff_support_subset b _ w).mpr fun _ hi ↦ hi, rfl⟩
  have hR : IsRightIdealSubmodule K (Submodule.span K (M.mkQ '' (b '' (support b w : Set ι)))) :=
    fun y hy a ↦ by
      obtain ⟨u, rfl⟩ := M.mkQ_surjective a; rw [hmk, Submodule.mem_map] at hy
      rcases hy with ⟨x, hx, rfl⟩
      obtain ⟨c, m, hm, hxu⟩ := isStepGenerator_mul_eq_smul_add_mod hw hb hx u
      change M.mkQ x * M.mkQ u ∈ _
      rw [← map_mul M.mkQ, hxu, map_add, map_smul, M.mkQ_apply, (Ideal.mkQ_eq_zero_iff).mpr hm,
        add_zero]
      exact Submodule.smul_mem _ c hw_in
  exact ⟨fun a y hy ↦ by
    obtain ⟨u, rfl⟩ := M.mkQ_surjective a; obtain ⟨v, rfl⟩ := M.mkQ_surjective y
    rw [← map_mul M.mkQ, hb.comm, map_mul]; exact hR _ hy _, hR⟩

private noncomputable def basicEnvelopeQAux (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (M : Ideal K A) (w : A) (hw : IsStepGenerator b M w) : Ideal K (A ⧸ M) :=
  Ideal.ofMulMem (Submodule.span K (M.mkQ '' (b '' (support b w : Set ι))))
    (fun a x hx ↦ (quotient_mkQ_span_isTwoSided b hb M w hw).1 a x hx)
    (fun x hx a ↦ (quotient_mkQ_span_isTwoSided b hb M w hw).2 x hx a)

/-- Basic envelope `E_w := span_K {M.mkQ (b k) | k ∈ supp(w)}` packaged as an ideal of `A ⧸ M`. -/
noncomputable def basicEnvelopeQ (b : Module.Basis ι K A) (M : Ideal K A) (w : A)
    (hw : IsStepGenerator b M w) : Ideal K (A ⧸ M) :=
  @dite (Ideal K (A ⧸ M)) (IsNaturalBasis b) (Classical.propDecidable _)
    (fun hb ↦ basicEnvelopeQAux b hb M w hw) (fun _ ↦ ⊥)

/-- Underlying submodule of `basicEnvelopeQ`. -/
theorem toSubmodule_basicEnvelopeQ (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (M : Ideal K A) (w : A) (hw : IsStepGenerator b M w) :
    (basicEnvelopeQ b M w hw).toSubmodule =
      Submodule.span K (M.mkQ '' (b '' (support b w : Set ι))) := by
  have h : basicEnvelopeQ b M w hw = basicEnvelopeQAux b hb M w hw := by
    rw [basicEnvelopeQ]; split_ifs; rfl
  rw [h, basicEnvelopeQAux, Ideal.toSubmodule_ofMulMem]

/-- The quotient class `M.mkQ w` belongs to `basicEnvelopeQ b M w hw`. -/
theorem mem_basicEnvelopeQ_w (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (M : Ideal K A) (w : A) (hw : IsStepGenerator b M w) :
    M.mkQ w ∈ basicEnvelopeQ b M w hw := by
  rw [← Ideal.mem_toSubmodule, toSubmodule_basicEnvelopeQ b hb, span_mkQ_image_eq_map]
  exact Submodule.mem_map.mpr ⟨w, (mem_span_image_iff_support_subset b _ w).mpr fun _ hi ↦ hi, rfl⟩

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private lemma quotient_mkQ_basis_linearIndep {b : Module.Basis ι K A} {M : Ideal K A} {w : A}
    (hw : IsStepGenerator b M w) :
    LinearIndependent K (fun k : support b w ↦ M.mkQ (b k.1)) := by
  rw [linearIndependent_iff']; intro s g hsum i hi
  have hmem : (∑ k ∈ s, g k • b k.1) ∈ M := by
    rw [← Ideal.mkQ_eq_zero_iff, map_sum]; simpa only [map_smul] using hsum
  have hdisj := ((isStepGenerator_iff b M w).mp hw).2.2.1 i.1 i.2 _ hmem
  rw [mem_support_iff, not_not, map_sum, Finset.sum_apply', Finset.sum_eq_single i] at hdisj
  · simpa using hdisj
  · intro k _ hki; simp [Subtype.coe_ne_coe.mpr hki.symm]
  · intro hni; exact (hni hi).elim

/-- **Γ-case characterization**: if `M.mkQ w ∈ annihilator K (A ⧸ M)`, then
`∀ k ∈ supp(w), b k * b k ∈ M` and `stepIdeal b M w hw = span {b k | k ∈ supp(w)} ⊔ M`. -/
theorem stepIdeal_eq_span_of_mem_ann (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (M : Ideal K A) (w : A) (hw : IsStepGenerator b M w)
    (hann : M.mkQ w ∈ annihilator K (A ⧸ M)) :
    (∀ k ∈ support b w, b k * b k ∈ M) ∧
    (stepIdeal b M w hw).toSubmodule =
      Submodule.span K (b '' (support b w : Set ι)) ⊔ M.toSubmodule := by
  have hbk : ∀ k ∈ support b w, b k * b k ∈ M := fun k hk ↦ by
    have hmul : b.repr w k • (b k * b k) ∈ M := by
      rw [← Ideal.mkQ_eq_zero_iff, map_smul]; change M.mkQ (b.repr w k • (b k * b k)) = 0
      rw [← hb.mul_basis_eq_smul_mul_self w k, map_mul]
      exact (mem_annihilator_iff.mp hann (M.mkQ (b k))).1
    simpa [inv_smul_smul₀ (mem_support_iff.mp hk)] using M.smul_mem (b.repr w k)⁻¹ hmul
  refine ⟨hbk, le_antisymm (by rw [toSubmodule_stepIdeal b hb M w hw]; exact inf_le_left)
    (sup_le (Submodule.span_le.mpr ?_) (le_stepIdeal b hb M w hw))⟩
  rintro _ ⟨k, hk, rfl⟩
  refine (mem_stepIdeal_iff b hb M w hw).mpr
    ⟨Submodule.mem_sup_left (Submodule.subset_span ⟨k, hk, rfl⟩), ?_⟩
  rw [hb.comm, hb.mul_basis_eq_smul_mul_self]; exact M.smul_mem _ (hbk k hk)

/-- Quotient form of the `Γ`-case: `(stepQuotientIdeal b M w hw).toSubmodule` equals
`⨆ k ∈ support b w, K ∙ M.mkQ (b k)` and lies inside `annihilatorIdeal K (A ⧸ M)`. -/
theorem stepIdeal_quotient_eq_span_of_mem_ann (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (M : Ideal K A) (w : A) (hw : IsStepGenerator b M w)
    (hann : M.mkQ w ∈ annihilator K (A ⧸ M)) :
    (stepQuotientIdeal b M w hw).toSubmodule = ⨆ k ∈ support b w, K ∙ M.mkQ (b k) ∧
    stepQuotientIdeal b M w hw ≤ annihilatorIdeal K (A ⧸ M) := by
  have hspec := stepIdeal_eq_span_of_mem_ann b hb M w hw hann
  have hsub : (stepQuotientIdeal b M w hw).toSubmodule =
      Submodule.span K (M.mkQ '' (b '' (support b w : Set ι))) := by
    rw [stepQuotientIdeal, Ideal.toSubmodule_mapOfSurjective, hspec.2, Submodule.map_sup,
      show M.toSubmodule.map (Ideal.homToLinearMap M.mkQ) = ⊥ from
        le_bot_iff.mp fun _ ⟨_, hx, hxy⟩ ↦ hxy ▸ (Ideal.mkQ_eq_zero_iff).mpr hx,
      sup_bot_eq, ← span_mkQ_image_eq_map]
  refine ⟨hsub.trans (le_antisymm (Submodule.span_le.mpr fun _ ⟨_, ⟨k, hk, rfl⟩, h⟩ ↦
      h ▸ Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hk
        (Submodule.subset_span (Set.mem_singleton _))))
    (iSup₂_le fun k hk ↦ (Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.subset_span ⟨b k, ⟨k, hk, rfl⟩, rfl⟩))), ?_⟩
  intro y hy; change y ∈ (stepQuotientIdeal b M w hw).toSubmodule at hy; rw [hsub] at hy
  rw [← Ideal.mem_toSubmodule, toSubmodule_annihilatorIdeal, mem_annihilator_iff]
  intro a; obtain ⟨u, rfl⟩ := M.mkQ_surjective a
  induction hy using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    have hmk : M.mkQ (b k) * M.mkQ u = 0 := by
      rw [← map_mul M.mkQ, Ideal.mkQ_eq_zero_iff, hb.comm, hb.mul_basis_eq_smul_mul_self]
      exact M.smul_mem _ (hspec.1 k hk)
    exact ⟨hmk, by rw [← map_mul M.mkQ, hb.comm, map_mul, hmk]⟩
  | zero => exact ⟨zero_mul _, mul_zero _⟩
  | add _ _ _ _ ha hb' =>
    exact ⟨by rw [add_mul, ha.1, hb'.1, add_zero], by rw [mul_add, ha.2, hb'.2, add_zero]⟩
  | smul r _ _ ha =>
    exact ⟨by rw [smul_mul_assoc, ha.1, smul_zero], by rw [mul_smul_comm, ha.2, smul_zero]⟩

private lemma basicEnvelopeQ_eq_map_and_natBasis (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (M : Ideal K A) (w : A) (hw : IsStepGenerator b M w) :
    let E_w := basicEnvelopeQ b M w hw
    ∃ c : Module.Basis (support b w) K E_w,
      IsNaturalBasis c ∧ (∀ k : support b w, (c k : A ⧸ M) = M.mkQ (b k.1)) := by
  intro E_w
  have hmem_k : ∀ k : support b w, M.mkQ (b k.1) ∈ E_w := fun k ↦ by
    rw [← Ideal.mem_toSubmodule, toSubmodule_basicEnvelopeQ b hb]
    exact Submodule.subset_span ⟨b k.1, ⟨k.1, k.2, rfl⟩, rfl⟩
  have hli : LinearIndependent K (fun k : support b w ↦ (⟨M.mkQ (b k.1), hmem_k k⟩ : E_w)) :=
    LinearIndependent.of_comp (Ideal.homToLinearMap E_w.subtype) (quotient_mkQ_basis_linearIndep hw)
  have hsp : ⊤ ≤ Submodule.span K (Set.range fun k : support b w ↦
      (⟨M.mkQ (b k.1), hmem_k k⟩ : E_w)) := by
    rintro ⟨z, hz⟩ _; change z ∈ E_w.toSubmodule at hz; rw [toSubmodule_basicEnvelopeQ b hb] at hz
    have haux : ∀ z ∈ Submodule.span K (M.mkQ '' (b '' (support b w : Set ι))),
        ∃ h : z ∈ E_w, (⟨z, h⟩ : E_w) ∈ Submodule.span K
          (Set.range fun k : support b w ↦ (⟨M.mkQ (b k.1), hmem_k k⟩ : E_w)) := by
      intro z hz'; induction hz' using Submodule.span_induction with
      | mem _ h => rcases h with ⟨_, ⟨k, hk, rfl⟩, rfl⟩
                   exact ⟨hmem_k ⟨k, hk⟩, Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩⟩
      | zero => exact ⟨E_w.zero_mem, Submodule.zero_mem _⟩
      | add _ _ _ _ ha hb' => exact ⟨E_w.add_mem ha.1 hb'.1, Submodule.add_mem _ ha.2 hb'.2⟩
      | smul r _ _ ha => exact ⟨E_w.smul_mem r ha.1, Submodule.smul_mem _ r ha.2⟩
    exact (haux z hz).2
  let c : Module.Basis (support b w) K E_w := Module.Basis.mk hli hsp
  have hc_apply : ∀ k : support b w, (c k : A ⧸ M) = M.mkQ (b k.1) := fun k ↦ by simp [c]
  refine ⟨c, fun k₁ k₂ hne ↦ Subtype.ext ?_, hc_apply⟩
  change (c k₁ : A ⧸ M) * (c k₂ : A ⧸ M) = 0
  rw [hc_apply, hc_apply, ← map_mul M.mkQ, hb k₁.1 k₂.1 (Subtype.coe_ne_coe.mpr hne), map_zero]

/-- **Γ̄-case part 1**: `basicEnvelopeQ b M w hw` is a basic ideal of `A ⧸ M` relative to a natural
basis extending `{M.mkQ (b k) | k ∈ supp(w)}`. -/
theorem isBasicIdeal_quotient_of_notMem_ann (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (M : Ideal K A) (w : A) (hw : IsStepGenerator b M w) :
    ∃ (B₀ : Set (A ⧸ M)) (bQ : Module.Basis B₀ K (A ⧸ M)),
      IsNaturalBasis bQ ∧ IsBasicIdeal bQ (basicEnvelopeQ b M w hw) := by
  classical
  let E_w := basicEnvelopeQ b M w hw
  let S₀ : Set (A ⧸ M) := M.mkQ '' (b '' (support b w : Set ι))
  let R : Set (A ⧸ M) := M.mkQ '' (b '' (Set.univ : Set ι))
  have hS₀_sub : S₀ ⊆ R := Set.image_mono (Set.image_mono (Set.subset_univ _))
  have hli_S₀ : LinearIndepOn K id S₀ :=
    (show Set.range (fun k : support b w ↦ M.mkQ (b k.1)) = S₀ by ext y; simp [S₀]) ▸
      (quotient_mkQ_basis_linearIndep hw).linearIndepOn_id
  let B₀ := hli_S₀.extend hS₀_sub
  have hsp_ext : ⊤ ≤ Submodule.span K (Set.range fun v : B₀ ↦ (v : A ⧸ M)) := by
    rw [Subtype.range_coe, hli_S₀.span_extend_eq_span hS₀_sub]
    intro y _; obtain ⟨x, rfl⟩ := M.mkQ_surjective y
    have hmap : M.mkQ x ∈ (Submodule.span K (b '' (Set.univ : Set ι))).map
        (Ideal.homToLinearMap M.mkQ) :=
      Submodule.mem_map.mpr ⟨x, by rw [Set.image_univ, b.span_eq]; exact Submodule.mem_top, rfl⟩
    rw [← Submodule.span_image] at hmap
    exact Submodule.span_mono (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩) hmap
  let bQ : Module.Basis B₀ K (A ⧸ M) :=
    Module.Basis.mk (hli_S₀.linearIndepOn_extend hS₀_sub).linearIndependent hsp_ext
  have hbQ_apply : ∀ v : B₀, bQ v = (v : A ⧸ M) := fun v ↦ by simp [bQ]
  have hbQ_nat : IsNaturalBasis bQ := fun v₁ v₂ hv ↦ by
    rw [hbQ_apply, hbQ_apply]
    obtain ⟨_, ⟨i, _, rfl⟩, hi⟩ := hli_S₀.extend_subset hS₀_sub v₁.2
    obtain ⟨_, ⟨j, _, rfl⟩, hj⟩ := hli_S₀.extend_subset hS₀_sub v₂.2
    rw [← hi, ← hj, ← map_mul M.mkQ,
      hb i j (fun heq ↦ hv (Subtype.ext (by rw [← hi, ← hj, heq]))), map_zero]
  refine ⟨B₀, bQ, hbQ_nat, (isBasicIdeal_iff_eq_span_image bQ hbQ_nat E_w).mpr
    ⟨{v : B₀ | v.1 ∈ S₀}, ?_⟩⟩
  rw [toSubmodule_basicEnvelopeQ b hb]; refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_le.mpr fun _ ⟨v, hv, heq⟩ ↦ heq ▸ hbQ_apply v ▸ Submodule.subset_span hv)
  rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨⟨M.mkQ (b k),
    hli_S₀.subset_extend hS₀_sub ⟨b k, ⟨k, hk, rfl⟩, rfl⟩⟩, ⟨b k, ⟨k, hk, rfl⟩, rfl⟩, hbQ_apply _⟩

private lemma exists_basis_mul_notMem_of_notMem_ann (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (M : Ideal K A) (w : A) (hnann : M.mkQ w ∉ annihilator K (A ⧸ M)) :
    ∃ k ∈ support b w, M.mkQ (b k * b k) ≠ 0 := by
  by_contra hnone; push Not at hnone; apply hnann; rw [mem_annihilator_iff]; intro a
  obtain ⟨u, rfl⟩ := M.mkQ_surjective a
  have hmw : M.mkQ w * M.mkQ u = 0 := by
    rw [← map_mul M.mkQ, Ideal.mkQ_eq_zero_iff, hb.mul_eq_sum_support]
    exact M.toSubmodule.sum_mem fun k hk ↦ M.toSubmodule.smul_mem _
      (Ideal.mkQ_eq_zero_iff.mp (hnone k hk))
  exact ⟨hmw, by rw [← map_mul M.mkQ, hb.comm, map_mul, hmw]⟩

/-- The square of `basicEnvelopeQ b M w hw` is contained in `K ∙ M.mkQ w`. -/
theorem squareSubmodule_basicEnvelopeQ_le (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (M : Ideal K A) (w : A) (hw : IsStepGenerator b M w) :
    squareSubmodule K (basicEnvelopeQ b M w hw) ≤
      K ∙ (⟨M.mkQ w, mem_basicEnvelopeQ_w b hb M w hw⟩ : basicEnvelopeQ b M w hw) := by
  rw [squareSubmodule_def, mulSubmodule_le_iff]; rintro ⟨x, hx⟩ _ ⟨y, _⟩ _
  change x ∈ (basicEnvelopeQ b M w hw).toSubmodule at hx
  rw [toSubmodule_basicEnvelopeQ b hb, span_mkQ_image_eq_map, Submodule.mem_map] at hx
  rcases hx with ⟨x', hx', rfl⟩; obtain ⟨u, rfl⟩ := M.mkQ_surjective y
  obtain ⟨c₀, m, hm, hxm⟩ := isStepGenerator_mul_eq_smul_add_mod hw hb hx' u
  exact Submodule.mem_span_singleton.mpr ⟨c₀, Subtype.ext (by
    change c₀ • M.mkQ w = M.mkQ (x' * u)
    rw [hxm, map_add, map_smul, M.mkQ_apply, (Ideal.mkQ_eq_zero_iff).mpr hm, add_zero])⟩

/-- **Γ̄-case part 2**: if `M.mkQ w ∉ annihilator K (A ⧸ M)`, then `E_w` belongs to `𝒯_K`. -/
theorem isFamilyT_quotient_of_notMem_ann (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (M : Ideal K A) (w : A) (hw : IsStepGenerator b M w)
    (hnann : M.mkQ w ∉ annihilator K (A ⧸ M)) :
    IsFamilyT K (basicEnvelopeQ b M w hw) := by
  classical
  let E_w := basicEnvelopeQ b M w hw
  obtain ⟨c, hc_nat, hc_apply⟩ := basicEnvelopeQ_eq_map_and_natBasis b hb M w hw
  let wQ : E_w := ⟨M.mkQ w, mem_basicEnvelopeQ_w b hb M w hw⟩
  have hwQ_ne : wQ ≠ 0 := fun h0 ↦
    ((isStepGenerator_iff b M w).mp hw).1 (Ideal.mkQ_eq_zero_iff.mp (congrArg Subtype.val h0))
  have hwQ_sq : wQ * wQ = 0 := Subtype.ext (by
    change M.mkQ w * M.mkQ w = 0
    rw [← map_mul M.mkQ, Ideal.mkQ_eq_zero_iff]; exact ((isStepGenerator_iff b M w).mp hw).2.1)
  have hsq_le := squareSubmodule_basicEnvelopeQ_le b hb M w hw
  obtain ⟨k₀, hk₀, hbk₀⟩ := exists_basis_mul_notMem_of_notMem_ann b hb M w hnann
  rcases Submodule.mem_span_singleton.mp (hsq_le (mul_mem_squareSubmodule (c ⟨k₀, hk₀⟩) _)) with
    ⟨t, ht⟩
  have ht0 : t ≠ 0 := fun h0 ↦ hbk₀ <| by
    have h1 := congrArg Subtype.val ht; rw [h0, zero_smul] at h1
    change 0 = (c ⟨k₀, hk₀⟩ : A ⧸ M) * (c ⟨k₀, hk₀⟩ : A ⧸ M) at h1
    rw [hc_apply, ← map_mul M.mkQ] at h1; exact h1.symm
  have hsq_eq : squareSubmodule K E_w = K ∙ wQ := le_antisymm hsq_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by
      rw [show wQ = t⁻¹ • (c ⟨k₀, hk₀⟩ * c ⟨k₀, hk₀⟩) by
        rw [← ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]]
      exact Submodule.smul_mem _ _ (mul_mem_squareSubmodule _ _))))
  have hSolv : NonAssocAlgebra.IsSolvable K E_w := ⟨2, by
    rw [show (2 : ℕ) = 1 + 1 by rfl, derivedSeries_succ, derivedSeries_one, eq_bot_iff,
      mulSubmodule_le_iff]
    rintro x hx y hy; rw [hsq_eq, Submodule.mem_span_singleton] at hx hy
    rcases hx with ⟨_, rfl⟩; rcases hy with ⟨_, rfl⟩
    rw [smul_mul_smul_comm, hwQ_sq, smul_zero, Submodule.mem_bot]⟩
  have hNotNilp : ¬ NonAssocAlgebra.IsNilpotent K E_w := fun hnil ↦ by
    obtain ⟨m, hm1, hm⟩ := hnil.isRightNilpotent
    have hr₀ : b.repr w k₀ * t ≠ 0 := mul_ne_zero (mem_support_iff.mp hk₀) ht0
    have hmul_eq : wQ * c ⟨k₀, hk₀⟩ = (b.repr w k₀ * t) • wQ := Subtype.ext <| by
      change (wQ : A ⧸ M) * (c ⟨k₀, hk₀⟩ : A ⧸ M) = ((b.repr w k₀ * t) • wQ : A ⧸ M)
      have ht_val : M.mkQ (b k₀ * b k₀) = t • M.mkQ w := by
        simpa [hc_apply, map_mul] using (congrArg Subtype.val ht).symm
      rw [hc_apply, ← map_mul M.mkQ, hb.mul_basis_eq_smul_mul_self w k₀, map_smul, ht_val,
        smul_smul]
    have hw_rp : ∀ r ≥ 1, wQ ∈ rightPower K E_w r := fun r hr ↦ by
      induction r with
      | zero => omega
      | succ r ih =>
        rcases r with _ | r
        · rw [rightPower_one]; exact Submodule.mem_top
        · rw [rightPower_succ K E_w (by omega)]
          exact (Subtype.ext (inv_smul_smul₀ hr₀ (M.mkQ w)) :
              (b.repr w k₀ * t)⁻¹ • ((b.repr w k₀ * t) • wQ) = wQ) ▸
            Submodule.smul_mem _ _
              (hmul_eq ▸ mul_mem_mulSubmodule (ih (by omega)) Submodule.mem_top)
    exact hwQ_ne ((Submodule.mem_bot K).mp (hm ▸ hw_rp m hm1))
  exact (isFamilyT_iff K E_w).mpr
    ⟨IsEvolutionAlgebra.of_basis c hc_nat, hSolv, hNotNilp,
      by rw [hsq_eq]; exact finrank_span_singleton hwQ_ne⟩

/-- **Γ̄-case part 3 (`eq:def_ni`)**: if `M.mkQ w ∉ annihilator K (A ⧸ M)` and `ι` is finite,
then `stepQuotientIdeal b M w hw` equals the image of `nilradical K (basicEnvelopeQ b M w hw)`. -/
theorem stepIdeal_map_mkQ_of_notMem_ann [Finite ι] (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (M : Ideal K A) (w : A) (hw : IsStepGenerator b M w)
    (hnann : M.mkQ w ∉ annihilator K (A ⧸ M)) :
    (stepQuotientIdeal b M w hw).toSubmodule =
      (nilradical K (basicEnvelopeQ b M w hw)).toSubmodule.map
        (Ideal.homToLinearMap (basicEnvelopeQ b M w hw).subtype) := by
  classical
  let E_w := basicEnvelopeQ b M w hw
  have hT : IsFamilyT K E_w := isFamilyT_quotient_of_notMem_ann b hb M w hw hnann
  obtain ⟨c, _, _⟩ := basicEnvelopeQ_eq_map_and_natBasis b hb M w hw
  have : FiniteDimensional K E_w := Module.Finite.of_basis c
  rw [← lem_annvsnilrad (K := K) (A := E_w) hT]
  let wQ : E_w := ⟨M.mkQ w, mem_basicEnvelopeQ_w b hb M w hw⟩
  have hwQ_ne : wQ ≠ 0 := fun h0 ↦
    ((isStepGenerator_iff b M w).mp hw).1 (Ideal.mkQ_eq_zero_iff.mp (congrArg Subtype.val h0))
  have hsq_eq : squareSubmodule K E_w = K ∙ wQ := Submodule.eq_of_le_of_finrank_eq
    (squareSubmodule_basicEnvelopeQ_le b hb M w hw)
    (by rw [((isFamilyT_iff K E_w).mp hT).2.2.2, finrank_span_singleton hwQ_ne])
  ext y; obtain ⟨u, rfl⟩ := M.mkQ_surjective y
  rw [stepQuotientIdeal, Ideal.toSubmodule_mapOfSurjective, Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, hxu⟩; change x ∈ stepIdeal b M w hw at hx
    rcases Submodule.mem_sup.mp ((mem_stepIdeal_iff b hb M w hw).mp hx).1 with
      ⟨z, hz, m, hm, rfl⟩
    have hz_in : M.mkQ z ∈ E_w := by
      rw [← Ideal.mem_toSubmodule, toSubmodule_basicEnvelopeQ b hb, span_mkQ_image_eq_map]
      exact Submodule.mem_map.mpr ⟨z, hz, rfl⟩
    have hzw : z * w ∈ M := by
      have h := ((mem_stepIdeal_iff b hb M w hw).mp hx).2
      simpa [add_mul, (isStepGenerator_mul_disjoint_M hw hb hm).2] using h
    refine ⟨⟨M.mkQ z, hz_in⟩, ?_, ?_⟩
    · rw [mem_annOfSquareSubmodule_iff, hsq_eq]; rintro _ h
      rcases Submodule.mem_span_singleton.mp h with ⟨_, rfl⟩
      have h1 : (⟨M.mkQ z, hz_in⟩ : E_w) * wQ = 0 := Subtype.ext (by
        change M.mkQ z * M.mkQ w = 0; rw [← map_mul M.mkQ, Ideal.mkQ_eq_zero_iff]; exact hzw)
      have h2 : wQ * (⟨M.mkQ z, hz_in⟩ : E_w) = 0 := Subtype.ext (by
        change M.mkQ w * M.mkQ z = 0
        rw [← map_mul M.mkQ, hb.comm, Ideal.mkQ_eq_zero_iff]; exact hzw)
      exact ⟨by rw [mul_smul_comm, h1, smul_zero], by rw [smul_mul_assoc, h2, smul_zero]⟩
    · change M.mkQ z + M.mkQ m = M.mkQ u at hxu
      rwa [(Ideal.mkQ_eq_zero_iff).mpr hm, add_zero] at hxu
  · rintro ⟨⟨zQ, hzE⟩, hzann, hzx⟩; change zQ ∈ E_w.toSubmodule at hzE
    rw [toSubmodule_basicEnvelopeQ b hb, span_mkQ_image_eq_map, Submodule.mem_map] at hzE
    rcases hzE with ⟨x, hx, hxz⟩
    have hzxw : x * w ∈ M := by
      rw [← Ideal.mkQ_eq_zero_iff, map_mul]
      have h1 := congrArg Subtype.val ((mem_annOfSquareSubmodule_iff.mp hzann) wQ
        (hsq_eq ▸ Submodule.subset_span (Set.mem_singleton wQ))).1
      change M.mkQ x * M.mkQ w = 0; simpa [show M.mkQ x = zQ from hxz] using h1
    refine ⟨x, (mem_stepIdeal_iff b hb M w hw).mpr ⟨Submodule.mem_sup_left hx, hzxw⟩, ?_⟩
    change M.mkQ x = M.mkQ u; simpa [show M.mkQ x = zQ from hxz] using hzx

end StepIdealOps

section SeriesDefs

variable [IsScalarTower K A A] [SMulCommClass K A A]

/-- One inductive step of the `E`-supersolvable nilpotent series over an ideal `M`. -/
noncomputable def supersolvableStep (b : Module.Basis ι K A) (M : Ideal K A) : Ideal K A :=
  M ⊔ sSup {I : Ideal K A | ∃ (w : A) (hw : IsStepGenerator b M w), I = stepIdeal b M w hw}

/-- Unfolding characterization of `supersolvableStep`. -/
theorem supersolvableStep_def (b : Module.Basis ι K A) (M : Ideal K A) :
    supersolvableStep b M =
      M ⊔ sSup {I : Ideal K A | ∃ (w : A) (hw : IsStepGenerator b M w), I = stepIdeal b M w hw} :=
  by rw [supersolvableStep]

/-- **Definition `def:super_nilp`**: the `E`-supersolvable nilpotent series `N^i(E)`. -/
noncomputable def supersolvableSeries (b : Module.Basis ι K A) : ℕ → Ideal K A
  | 0 => ⊥
  | n + 1 => supersolvableStep b (supersolvableSeries b n)

@[simp, grind =] theorem supersolvableSeries_zero (b : Module.Basis ι K A) :
    supersolvableSeries b 0 = ⊥ := by rw [supersolvableSeries]

@[simp, grind =] theorem supersolvableSeries_succ (b : Module.Basis ι K A) (n : ℕ) :
    supersolvableSeries b (n + 1) = supersolvableStep b (supersolvableSeries b n) := by
  rw [supersolvableSeries]

/-- `stepIdeal b M w hw ≤ supersolvableStep b M`. -/
theorem stepIdeal_le_supersolvableStep (b : Module.Basis ι K A) (M : Ideal K A) (w : A)
    (hw : IsStepGenerator b M w) : stepIdeal b M w hw ≤ supersolvableStep b M := by
  rw [supersolvableStep_def]; exact le_trans (le_sSup (⟨w, hw, rfl⟩ : _)) le_sup_right

/-- The `E`-supersolvable nilpotent series is monotone increasing. -/
theorem supersolvableSeries_mono (b : Module.Basis ι K A) : Monotone (supersolvableSeries b) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [supersolvableSeries_succ, supersolvableStep_def]; exact le_sup_left

/-- Once `N^r(E) = N^{r+1}(E)`, the series is constant for all `m ≥ r`. -/
theorem supersolvableSeries_eq_of_succ_eq (b : Module.Basis ι K A) {r : ℕ}
    (hstab : supersolvableSeries b r = supersolvableSeries b (r + 1)) :
    ∀ m ≥ r, supersolvableSeries b m = supersolvableSeries b r := by
  intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, supersolvableSeries_succ, ih, ← supersolvableSeries_succ, ← hstab]

/-- In a finite-dimensional algebra, `supersolvableSeries b` stabilizes at some `r ≥ 1`. -/
theorem exists_supersolvableSeries_stabilizes [FiniteDimensional K A] (b : Module.Basis ι K A) :
    ∃ r ≥ 1, ∀ m ≥ r, supersolvableSeries b m = supersolvableSeries b r := by
  suffices h : ∃ r ≥ 1, supersolvableSeries b r = supersolvableSeries b (r + 1) from
    let ⟨r, hr, hstab⟩ := h; ⟨r, hr, supersolvableSeries_eq_of_succ_eq b hstab⟩
  by_contra hnot; push Not at hnot
  have hlt : ∀ k ≥ 1,
      Module.finrank K (supersolvableSeries b k).toSubmodule <
        Module.finrank K (supersolvableSeries b (k + 1)).toSubmodule := fun k hk ↦
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (supersolvableSeries_mono b (Nat.le_succ k))
      fun heq ↦ hnot k hk (Ideal.toSubmodule_injective heq))
  have hgrow : ∀ d : ℕ, d ≤ Module.finrank K (supersolvableSeries b (d + 1)).toSubmodule := by
    intro d; induction d with
    | zero => omega
    | succ d ih => have := hlt (d + 1) (by omega); omega
  have h1 := hgrow (Module.finrank K A + 1)
  have h2 : Module.finrank K (supersolvableSeries b (Module.finrank K A + 1 + 1)).toSubmodule ≤
      Module.finrank K A := Submodule.finrank_le _
  omega

/-- Every 1-dimensional abelian ideal belongs to `N^1(E)`, hence `Asoc₁(A) ≤ N^1(E)`. -/
theorem oneDimAbelianSocle_le_supersolvableSeries_one (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) : oneDimAbelianSocle K A ≤ supersolvableSeries b 1 := by
  rw [oneDimAbelianSocle_def, supersolvableSeries_succ, supersolvableSeries_zero]
  refine sSup_le fun L ⟨hLab, hLdim⟩ ↦ ?_
  have : FiniteDimensional K L.toSubmodule :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank K L.toSubmodule)
  obtain ⟨w, hwL, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦ by
    have h0 : Module.finrank K (⊥ : Submodule K A) = 0 := finrank_bot K A
    rw [← hbot, hLdim] at h0; omega
  have hsp : K ∙ w = L.toSubmodule := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwL))
    (by rw [hLdim, finrank_span_singleton hw0])
  have hw_gen := isStepGenerator_bot (b := b) hb hw0 (hLab w hwL w hwL) (hsp ▸ L.2.2)
  refine le_trans (fun x hx ↦ ?_) (stepIdeal_le_supersolvableStep b ⊥ w hw_gen)
  change x ∈ L.toSubmodule at hx; rw [← hsp, Submodule.mem_span_singleton] at hx
  rcases hx with ⟨c, rfl⟩
  exact (stepIdeal b ⊥ w hw_gen).smul_mem c (mem_stepIdeal_self b hb ⊥ w hw_gen)

/-- `ann(E) ≤ N^1(E)` in any evolution algebra. -/
theorem annihilatorIdeal_le_supersolvableSeries_one
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    annihilatorIdeal K A ≤ supersolvableSeries b 1 := by
  change (annihilatorIdeal K A).toSubmodule ≤ (supersolvableSeries b 1).toSubmodule
  rw [toSubmodule_annihilatorIdeal, annihilator_eq_span_mul_self_eq_zero K A b hb,
    Submodule.span_le]
  rintro _ ⟨i, hi, rfl⟩; rw [Set.mem_ofPred_eq] at hi
  have hbi : ∀ a : A, b i * a = 0 ∧ a * b i = 0 := fun a ↦
    let h1 : a * b i = 0 := by rw [hb.mul_basis_eq_smul_mul_self, hi, smul_zero]
    ⟨hb.comm (b i) a ▸ h1, h1⟩
  let L : Ideal K A := Ideal.ofMulMem (K ∙ b i)
    (fun a _ hy ↦ by
      rcases Submodule.mem_span_singleton.mp hy with ⟨_, rfl⟩
      rw [mul_smul_comm, (hbi a).2, smul_zero]; exact Submodule.zero_mem _)
    (fun _ hy a ↦ by
      rcases Submodule.mem_span_singleton.mp hy with ⟨_, rfl⟩
      rw [smul_mul_assoc, (hbi a).1, smul_zero]; exact Submodule.zero_mem _)
  exact oneDimAbelianSocle_le_supersolvableSeries_one b hb
    ((le_sSup ⟨fun x hx y _ ↦ by
        change x ∈ K ∙ b i at hx; rcases Submodule.mem_span_singleton.mp hx with ⟨_, rfl⟩
        rw [smul_mul_assoc, (hbi y).1, smul_zero],
      by change Module.finrank K (K ∙ b i) = 1; exact finrank_span_singleton (b.ne_zero i)⟩ :
      L ≤ oneDimAbelianSocle K A) (Submodule.subset_span (Set.mem_singleton (b i))))

end SeriesDefs

end StepIdealAndSeries

/-! ### 3. Relative supersolvability and nilpotency (`prop:nilp_super`) -/

section NilpSuper

variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private lemma mapBasicSubideal_isTwoSided (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    {I : Ideal K A} (hIb : IsBasicIdeal b I) (J : Ideal K I) :
    IsTwoSidedIdealSubmodule K (J.toSubmodule.map (Ideal.homToLinearMap I.subtype)) := by
  obtain ⟨S, hS⟩ := (isBasicIdeal_iff_eq_span_image b hb I).mp hIb
  refine (hb.isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule).mpr fun y hy a ↦ ?_
  rcases Submodule.mem_map.mp hy with ⟨x, hxJ, rfl⟩
  change (x : A) * a ∈ J.toSubmodule.map (Ideal.homToLinearMap I.subtype)
  rw [hb.mul_eq_sum_support]; refine Submodule.sum_mem _ fun i hi ↦ ?_
  have hiS : i ∈ S := (mem_span_image_iff_support_subset b S x.1).mp (hS ▸ x.2) hi
  have hbiI : b i ∈ I := by
    rw [← Ideal.mem_toSubmodule, hS]; exact Submodule.subset_span ⟨i, hiS, rfl⟩
  have hmul : x * ⟨b i, hbiI⟩ ∈ J := J.mul_mem_right hxJ ⟨b i, hbiI⟩
  have hval : ((x * ⟨b i, hbiI⟩ : I) : A) = b.repr x.1 i • (b i * b i) := by
    change x.1 * b i = _; exact hb.mul_basis_eq_smul_mul_self x.1 i
  rw [show (b.repr x.1 i * b.repr a i) • (b i * b i) =
      b.repr a i • ((x * ⟨b i, hbiI⟩ : I) : A) by rw [hval, smul_smul, mul_comm]]
  exact Submodule.smul_mem _ _ (Submodule.mem_map.mpr ⟨x * ⟨b i, hbiI⟩, hmul, rfl⟩)

/-- For a basic ideal `I` of an evolution algebra `A` and an ideal `J : Ideal K I`, the image
of `J` in `A` is a two-sided ideal of `A`. -/
def mapBasicSubideal (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    {I : Ideal K A} (hIb : IsBasicIdeal b I) (J : Ideal K I) : Ideal K A :=
  Ideal.ofMulMem (J.toSubmodule.map (Ideal.homToLinearMap I.subtype))
    (fun a x hx ↦ (mapBasicSubideal_isTwoSided b hb hIb J).1 a x hx)
    (fun x hx a ↦ (mapBasicSubideal_isTwoSided b hb hIb J).2 x hx a)

@[simp, grind =] theorem toSubmodule_mapBasicSubideal (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) {I : Ideal K A} (hIb : IsBasicIdeal b I) (J : Ideal K I) :
    (mapBasicSubideal b hb hIb J).toSubmodule =
      J.toSubmodule.map (Ideal.homToLinearMap I.subtype) := by
  rw [mapBasicSubideal, Ideal.toSubmodule_ofMulMem]

@[simp, grind =] theorem mem_mapBasicSubideal_iff (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) {I : Ideal K A} (hIb : IsBasicIdeal b I) (J : Ideal K I) {x : A} :
    x ∈ mapBasicSubideal b hb hIb J ↔ ∃ y ∈ J, (y : A) = x := by
  rw [← Ideal.mem_toSubmodule, toSubmodule_mapBasicSubideal, Submodule.mem_map]; rfl

private lemma isRelativeSupersolvable_of_isBasicIdeal_of_isSupersolvable
    {κ B : Type*} [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B]
    [SMulCommClass K B B] (b : Module.Basis κ K B) (hb : IsNaturalBasis b)
    {I : Ideal K B} (hIb : IsBasicIdeal b I) (hsup : IsSupersolvable K I) :
    IsRelativeSupersolvable K I := by
  obtain ⟨_, r, c, hc0, hcr, hmono, hrank⟩ :=
    (isSupersolvable_iff_isRelativeSupersolvable_top K I).mp hsup
  refine ⟨hsup.finiteDimensional, r, fun k ↦ mapBasicSubideal b hb hIb (c k), ?_, ?_, ?_, ?_⟩
  · exact Ideal.toSubmodule_injective (by
      rw [toSubmodule_mapBasicSubideal, hc0, Ideal.toSubmodule_bot, Submodule.map_bot,
        Ideal.toSubmodule_bot])
  · exact Ideal.toSubmodule_injective (by
      rw [toSubmodule_mapBasicSubideal, hcr, Ideal.toSubmodule_top, Submodule.map_top]
      ext x; simp [Ideal.homToLinearMap_apply])
  · intro i j hij
    change (mapBasicSubideal b hb hIb (c i)).toSubmodule ≤
      (mapBasicSubideal b hb hIb (c j)).toSubmodule
    rw [toSubmodule_mapBasicSubideal, toSubmodule_mapBasicSubideal]
    exact Submodule.map_mono (hmono hij)
  · intro k; rw [toSubmodule_mapBasicSubideal, ← hrank k]
    exact (Submodule.equivMapOfInjective (Ideal.homToLinearMap I.subtype)
      I.subtype_injective (c k).toSubmodule).symm.finrank_eq

private lemma isRelativeSupersolvable_sSup {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    [FiniteDimensional K B] (S : Set (Ideal K B))
    (hS : ∀ I ∈ S, IsRelativeSupersolvable K I) : IsRelativeSupersolvable K (sSup S) := by
  classical
  let T : Set (Finset (Ideal K B)) := {t | ↑t ⊆ S}
  let F : Set ℕ := (fun t : Finset (Ideal K B) ↦ Module.finrank K (t.sup id).toSubmodule) '' T
  have hFbd : BddAbove F :=
    ⟨Module.finrank K B, fun _ ⟨t, _, heq⟩ ↦ heq ▸ Submodule.finrank_le (t.sup id).toSubmodule⟩
  obtain ⟨t₀, ht₀T, ht₀_rank⟩ := (Nat.sSup_mem ⟨_, ∅, by simp [T], rfl⟩ hFbd : sSup F ∈ F)
  have hsSup : sSup S = t₀.sup id := by
    refine le_antisymm (sSup_le fun I hIS ↦ ?_) (Finset.sup_le fun I hI ↦ le_sSup (ht₀T hI))
    by_contra hnot
    have ht' : insert I t₀ ∈ T := fun J hJ ↦ by
      rcases Finset.mem_insert.mp hJ with rfl | hJt; exacts [hIS, ht₀T hJt]
    have hlt : (t₀.sup id).toSubmodule < (insert I t₀ |>.sup id).toSubmodule :=
      lt_of_le_of_ne (show t₀.sup id ≤ (insert I t₀).sup id from
          Finset.sup_le fun J hJ ↦ Finset.le_sup (f := id) (Finset.mem_insert_of_mem hJ))
        fun heq ↦ hnot (show I.toSubmodule ≤ (t₀.sup id).toSubmodule from
          heq ▸ (Finset.le_sup (f := id) (Finset.mem_insert_self I t₀)))
    have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
    have hle' : Module.finrank K ((insert I t₀).sup id).toSubmodule ≤
        Module.finrank K (t₀.sup id).toSubmodule := by
      dsimp only at ht₀_rank; rw [ht₀_rank]; exact le_csSup hFbd ⟨insert I t₀, ht', rfl⟩
    omega
  rw [hsSup]; exact IsRelativeSupersolvable.finset_sup t₀ id fun I hI ↦ hS I (ht₀T hI)

private lemma isRelativeSupersolvable_annihilatorIdeal {B : Type*} [NonUnitalNonAssocRing B]
    [Module K B] [IsScalarTower K B B] [SMulCommClass K B B] [FiniteDimensional K B] :
    IsRelativeSupersolvable K (annihilatorIdeal K B) := by
  let S : Set (Ideal K B) := {L | L ≤ annihilatorIdeal K B ∧ Module.finrank K L.toSubmodule = 1}
  have hEq : annihilatorIdeal K B = sSup S := le_antisymm (fun x hx ↦ by
    have hx' := (mem_annihilatorIdeal_iff K B).mp hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact (sSup S).zero_mem
    · let L : Ideal K B := Ideal.ofMulMem (K ∙ x)
        (fun a _ hy ↦ by
          rcases Submodule.mem_span_singleton.mp hy with ⟨_, rfl⟩
          rw [mul_smul_comm, (hx' a).2, smul_zero]; exact Submodule.zero_mem _)
        (fun _ hy a ↦ by
          rcases Submodule.mem_span_singleton.mp hy with ⟨_, rfl⟩
          rw [smul_mul_assoc, (hx' a).1, smul_zero]; exact Submodule.zero_mem _)
      have hLS : L ∈ S := ⟨fun y hy ↦ by
        change y ∈ K ∙ x at hy; rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
        exact (annihilatorIdeal K B).smul_mem c hx,
        by change Module.finrank K (K ∙ x) = 1; exact finrank_span_singleton hx0⟩
      exact (le_sSup hLS : L ≤ sSup S) (Submodule.subset_span (Set.mem_singleton x)))
    (sSup_le fun _ hL ↦ hL.1)
  rw [hEq]; exact isRelativeSupersolvable_sSup_oneDim S fun _ hL ↦ hL.2

private lemma supportProj_mem_of_mem_supersolvableStep [Finite ι] (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (M : Ideal K A) {x : A} (hx : x ∈ supersolvableStep b M) :
    supportProj b M.toSubmodule x ∈ M := by
  have hle : (supersolvableStep b M).toSubmodule ≤
      M.toSubmodule.comap (supportProj b M.toSubmodule) := by
    rw [supersolvableStep_def, Ideal.toSubmodule_sup, Ideal.toSubmodule_sSup]
    refine sup_le (fun u hu ↦ by
      change supportProj b M.toSubmodule u ∈ M; rw [supportProj_eq_self_of_mem b hu]; exact hu)
      (iSup₂_le fun _ ⟨w, hw, hEq⟩ ↦ ?_)
    subst hEq; intro y hy; change y ∈ (stepIdeal b M w hw).toSubmodule at hy
    rw [toSubmodule_stepIdeal b hb M w hw] at hy
    rcases Submodule.mem_sup.mp hy.1 with ⟨z, hz, m, hm, rfl⟩
    change supportProj b M.toSubmodule (z + m) ∈ M
    have hz0 : supportProj b M.toSubmodule z = 0 := by
      classical
      apply b.repr.injective; ext i; rw [repr_supportProj_apply, map_zero, Finsupp.zero_apply]
      split_ifs with hi
      · rw [← mem_submoduleSupport_iff] at hi; by_contra hnz
        exact Finset.disjoint_left.mp hw.disjoint_support
          ((mem_span_image_iff_support_subset b _ z).mp hz (mem_support_iff.mpr hnz)) hi
      · rfl
    rw [map_add, hz0, zero_add, supportProj_eq_self_of_mem b hm]; exact hm
  exact hle hx

private lemma stepGenerator_mul_mem_of_mem_stepIdeal (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (M : Ideal K A) {w₁ w₂ : A} (hw₁ : IsStepGenerator b M w₁)
    (hw₂ : IsStepGenerator b M w₂) {x : A} (hx : x ∈ stepIdeal b M w₂ hw₂) : w₁ * x ∈ M := by
  by_cases hann : M.mkQ w₂ ∈ annihilator K (A ⧸ M)
  · have hqx : M.mkQ x ∈ annihilatorIdeal K (A ⧸ M) :=
      (stepIdeal_quotient_eq_span_of_mem_ann b hb M w₂ hw₂ hann).2
        (Ideal.mem_mapOfSurjective.mpr ⟨x, hx, rfl⟩)
    rw [← Ideal.mkQ_eq_zero_iff, map_mul]
    exact ((mem_annihilatorIdeal_iff K (A ⧸ M)).mp hqx (M.mkQ w₁)).2
  · have hwx : w₁ * x ∈ (K ∙ w₁) ⊔ M.toSubmodule :=
      ((isStepGenerator_iff b M w₁).mp hw₁).2.2.2.2 w₁
        (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton w₁))) x
    rcases Submodule.mem_sup.mp hwx with ⟨z, hz, m, hm, hzm⟩
    rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
    have hmq : M.mkQ (w₁ * x) = c • M.mkQ w₁ := by
      rw [← hzm, map_add, map_smul, M.mkQ_apply, (Ideal.mkQ_eq_zero_iff).mpr hm, add_zero]
    by_cases hc : c = 0
    · rw [← Ideal.mkQ_eq_zero_iff, hmq, hc, zero_smul]
    · exfalso; let E₂ := basicEnvelopeQ b M w₂ hw₂
      have hxE : M.mkQ x ∈ E₂ := by
        rcases Submodule.mem_sup.mp ((mem_stepIdeal_iff b hb M w₂ hw₂).mp hx).1 with
          ⟨y, hy, m₂, hm₂, rfl⟩
        rw [map_add, M.mkQ_apply, (Ideal.mkQ_eq_zero_iff).mpr hm₂, add_zero,
          ← Ideal.mem_toSubmodule, toSubmodule_basicEnvelopeQ b hb, span_mkQ_image_eq_map]
        exact Submodule.mem_map.mpr ⟨y, hy, rfl⟩
      have hw₁E : M.mkQ w₁ ∈ E₂ := by
        have hmem : c • M.mkQ w₁ ∈ E₂ := by
          rw [← hmq, map_mul]; exact E₂.mul_mem_left (M.mkQ w₁) hxE
        simpa [inv_smul_smul₀ hc] using E₂.smul_mem c⁻¹ hmem
      have hprod : (⟨M.mkQ w₁, hw₁E⟩ : E₂) * ⟨M.mkQ x, hxE⟩ ∈
          K ∙ (⟨M.mkQ w₂, mem_basicEnvelopeQ_w b hb M w₂ hw₂⟩ : E₂) :=
        squareSubmodule_basicEnvelopeQ_le b hb M w₂ hw₂ (mul_mem_squareSubmodule _ _)
      rcases Submodule.mem_span_singleton.mp hprod with ⟨d, hd⟩
      have hd_val : d • M.mkQ w₂ = c • M.mkQ w₁ := by
        have h := congrArg Subtype.val hd; change d • M.mkQ w₂ = M.mkQ w₁ * M.mkQ x at h
        rwa [← map_mul M.mkQ, hmq] at h
      have hzero : M.mkQ (w₁ * x) = 0 := by
        have hw12 : M.mkQ w₁ = (c⁻¹ * d) • M.mkQ w₂ := by rw [mul_smul, hd_val, inv_smul_smul₀ hc]
        rw [map_mul, hw12, smul_mul_assoc, ← map_mul M.mkQ, hb.comm,
          (Ideal.mkQ_eq_zero_iff).mpr ((mem_stepIdeal_iff b hb M w₂ hw₂).mp hx).2, smul_zero]
      rw [hmq] at hzero
      exact ((isStepGenerator_iff b M w₁).mp hw₁).1
        (Ideal.mkQ_eq_zero_iff.mp ((smul_eq_zero.mp hzero).resolve_left hc))

private lemma isNilpotent_supersolvableStep [Finite ι] (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (M : Ideal K A) (hM : NonAssocAlgebra.IsNilpotent K M) :
    NonAssocAlgebra.IsNilpotent K (supersolvableStep b M) := by
  let N := supersolvableStep b M
  let W : Submodule K A := (⨆ (w : A) (_ : IsStepGenerator b M w), K ∙ w) ⊔ M.toSubmodule
  have hNW : ∀ x ∈ N, ∀ a : A, x * a ∈ W := fun x hx a ↦ by
    have hle : N.toSubmodule ≤ W.comap (LinearMap.mulRight K a) := by
      dsimp only [N]; rw [supersolvableStep_def, Ideal.toSubmodule_sup, Ideal.toSubmodule_sSup]
      refine sup_le (fun m hm ↦ Submodule.mem_sup_right (M.mul_mem_right hm a))
        (iSup₂_le fun _ ⟨w, hw, hEq⟩ ↦ ?_)
      subst hEq; intro y hy
      rcases Submodule.mem_sup.mp ((mem_stepIdeal_iff b hb M w hw).mp hy).1 with
        ⟨z, hz, m, hm, rfl⟩
      obtain ⟨c, m', hm', hza⟩ := isStepGenerator_mul_eq_smul_add_mod hw hb hz a
      change (z + m) * a ∈ W; rw [add_mul, hza, add_assoc]
      exact Submodule.mem_sup.mpr ⟨c • w, Submodule.mem_iSup_of_mem w
        (Submodule.mem_iSup_of_mem hw (Submodule.smul_mem _ c
          (Submodule.subset_span (Set.mem_singleton w)))),
        m' + m * a, M.add_mem hm' (M.mul_mem_right hm a), rfl⟩
    exact hle hx
  have hWM : ∀ z ∈ W, ∀ x ∈ N, z * x ∈ M ∧ x * z ∈ M := fun z hz x hx ↦ by
    have h1 : z * x ∈ M := by
      have hle : W ≤ M.toSubmodule.comap (LinearMap.mulRight K x) := by
        refine sup_le (iSup₂_le fun w hw ↦ (Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
          (fun m hm ↦ M.mul_mem_right hm x)
        change w * x ∈ M
        have hle2 : N.toSubmodule ≤ M.toSubmodule.comap (LinearMap.mulLeft K w) := by
          dsimp only [N]; rw [supersolvableStep_def, Ideal.toSubmodule_sup, Ideal.toSubmodule_sSup]
          refine sup_le (fun m hm ↦ by
              change w * m ∈ M; rw [(isStepGenerator_mul_disjoint_M hw hb hm).1]; exact M.zero_mem)
            (iSup₂_le fun _ ⟨w₂, hw₂, hEq⟩ ↦ ?_)
          subst hEq; exact fun y hy ↦ stepGenerator_mul_mem_of_mem_stepIdeal b hb M hw hw₂ hy
        exact hle2 hx
      exact hle hz
    exact ⟨h1, hb.comm z x ▸ h1⟩
  have hlp3 : ∀ y : N, y ∈ lowerPower K N 3 → (y : A) ∈ M := fun y hy ↦ by
    have hsub : lowerPower K N 3 ≤ M.toSubmodule.comap (Ideal.homToLinearMap N.subtype) := by
      rw [lowerPower_eq_iSup K N (by omega)]; refine iSup₂_le fun i hi ↦ ?_
      simp only [Finset.mem_Ico] at hi; rw [mulSubmodule_le_iff]; intro u hu v hv
      have hsqW : ∀ z : N, z ∈ lowerPower K N 2 → (z : A) ∈ W := fun z hz ↦ by
        rw [lowerPower_two, squareSubmodule_def] at hz
        exact (mulSubmodule_le_iff.mpr fun a _ c _ ↦ hNW a.1 a.2 c.1 :
          mulSubmodule K (⊤ : Submodule K N) ⊤ ≤ W.comap (Ideal.homToLinearMap N.subtype)) hz
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · exact (hWM v.1 (hsqW v hv) u.1 u.2).2
      · exact (hWM u.1 (hsqW u hu) v.1 v.2).1
    exact hsub hy
  have hdesc : ∀ d ≥ 1, ∀ k ≥ 3 * 2 ^ (d - 1), ∀ y : N, y ∈ lowerPower K N k →
      ∃ y' ∈ lowerPower K M d, (y' : A) = (y : A) := fun d hd ↦ by
    induction d with
    | zero => omega
    | succ d ih =>
      rcases d with _ | d
      · intro k hk y hy
        exact ⟨⟨y.1, hlp3 y (lowerPower_antitone K N (by omega) (by simpa using hk) hy)⟩,
          by rw [lowerPower_one]; exact Submodule.mem_top, rfl⟩
      · intro k hk; simp only [Nat.add_sub_cancel] at hk
        have hpow : 3 * 2 ^ (d + 1) = 3 * 2 ^ d + 3 * 2 ^ d := by ring
        have hge2 : 2 ≤ k := by have : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega); omega
        have hsub : lowerPower K N k ≤
            ((lowerPower K M (d + 2)).map (Ideal.homToLinearMap M.subtype)).comap
              (Ideal.homToLinearMap N.subtype) := by
          rw [lowerPower_eq_iSup K N hge2]; refine iSup₂_le fun i hi ↦ ?_
          simp only [Finset.mem_Ico] at hi; rw [mulSubmodule_le_iff]; intro u hu v hv
          change (u : A) * (v : A) ∈ (lowerPower K M (d + 2)).map (Ideal.homToLinearMap M.subtype)
          rcases (by omega : 3 * 2 ^ d ≤ i ∨ 3 * 2 ^ d ≤ k - i) with hle_i | hle_ki
          · obtain ⟨u', hu', hu_eq⟩ := ih (by omega) i (by simpa using hle_i) u hu
            have hmul_eq : (u : A) * (v : A) = u'.1 * supportProj b M.toSubmodule v.1 := by
              rw [← hu_eq]; conv_lhs => rw [← sub_add_cancel v.1 (supportProj b M.toSubmodule v.1)]
              rw [mul_add, (mul_eq_zero_of_sub_supportProj b hb M.toSubmodule v.1
                (hu_eq ▸ u'.2)).2, zero_add]
            exact Submodule.mem_map.mpr
              ⟨u' * ⟨supportProj b M.toSubmodule v.1,
                supportProj_mem_of_mem_supersolvableStep b hb M v.2⟩,
              mul_mem_lowerPower (by omega) le_rfl hu'
                (by rw [lowerPower_one]; exact Submodule.mem_top), hmul_eq.symm⟩
          · obtain ⟨v', hv', hv_eq⟩ := ih (by omega) (k - i) (by simpa using hle_ki) v hv
            have hmul_eq : (u : A) * (v : A) = supportProj b M.toSubmodule u.1 * v'.1 := by
              rw [← hv_eq]; conv_lhs => rw [← sub_add_cancel u.1 (supportProj b M.toSubmodule u.1)]
              rw [add_mul, (mul_eq_zero_of_sub_supportProj b hb M.toSubmodule u.1
                (hv_eq ▸ v'.2)).1, zero_add]
            exact Submodule.mem_map.mpr
              ⟨⟨supportProj b M.toSubmodule u.1,
                supportProj_mem_of_mem_supersolvableStep b hb M u.2⟩ * v',
              by rw [show d + 2 = 1 + (d + 1) by omega]
                 exact mul_mem_lowerPower le_rfl (by omega)
                   (by rw [lowerPower_one]; exact Submodule.mem_top) hv', hmul_eq.symm⟩
        intro y hy; exact Submodule.mem_map.mp (hsub hy)
  obtain ⟨m, hm1, hm⟩ := hM
  refine ⟨3 * 2 ^ (m - 1), by have := Nat.one_le_pow (m - 1) 2 (by omega); omega,
    eq_bot_iff.mpr fun y hy ↦ (Submodule.mem_bot K).mpr ?_⟩
  obtain ⟨y', hy', hy_eq⟩ := hdesc m hm1 (3 * 2 ^ (m - 1)) le_rfl y hy
  rw [hm, Submodule.mem_bot] at hy'; exact Subtype.ext (by rw [← hy_eq, hy']; rfl)

/-- **Proposition `prop:nilp_super`** (`frattini_evolution.tex:379-384`): in a finite-dimensional
evolution algebra with natural basis `b`, each `N^i(E)` is `E`-supersolvable and nilpotent. -/
theorem prop_nilp_super [FiniteDimensional K A] (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (i : ℕ) :
    IsRelativeSupersolvable K (supersolvableSeries b i) ∧
      NonAssocAlgebra.IsNilpotent K (supersolvableSeries b i) := by
  have : Finite ι := Module.Finite.finite_basis b
  induction i with
  | zero =>
    rw [supersolvableSeries_zero]
    exact ⟨isRelativeSupersolvable_bot K, ⟨1, le_rfl, eq_bot_iff.mpr fun x _ ↦
      (Submodule.mem_bot K).mpr (Subtype.ext (NonAssocAlgebra.Ideal.mem_bot.mp x.2))⟩⟩
  | succ i ih =>
    let M := supersolvableSeries b i; rw [supersolvableSeries_succ]
    refine ⟨IsRelativeSupersolvable.of_quotient (supersolvableSeries_mono b (Nat.le_succ i))
        ih.1 ?_, isNilpotent_supersolvableStep b hb M ih.2⟩
    have hQfin : FiniteDimensional K (A ⧸ M) :=
      inferInstanceAs (FiniteDimensional K (A ⧸ M.toSubmodule))
    let S : Set (Ideal K (A ⧸ M)) :=
      {J | ∃ (w : A) (hw : IsStepGenerator b M w), J = stepQuotientIdeal b M w hw}
    have hmap_eq : (supersolvableStep b M).mapOfSurjective M.mkQ_surjective = sSup S := by
      apply Ideal.toSubmodule_injective
      rw [Ideal.toSubmodule_mapOfSurjective, supersolvableStep_def, Ideal.toSubmodule_sup,
        Ideal.toSubmodule_sSup, Submodule.map_sup,
        show M.toSubmodule.map (Ideal.homToLinearMap M.mkQ) = ⊥ from
          le_bot_iff.mp fun _ ⟨_, hx, hxy⟩ ↦ hxy ▸ (Ideal.mkQ_eq_zero_iff).mpr hx,
        bot_sup_eq, Submodule.map_iSup, Ideal.toSubmodule_sSup]
      refine le_antisymm (iSup_le fun I ↦ ?_) (iSup₂_le fun _ ⟨w, hw, hEq⟩ ↦ ?_)
      · rw [Submodule.map_iSup]; refine iSup_le fun ⟨w, hw, hEq⟩ ↦ ?_; subst hEq
        exact le_iSup₂_of_le (stepQuotientIdeal b M w hw) ⟨w, hw, rfl⟩
          (by rw [stepQuotientIdeal, Ideal.toSubmodule_mapOfSurjective])
      · subst hEq; refine le_iSup_of_le (stepIdeal b M w hw) ?_; rw [Submodule.map_iSup]
        exact le_iSup_of_le ⟨w, hw, rfl⟩
          (by rw [stepQuotientIdeal, Ideal.toSubmodule_mapOfSurjective])
    rw [hmap_eq]; refine isRelativeSupersolvable_sSup S fun _ ⟨w, hw, hEq⟩ ↦ ?_; subst hEq
    by_cases hann : M.mkQ w ∈ annihilator K (A ⧸ M)
    · exact isRelativeSupersolvable_annihilatorIdeal.of_le
        (stepIdeal_quotient_eq_span_of_mem_ann b hb M w hw hann).2
    · obtain ⟨B₀, bQ, hbQ, hBasic⟩ := isBasicIdeal_quotient_of_notMem_ann b hb M w hw
      have hT := isFamilyT_quotient_of_notMem_ann b hb M w hw hann
      obtain ⟨c, _, _⟩ := basicEnvelopeQ_eq_map_and_natBasis b hb M w hw
      have : FiniteDimensional K (basicEnvelopeQ b M w hw) := Module.Finite.of_basis c
      refine (isRelativeSupersolvable_of_isBasicIdeal_of_isSupersolvable
        bQ hbQ hBasic hT.isSupersolvable).of_le ?_
      change (stepQuotientIdeal b M w hw).toSubmodule ≤ (basicEnvelopeQ b M w hw).toSubmodule
      rw [stepIdeal_map_mkQ_of_notMem_ann b hb M w hw hann]
      exact Submodule.map_le_iff_le_comap.mpr fun x _ ↦ x.2

end NilpSuper

end Papers.arxiv_2507_01935
