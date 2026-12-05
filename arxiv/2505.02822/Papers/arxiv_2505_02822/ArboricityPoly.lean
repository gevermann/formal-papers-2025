module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Breuer, Caroline J Klivans, "The
   Arboricity Polynomial", arXiv:2505.02822, https://arxiv.org/abs/2505.02822. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2505_02822.Defs
public import Papers.arxiv_2505_02822.Scheduling

import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.Order.Partition.Finpartition

/-!
# The Arboricity Polynomial

Formalization of the main theory in Section 4 of Felix Breuer and Caroline J.
Klivans, *The Arboricity Polynomial* (`arXiv:2505.02822`), under standard Lean axioms.

## Main declarations

- **Arboricity as scheduling**: `arboricitySchedule`, `isIndepCover_iff_evalFin_arboricitySchedule`,
  `indepCoverEquivArboricitySchedule`, `arboricityCount_eq_schedulingCount`,
  `evalSurj_arboricitySchedule_comp_perm`, `factorial_dvd_fCoeff_of_perm_invariant`,
  `factorial_dvd_fCoeff_arboricitySchedule`.
- **The arboricity polynomial**: `arboricityPoly`, `arboricityPoly_def`,
  `eval_arboricityPoly_natCast`, `eq_arboricityPoly_of_eval_natCast`, `natDegree_arboricityPoly_le`,
  `map_arboricityPoly_eq_schedulingPoly`, `exists_schedulingPoly_eq_map_arboricityPoly`,
  `fCoeff_arboricitySchedule_eq`, `IsIso.arboricityPoly_eq`,
  `arboricityPoly_freeOn`, `arboricityPoly_freeOn_univ`, `arboricityPoly_sum`.
- **Basic properties and boundary witnesses**: `arboricityPoly_eval_zero`,
  `arboricityPoly_coeff_zero`, `X_dvd_arboricityPoly`, `arboricityPoly_eval_one_of_indep`,
  `arboricityPoly_eval_one_of_not_indep`, `sum_coeff_arboricityPoly_of_indep`,
  `sum_coeff_arboricityPoly_of_not_indep`, `sum_coeff_arboricityPoly_eq_ite`,
  `arboricityPoly_eval_one_eq_one_iff`,
  `monic_arboricityPoly_of_loopless`, `natDegree_arboricityPoly_of_loopless`,
  `arboricityPoly_emptyOn_zero`, `arboricityPoly_loopyOn_two`.

## Source correspondence

Source file: `Arborarxiv.tex` (`arXiv:2505.02822`):
- Equation `eq:Arbor` (Section 4): `arboricitySchedule`,
  `isIndepCover_iff_evalFin_arboricitySchedule`, `arboricityCount_eq_schedulingCount`.
- Theorem `thm:apoly` (Section 4): `arboricityPoly`, `eval_arboricityPoly_natCast`,
  `map_arboricityPoly_eq_schedulingPoly`, `exists_schedulingPoly_eq_map_arboricityPoly`,
  `factorial_dvd_fCoeff_arboricitySchedule`.
- Proposition `aprop` (Section 4): `arboricityPoly_eval_zero`, `X_dvd_arboricityPoly`,
  `arboricityPoly_eval_one_of_indep`, `arboricityPoly_eval_one_of_not_indep`,
  `sum_coeff_arboricityPoly_of_indep`, `sum_coeff_arboricityPoly_of_not_indep`,
  `sum_coeff_arboricityPoly_eq_ite`, `monic_arboricityPoly_of_loopless`,
  `natDegree_arboricityPoly_of_loopless`.
- Multiplicativity under direct sum (Section 4): `arboricityPoly_sum`.

## Formalization Notes

All references below are to the compiled text of `Arborarxiv.tex`:
- Section 4, Proposition `aprop`, item 1: asserts that the constant term of $\mathcal{A}_M(k)$ is
  $0$ without excluding the empty ground set $E = \emptyset$. For $M = \mathrm{freeOn}\;\emptyset$,
  $\mathcal{A}_M(k) = 1$, whose constant term is $1 \ne 0$ (witnessed by
  `arboricityPoly_emptyOn_zero`).
- Section 4, Proposition `aprop`, item 3: asserts that $\mathcal{A}_M(k)$ is monic of degree
  $|E|$ without assuming $M$ is loopless. When $M$ has a loop, every subset containing the loop is
  dependent, so $\mathcal{A}_M(k) = 0$, which is not monic and has degree $0 \ne |E|$ for
  $E \ne \emptyset$ (witnessed by `arboricityPoly_loopyOn_two`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2505_02822

private lemma card_coe_eq_ncard {α : Type*} (s : Set α) [Fintype s] :
    Fintype.card s = s.ncard := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-! ### Scoped `Matroid.Finite` instances for matroid constructions -/

scoped instance instFiniteFreeOn {α : Type*} (E : Set α) [Finite E] : (Matroid.freeOn E).Finite :=
  ⟨Set.toFinite E⟩

scoped instance instFiniteLoopyOn {α : Type*} (E : Set α) [Finite E] :
    (Matroid.loopyOn E).Finite :=
  ⟨Set.toFinite E⟩

scoped instance instFiniteSum {α β : Type*} (M : Matroid α) (N : Matroid β) [M.Finite]
    [N.Finite] :
    (M.sum N).Finite :=
  ⟨by rw [Matroid.sum_ground]; exact (M.ground_finite.image _).union (N.ground_finite.image _)⟩

open scoped Papers.arxiv_2505_02822

/-! ### 1. Arboricity as Scheduling -/

/-- The scheduling problem $A_M$ associated to a matroid `M` on `Fin n`: for every circuit `C` of
`M`, the items in `C` are forbidden from all receiving the same time slot. -/
noncomputable def arboricitySchedule {n : ℕ} (M : Matroid (Fin n)) : SchedulingProblem n := by
  classical
  exact SchedulingProblem.finsetAnd
    (Finset.univ.filter fun C : Finset (Fin n) ↦ M.IsCircuit (C : Set (Fin n)))
    fun C ↦ .neg (SchedulingProblem.finsetAllEq C)

lemma arboricitySchedule_def {n : ℕ} (M : Matroid (Fin n))
    [inst : DecidablePred fun C : Finset (Fin n) ↦ M.IsCircuit (C : Set (Fin n))] :
    arboricitySchedule M =
      SchedulingProblem.finsetAnd
        (Finset.univ.filter fun C : Finset (Fin n) ↦ M.IsCircuit (C : Set (Fin n)))
        fun C ↦ .neg (SchedulingProblem.finsetAllEq C) := by
  classical
  have hinst : inst = Classical.decPred _ := Subsingleton.elim _ _
  subst hinst
  rfl

@[simp, grind =]
theorem eval_arboricitySchedule {n : ℕ} (M : Matroid (Fin n)) (ω : Fin n → ℝ) :
    (arboricitySchedule M).eval ω ↔
      ∀ C : Finset (Fin n), M.IsCircuit (C : Set (Fin n)) →
        ¬ ∀ i ∈ C, ∀ j ∈ C, ω i = ω j := by
  classical
  rw [arboricitySchedule_def]
  simp

@[simp, grind =]
theorem evalFin_arboricitySchedule {n k : ℕ} (M : Matroid (Fin n)) (ω : Fin n → Fin k) :
    (arboricitySchedule M).evalFin ω ↔
      ∀ C : Finset (Fin n), M.IsCircuit (C : Set (Fin n)) →
        ¬ ∀ i ∈ C, ∀ j ∈ C, ω i = ω j := by
  rw [SchedulingProblem.evalFin_def, eval_arboricitySchedule]
  refine forall₂_congr fun C _ ↦ not_congr <| forall₄_congr fun i _ j _ ↦ ?_
  exact Nat.cast_inj.trans Fin.val_inj

@[simp, grind =]
theorem evalSurj_arboricitySchedule {n i : ℕ} (M : Matroid (Fin n)) (f : Fin n → Fin i) :
    (arboricitySchedule M).evalSurj f ↔
      ∀ C : Finset (Fin n), M.IsCircuit (C : Set (Fin n)) →
        ¬ ∀ a ∈ C, ∀ b ∈ C, f a = f b := by
  rw [SchedulingProblem.evalSurj_def, eval_arboricitySchedule]
  refine forall₂_congr fun C _ ↦ not_congr <| forall₄_congr fun a _ b _ ↦ ?_
  exact Nat.cast_inj.trans Fin.val_inj

/-- A `k`-assignment on `M.E = Set.univ` is an independent cover of `M` if and only if it
satisfies the scheduling problem `arboricitySchedule M`. -/
theorem isIndepCover_iff_evalFin_arboricitySchedule {n : ℕ} {M : Matroid (Fin n)}
    (hE : M.E = Set.univ) (k : ℕ) (g : M.E → Fin k) :
    IsIndepCover M k g ↔ (arboricitySchedule M).evalFin (fun i ↦ g ⟨i, hE ▸ Set.mem_univ i⟩) := by
  rw [isIndepCover_iff, evalFin_arboricitySchedule]
  constructor
  · intro hg C hC heq
    obtain ⟨i₀, hi₀⟩ := hC.nonempty
    let t := g ⟨i₀, hE ▸ Set.mem_univ i₀⟩
    have hsub : (C : Set (Fin n)) ⊆ {e | ∃ he : e ∈ M.E, g ⟨e, he⟩ = t} := fun j hj ↦
      ⟨hE ▸ Set.mem_univ j, heq j hj i₀ hi₀⟩
    exact hC.not_indep ((hg t).subset hsub)
  · intro hS t
    have hsub : {e | ∃ he : e ∈ M.E, g ⟨e, he⟩ = t} ⊆ M.E := fun _ ⟨he, _⟩ ↦ he
    rw [Matroid.indep_iff_forall_subset_not_isCircuit hsub]
    intro C hCsub hC
    let C₀ : Finset (Fin n) := C.toFinite.toFinset
    have hC₀ : (C₀ : Set (Fin n)) = C := Set.Finite.coe_toFinset _
    refine hS C₀ (hC₀.symm ▸ hC) fun i hi j hj ↦ ?_
    have hi' : i ∈ {e | ∃ he : e ∈ M.E, g ⟨e, he⟩ = t} := hCsub (hC₀ ▸ hi)
    have hj' : j ∈ {e | ∃ he : e ∈ M.E, g ⟨e, he⟩ = t} := hCsub (hC₀ ▸ hj)
    obtain ⟨_, hgi⟩ := hi'
    obtain ⟨_, hgj⟩ := hj'
    exact hgi.trans hgj.symm

/-- Canonical bijection between `k`-independent covers of a matroid `M` on `Fin n` with full ground
set and `k`-schedules of `arboricitySchedule M`. -/
def indepCoverEquivArboricitySchedule {n : ℕ} {M : Matroid (Fin n)} (hE : M.E = Set.univ)
    (k : ℕ) :
    {g : M.E → Fin k // IsIndepCover M k g} ≃
      {ω : Fin n → Fin k // (arboricitySchedule M).evalFin ω} where
  toFun g :=
    ⟨fun i ↦ g.1 ⟨i, hE ▸ Set.mem_univ i⟩,
      (isIndepCover_iff_evalFin_arboricitySchedule hE k g.1).mp g.2⟩
  invFun ω :=
    ⟨fun x ↦ ω.1 x.1,
      (isIndepCover_iff_evalFin_arboricitySchedule hE k (fun x ↦ ω.1 x.1)).mpr ω.2⟩
  left_inv g := Subtype.ext <| funext fun x ↦ by cases x; rfl
  right_inv ω := Subtype.ext <| funext fun i ↦ rfl

/-- When `M.E = Set.univ`, the `k`-independent cover count of `M` equals `schedulingCount` of
`arboricitySchedule M`. -/
theorem arboricityCount_eq_schedulingCount {n : ℕ} {M : Matroid (Fin n)} (hE : M.E = Set.univ)
    (k : ℕ) :
    arboricityCount M k = schedulingCount (arboricitySchedule M) k := by
  classical
  rw [arboricityCount_def, schedulingCount_def, Nat.card_eq_fintype_card]
  exact Fintype.card_congr (indepCoverEquivArboricitySchedule hE k)

/-- Permuting the blocks of an ordered set partition preserves satisfaction of
`arboricitySchedule M`. -/
theorem evalSurj_arboricitySchedule_comp_perm {n i : ℕ} (M : Matroid (Fin n))
    (σ : Equiv.Perm (Fin i)) (f : Fin n → Fin i) :
    (arboricitySchedule M).evalSurj (σ ∘ f) ↔ (arboricitySchedule M).evalSurj f := by
  simp only [evalSurj_arboricitySchedule, Function.comp_apply]
  refine forall₂_congr fun C _ ↦ not_congr <| forall₄_congr fun a _ b _ ↦ ?_
  exact σ.injective.eq_iff

@[simps]
private def surjFiberFinpartition {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (f : α → β) (hf : Function.Surjective f) :
    Finpartition (Finset.univ : Finset α) where
  parts := Finset.univ.image fun b : β ↦ Finset.univ.filter (fun x ↦ f x = b)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun C₁ hC₁ C₂ hC₂ hne ↦ by
    obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC₁)
    obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC₂)
    exact Finset.disjoint_left.2 fun x hx₁ hx₂ ↦
      hne (by rw [((Finset.mem_filter.1 hx₁).2).symm.trans (Finset.mem_filter.1 hx₂).2])
  sup_parts := Finset.ext fun x ↦ by
    simp only [Finset.sup_image, Function.id_comp, Finset.mem_sup, Finset.mem_univ,
      Finset.mem_filter, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨f x, rfl⟩⟩
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]
    rintro ⟨b, -, hemp⟩
    obtain ⟨x, hx⟩ := hf b
    exact Finset.ne_empty_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩) hemp

private noncomputable def permInvariantSurjEquivSigmaFinpartition {n i : ℕ}
    (S : SchedulingProblem n)
    (hperm : ∀ (σ : Equiv.Perm (Fin i)) (f : Fin n → Fin i),
      S.evalSurj (σ ∘ f) ↔ S.evalSurj f) :
    {f : Fin n → Fin i // Function.Surjective f ∧ S.evalSurj f} ≃
      Σ P : {P : Finpartition (Finset.univ : Finset (Fin n)) //
        #P.parts = i ∧ ∃ e : P.parts ≃ Fin i,
          S.evalSurj (fun x ↦ e ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩)},
        (P.1.parts ≃ Fin i) := by
  classical
  have hcompat : ∀ (P : Finpartition (Finset.univ : Finset (Fin n)))
      (e₁ e₂ : P.parts ≃ Fin i),
      S.evalSurj (fun x ↦ e₁ ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩) →
        S.evalSurj (fun x ↦ e₂ ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩) := by
    intro P e₁ e₂ h₁
    let σ : Equiv.Perm (Fin i) := e₁.symm.trans e₂
    have heq : (fun x ↦ e₂ ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩) =
        σ ∘ (fun x ↦ e₁ ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩) := by
      ext x
      simp [σ]
    rw [heq]
    exact (hperm σ _).mpr h₁
  refine Equiv.ofBijective (fun f ↦ ?_) ⟨?_, ?_⟩
  · let P := surjFiberFinpartition f.1 f.2.1
    let fib : Fin i → Finset (Fin n) := fun b ↦ Finset.univ.filter (fun x ↦ f.1 x = b)
    have hinj : Function.Injective fib := fun b₁ b₂ h ↦ by
      obtain ⟨x, rfl⟩ := f.2.1 b₁
      have hx : x ∈ fib b₂ := h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩
      exact (Finset.mem_filter.1 hx).2
    have hPcard : #P.parts = i := by
      rw [surjFiberFinpartition_parts, Finset.card_image_of_injective _ hinj, Finset.card_univ,
        Fintype.card_fin]
    let g : Fin i → P.parts := fun b ↦
      ⟨fib b,
        by rw [surjFiberFinpartition_parts]; exact Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
    have hg_bij : Function.Bijective g := ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun ⟨C, hC⟩ ↦ by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (surjFiberFinpartition_parts f.1 f.2.1 ▸ hC)
        exact ⟨b, rfl⟩⟩
    let e := (Equiv.ofBijective g hg_bij).symm
    have hfe : (fun x ↦ e ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩) = f.1 := by
      funext x
      have hpart : (⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩ : P.parts) = g (f.1 x) :=
        Subtype.ext (P.part_eq_of_mem (g (f.1 x)).2 (Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩))
      dsimp only [e]
      rw [hpart]
      exact (Equiv.ofBijective g hg_bij).symm_apply_apply (f.1 x)
    exact ⟨⟨P, hPcard, ⟨e, hfe.symm ▸ f.2.2⟩⟩, e⟩
  · rintro ⟨f₁, hf₁, hSf₁⟩ ⟨f₂, hf₂, hSf₂⟩ hEq
    have h1 := congrArg (fun p : Σ P : {P : Finpartition (Finset.univ : Finset (Fin n)) //
        #P.parts = i ∧ ∃ e : P.parts ≃ Fin i,
          S.evalSurj (fun x ↦ e ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩)},
        (P.1.parts ≃ Fin i) ↦
      fun x ↦ p.2 ⟨p.1.1.part x, p.1.1.part_mem.2 (Finset.mem_univ x)⟩) hEq
    dsimp only at h1
    have hfe : ∀ (f : Fin n → Fin i) (hf : Function.Surjective f),
        (fun x ↦ (Equiv.ofBijective (fun b : Fin i ↦
          (⟨Finset.univ.filter (fun y ↦ f y = b), by
            rw [surjFiberFinpartition_parts]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩ :
            (surjFiberFinpartition f hf).parts))
          ⟨fun b₁ b₂ h ↦ by
              obtain ⟨x, rfl⟩ := hf b₁
              have hx : x ∈ Finset.univ.filter (fun y ↦ f y = b₂) := by
                have h' : Finset.univ.filter (fun y ↦ f y = f x) =
                    Finset.univ.filter (fun y ↦ f y = b₂) := congrArg Subtype.val h
                rw [← h']
                exact Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩
              exact (Finset.mem_filter.1 hx).2,
            fun ⟨C, hC⟩ ↦ by
              obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (surjFiberFinpartition_parts f hf ▸ hC)
              exact ⟨b, rfl⟩⟩).symm
          ⟨(surjFiberFinpartition f hf).part x,
            (surjFiberFinpartition f hf).part_mem.2 (Finset.mem_univ x)⟩) = f := by
      intro f hf
      funext x
      let P := surjFiberFinpartition f hf
      let g : Fin i → P.parts := fun b ↦
        ⟨Finset.univ.filter (fun y ↦ f y = b),
          by rw [surjFiberFinpartition_parts]; exact Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
      have hpart : (⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩ : P.parts) = g (f x) :=
        Subtype.ext (P.part_eq_of_mem (g (f x)).2 (Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩))
      rw [hpart]
      exact (Equiv.ofBijective g _).symm_apply_apply (f x)
    rw [hfe f₁ hf₁, hfe f₂ hf₂] at h1
    exact Subtype.ext h1
  · rintro ⟨⟨P, hPcard, ⟨e₀, he₀⟩⟩, e⟩
    let f : Fin n → Fin i := fun x ↦ e ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩
    have hf_surj : Function.Surjective f := fun b ↦ by
      let C := e.symm b
      obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts C.2
      refine ⟨x, ?_⟩
      have hpart : (⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩ : P.parts) = C :=
        Subtype.ext (P.part_eq_of_mem C.2 hx)
      dsimp only [f]
      rw [hpart, Equiv.apply_symm_apply]
    have hSf : S.evalSurj f := hcompat P e₀ e he₀
    refine ⟨⟨f, hf_surj, hSf⟩, ?_⟩
    have hP_eq : surjFiberFinpartition f hf_surj = P := by
      refine Finpartition.ext (Finset.ext fun C ↦ ?_)
      rw [surjFiberFinpartition_parts, Finset.mem_image]
      constructor
      · rintro ⟨b, -, rfl⟩
        have heqC : Finset.univ.filter (fun x ↦ f x = b) = (e.symm b).1 := Finset.ext fun x ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          constructor
          · intro h
            have hpart : (⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩ : P.parts) = e.symm b :=
              e.injective (h.trans (e.apply_symm_apply b).symm)
            rw [← congrArg Subtype.val hpart]
            exact P.mem_part (Finset.mem_univ x)
          · intro hx
            have hpart : (⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩ : P.parts) = e.symm b :=
              Subtype.ext (P.part_eq_of_mem (e.symm b).2 hx)
            rw [hpart, e.apply_symm_apply]
        rw [heqC]
        exact (e.symm b).2
      · intro hC
        refine ⟨e ⟨C, hC⟩, Finset.mem_univ _, Finset.ext fun x ↦ ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        constructor
        · intro hx
          have hpart : (⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩ : P.parts) = ⟨C, hC⟩ :=
            e.injective hx
          have hpart' : P.part x = C := congrArg Subtype.val hpart
          rw [← hpart']
          exact P.mem_part (Finset.mem_univ x)
        · intro hx
          exact congrArg e (Subtype.ext (P.part_eq_of_mem hC hx))
    have hsigma :
        ∀ {Q' Q₀ : {Q : Finpartition (Finset.univ : Finset (Fin n)) //
          #Q.parts = i ∧ ∃ e : Q.parts ≃ Fin i,
            S.evalSurj (fun x ↦ e ⟨Q.part x, Q.part_mem.2 (Finset.mem_univ x)⟩)}}
          (e₁ : Q'.1.parts ≃ Fin i) (e₂ : Q₀.1.parts ≃ Fin i),
          Q'.1 = Q₀.1 →
          (∀ x : Fin n,
            e₁ ⟨Q'.1.part x, Q'.1.part_mem.2 (Finset.mem_univ x)⟩ =
              e₂ ⟨Q₀.1.part x, Q₀.1.part_mem.2 (Finset.mem_univ x)⟩) →
          (⟨Q', e₁⟩ :
            Σ Q : {Q : Finpartition (Finset.univ : Finset (Fin n)) //
              #Q.parts = i ∧ ∃ e : Q.parts ≃ Fin i,
                S.evalSurj (fun x ↦ e ⟨Q.part x, Q.part_mem.2 (Finset.mem_univ x)⟩)},
              Q.1.parts ≃ Fin i) = ⟨Q₀, e₂⟩ := by
      rintro ⟨Q', hQ'⟩ ⟨Q₀, hQ₀⟩ e₁ e₂ hQeq hfe
      dsimp only at hQeq
      subst hQeq
      refine Sigma.ext rfl (heq_of_eq (Equiv.ext fun C ↦ ?_))
      obtain ⟨x, hx⟩ := Q'.nonempty_of_mem_parts C.2
      have hC : (⟨Q'.part x, Q'.part_mem.2 (Finset.mem_univ x)⟩ : Q'.parts) = C :=
        Subtype.ext (Q'.part_eq_of_mem C.2 hx)
      simpa [hC] using hfe x
    refine hsigma _ _ hP_eq fun x ↦ ?_
    dsimp only
    let P' := surjFiberFinpartition f hf_surj
    let g' : Fin i → P'.parts := fun b ↦
      ⟨Finset.univ.filter (fun y ↦ f y = b),
        by rw [surjFiberFinpartition_parts]; exact Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
    have hpart : (⟨P'.part x, P'.part_mem.2 (Finset.mem_univ x)⟩ : P'.parts) = g' (f x) :=
      Subtype.ext (P'.part_eq_of_mem (g' (f x)).2 (Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩))
    rw [hpart]
    exact (Equiv.ofBijective g' _).symm_apply_apply (f x)

/-- For any scheduling problem `S` invariant under permuting the blocks of an ordered partition of
size `i`, the `f`-vector coefficient `fCoeff S i` is divisible by `i!`. -/
theorem factorial_dvd_fCoeff_of_perm_invariant {n i : ℕ} (S : SchedulingProblem n)
    (hperm : ∀ (σ : Equiv.Perm (Fin i)) (f : Fin n → Fin i),
      S.evalSurj (σ ∘ f) ↔ S.evalSurj f) :
    i.factorial ∣ fCoeff S i := by
  classical
  rw [fCoeff_eq_card_surj, Fintype.card_congr (permInvariantSurjEquivSigmaFinpartition S hperm),
    Fintype.card_sigma]
  refine Finset.dvd_sum fun P _ ↦ ?_
  have hcard : Fintype.card P.1.parts = i := (Fintype.card_coe P.1.parts).trans P.2.1
  rw [Fintype.card_congr (Equiv.equivCongr
      (Fintype.equivOfCardEq (hcard.trans (Fintype.card_fin i).symm)) (Equiv.refl (Fin i))),
    Fintype.card_perm, Fintype.card_fin]

/-- For every matroid `M` on `Fin n` and `i : ℕ`, `i! ∣ fCoeff (arboricitySchedule M) i`. -/
theorem factorial_dvd_fCoeff_arboricitySchedule {n : ℕ} (M : Matroid (Fin n)) (i : ℕ) :
    i.factorial ∣ fCoeff (arboricitySchedule M) i :=
  factorial_dvd_fCoeff_of_perm_invariant (arboricitySchedule M)
    (evalSurj_arboricitySchedule_comp_perm M)

/-! ### 2. The Arboricity Polynomial -/

/-- The arboricity polynomial $\mathcal{A}_M(X) \in \mathbb{Z}[X]$ of a finite matroid `M`,
defined as the sum of falling Pochhammer polynomials $X^{\underline{|P|}}$ over all partitions `P`
of `M.E` into independent blocks. -/
noncomputable def arboricityPoly {α : Type*} (M : Matroid α) [M.Finite] : Polynomial ℤ :=
  let _ : Fintype M.E := @Fintype.ofFinite M.E M.ground_finite.to_subtype
  let _ : DecidableEq M.E := Classical.decEq M.E
  let _ : DecidablePred fun P : Finpartition (Finset.univ : Finset M.E) ↦
      ∀ S ∈ P.parts, M.Indep (Subtype.val '' (S : Set M.E)) := Classical.decPred _
  ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset M.E) ↦
      ∀ S ∈ P.parts, M.Indep (Subtype.val '' (S : Set M.E))),
    descPochhammer ℤ P.parts.card

theorem arboricityPoly_def {α : Type*} (M : Matroid α) [M.Finite]
    [instF : Fintype M.E] [instD : DecidableEq M.E]
    [instP : DecidablePred fun P : Finpartition (Finset.univ : Finset M.E) ↦
      ∀ S ∈ P.parts, M.Indep (Subtype.val '' (S : Set M.E))] :
    arboricityPoly M =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset M.E) ↦
          ∀ S ∈ P.parts, M.Indep (Subtype.val '' (S : Set M.E))),
        descPochhammer ℤ P.parts.card := by
  have hF : instF = @Fintype.ofFinite M.E M.ground_finite.to_subtype := Subsingleton.elim _ _
  subst hF
  have hD : instD = Classical.decEq M.E := Subsingleton.elim _ _
  subst hD
  have hP : instP = Classical.decPred _ := Subsingleton.elim _ _
  subst hP
  rfl

@[simps]
private def colorFiberFinpartition {α : Type*} {M : Matroid α} {k : ℕ}
    [Fintype M.E] [DecidableEq M.E] (g : M.E → Fin k) :
    Finpartition (Finset.univ : Finset M.E) where
  parts := ((Finset.univ : Finset (Fin k)).image
    (fun t : Fin k ↦ Finset.univ.filter fun x : M.E ↦ g x = t)).erase ∅
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun C₁ hC₁ C₂ hC₂ hne ↦ by
    obtain ⟨t₁, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_erase.1 (Finset.mem_coe.1 hC₁)).2
    obtain ⟨t₂, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_erase.1 (Finset.mem_coe.1 hC₂)).2
    exact Finset.disjoint_left.2 fun x hx₁ hx₂ ↦
      hne (by rw [((Finset.mem_filter.1 hx₁).2).symm.trans (Finset.mem_filter.1 hx₂).2])
  sup_parts := by
    rw [← Finset.bot_eq_empty, Finset.sup_erase_bot, Finset.sup_image, Function.id_comp]
    exact Finset.ext fun x ↦ by
      simp only [Finset.mem_sup, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨g x, rfl⟩⟩
  bot_notMem := Finset.notMem_erase _ _

private noncomputable def colorFiberEmbedding {α : Type*} {M : Matroid α} {k : ℕ}
    [Fintype M.E] [DecidableEq M.E] (g : M.E → Fin k) :
    (colorFiberFinpartition (M := M) g).parts ↪ Fin k where
  toFun S := g ((colorFiberFinpartition (M := M) g).nonempty_of_mem_parts S.2).choose
  inj' S₁ S₂ hEq := by
    classical
    let P := colorFiberFinpartition (M := M) g
    have hS₁m : (S₁ : Finset M.E) ∈
        ((Finset.univ : Finset (Fin k)).image
          (fun t : Fin k ↦ Finset.univ.filter fun x : M.E ↦ g x = t)).erase ∅ := S₁.2
    have hS₂m : (S₂ : Finset M.E) ∈
        ((Finset.univ : Finset (Fin k)).image
          (fun t : Fin k ↦ Finset.univ.filter fun x : M.E ↦ g x = t)).erase ∅ := S₂.2
    obtain ⟨t₁, -, hS₁⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hS₁m).2
    obtain ⟨t₂, -, hS₂⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hS₂m).2
    have hx₁ : (P.nonempty_of_mem_parts S₁.2).choose ∈
        Finset.univ.filter (fun x : M.E ↦ g x = t₁) := by
      rw [hS₁]
      exact (P.nonempty_of_mem_parts S₁.2).choose_spec
    have hx₂ : (P.nonempty_of_mem_parts S₂.2).choose ∈
        Finset.univ.filter (fun x : M.E ↦ g x = t₂) := by
      rw [hS₂]
      exact (P.nonempty_of_mem_parts S₂.2).choose_spec
    have ht₁ : g (P.nonempty_of_mem_parts S₁.2).choose = t₁ := (Finset.mem_filter.1 hx₁).2
    have ht₂ : g (P.nonempty_of_mem_parts S₂.2).choose = t₂ := (Finset.mem_filter.1 hx₂).2
    have ht : t₁ = t₂ := ht₁.symm.trans (hEq.trans ht₂)
    exact Subtype.ext (hS₁.symm.trans (ht ▸ hS₂))

private lemma colorFiberEmbedding_apply_part {α : Type*} {M : Matroid α} {k : ℕ}
    [Fintype M.E] [DecidableEq M.E] (g : M.E → Fin k) (x : M.E) :
    colorFiberEmbedding (M := M) g
        ⟨(colorFiberFinpartition (M := M) g).part x,
          (colorFiberFinpartition (M := M) g).part_mem.2 (Finset.mem_univ x)⟩ = g x := by
  classical
  let P := colorFiberFinpartition (M := M) g
  let S := P.part x
  have hS : S ∈ P.parts := P.part_mem.2 (Finset.mem_univ x)
  have hS_parts := hS
  rw [colorFiberFinpartition_parts] at hS_parts
  obtain ⟨t, -, hSt⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hS_parts).2
  have hchoose : (P.nonempty_of_mem_parts hS).choose ∈
      Finset.univ.filter (fun y : M.E ↦ g y = t) := by
    rw [hSt]
    exact (P.nonempty_of_mem_parts hS).choose_spec
  have hx_in : x ∈ Finset.univ.filter (fun y : M.E ↦ g y = t) := by
    rw [hSt]
    exact P.mem_part (Finset.mem_univ x)
  change g (P.nonempty_of_mem_parts hS).choose = g x
  rw [(Finset.mem_filter.1 hchoose).2, (Finset.mem_filter.1 hx_in).2]

private noncomputable def indepCoverEquivSigmaFinpartitionEmbedding {α : Type*} (M : Matroid α)
    (k : ℕ) [Fintype M.E] [DecidableEq M.E] :
    {g : M.E → Fin k // IsIndepCover M k g} ≃
      Σ P : {P : Finpartition (Finset.univ : Finset M.E) //
        ∀ S ∈ P.parts, M.Indep (Subtype.val '' (S : Set M.E))},
        (P.1.parts ↪ Fin k) := by
  classical
  refine Equiv.ofBijective (fun g ↦ ?_) ⟨?_, ?_⟩
  · let P := colorFiberFinpartition (M := M) g.1
    have hPind : ∀ S ∈ P.parts, M.Indep (Subtype.val '' (S : Set M.E)) := by
      intro S hS
      have hS' := hS
      rw [colorFiberFinpartition_parts] at hS'
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hS').2
      have hsub : Subtype.val '' ((Finset.univ.filter fun x : M.E ↦ g.1 x = t : Finset M.E) :
          Set M.E) = {e | ∃ he : e ∈ M.E, g.1 ⟨e, he⟩ = t} := by
        ext e
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq]
        exact ⟨fun ⟨x, hx, hxe⟩ ↦ ⟨hxe ▸ x.2, by cases x; cases hxe; exact hx⟩,
          fun ⟨he, hge⟩ ↦ ⟨⟨e, he⟩, hge, rfl⟩⟩
      rw [hsub]
      exact (isIndepCover_iff.mp g.2) t
    exact ⟨⟨P, hPind⟩, colorFiberEmbedding (M := M) g.1⟩
  · rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ hEq
    have hfun := congrArg (fun p : Σ P : {P : Finpartition (Finset.univ : Finset M.E) //
        ∀ S ∈ P.parts, M.Indep (Subtype.val '' (S : Set M.E))}, (P.1.parts ↪ Fin k) ↦
      fun x : M.E ↦ p.2 ⟨p.1.1.part x, p.1.1.part_mem.2 (Finset.mem_univ x)⟩) hEq
    dsimp only at hfun
    refine Subtype.ext (funext fun x ↦ ?_)
    have hfx := congrFun hfun x
    rw [colorFiberEmbedding_apply_part g₁ x, colorFiberEmbedding_apply_part g₂ x] at hfx
    exact hfx
  · rintro ⟨⟨P, hPind⟩, φ⟩
    let g : M.E → Fin k := fun x ↦ φ ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩
    have hg_cov : IsIndepCover M k g := by
      rw [isIndepCover_iff]
      intro t
      by_cases ht : ∃ S : P.parts, φ S = t
      · obtain ⟨S, rfl⟩ := ht
        have hsub : {e | ∃ he : e ∈ M.E, g ⟨e, he⟩ = φ S} = Subtype.val '' (S.1 : Set M.E) := by
          ext e
          simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, g]
          constructor
          · rintro ⟨he, hge⟩
            have hS : (⟨P.part ⟨e, he⟩, P.part_mem.2 (Finset.mem_univ _)⟩ : P.parts) = S :=
              φ.injective hge
            refine ⟨⟨e, he⟩, ?_, rfl⟩
            rw [← congrArg Subtype.val hS]
            exact P.mem_part (Finset.mem_univ _)
          · rintro ⟨x, hx, rfl⟩
            refine ⟨x.2, congrArg φ (Subtype.ext (P.part_eq_of_mem S.2 hx))⟩
        rw [hsub]
        exact hPind S.1 S.2
      · have hemp : {e | ∃ he : e ∈ M.E, g ⟨e, he⟩ = t} = ∅ := Set.eq_empty_of_forall_notMem
          fun e ⟨he, hge⟩ ↦ ht ⟨⟨P.part ⟨e, he⟩, P.part_mem.2 (Finset.mem_univ _)⟩, hge⟩
        rw [hemp]
        exact M.empty_indep
    refine ⟨⟨g, hg_cov⟩, ?_⟩
    have hP_eq : colorFiberFinpartition (M := M) g = P := by
      refine Finpartition.ext (Finset.ext fun S ↦ ?_)
      rw [colorFiberFinpartition_parts]
      simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hSne, t, rfl⟩
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hSne
        have htx : g x = t := (Finset.mem_filter.1 hx).2
        let S₀ : P.parts := ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩
        have hEqS : Finset.univ.filter (fun y : M.E ↦ g y = t) = S₀.1 := Finset.ext fun y ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
          constructor
          · intro hy
            have hpart : (⟨P.part y, P.part_mem.2 (Finset.mem_univ y)⟩ : P.parts) = S₀ :=
              φ.injective (hy.trans htx.symm)
            rw [← congrArg Subtype.val hpart]
            exact P.mem_part (Finset.mem_univ y)
          · intro hy
            have hpart : (⟨P.part y, P.part_mem.2 (Finset.mem_univ y)⟩ : P.parts) = S₀ :=
              Subtype.ext (P.part_eq_of_mem S₀.2 hy)
            exact (congrArg φ hpart).trans htx
        rw [hEqS]
        exact S₀.2
      · intro hS
        refine ⟨P.ne_empty hS, φ ⟨S, hS⟩, Finset.ext fun y ↦ ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
        constructor
        · intro hy
          have hpart : (⟨P.part y, P.part_mem.2 (Finset.mem_univ y)⟩ : P.parts) = ⟨S, hS⟩ :=
            φ.injective hy
          have hpart' : P.part y = S := congrArg Subtype.val hpart
          rw [← hpart']
          exact P.mem_part (Finset.mem_univ y)
        · intro hy
          exact congrArg φ (Subtype.ext (P.part_eq_of_mem hS hy))
    have hsigma :
        ∀ {Q' Q₀ : {Q : Finpartition (Finset.univ : Finset M.E) //
          ∀ S ∈ Q.parts, M.Indep (Subtype.val '' (S : Set M.E))}}
          (e₁ : Q'.1.parts ↪ Fin k) (e₂ : Q₀.1.parts ↪ Fin k),
          Q'.1 = Q₀.1 →
          (∀ S : Q'.1.parts, ∀ T : Q₀.1.parts, S.1 = T.1 → e₁ S = e₂ T) →
          (⟨Q', e₁⟩ :
            Σ Q : {Q : Finpartition (Finset.univ : Finset M.E) //
              ∀ S ∈ Q.parts, M.Indep (Subtype.val '' (S : Set M.E))},
              (Q.1.parts ↪ Fin k)) = ⟨Q₀, e₂⟩ := by
      rintro ⟨Q', hQ'⟩ ⟨Q₀, hQ₀⟩ e₁ e₂ hQeq hfe
      dsimp only at hQeq
      subst hQeq
      exact Sigma.ext rfl (heq_of_eq (DFunLike.ext e₁ e₂ fun S ↦ hfe S S rfl))
    refine hsigma _ _ hP_eq fun S₁ S₂ hSeq ↦ ?_
    dsimp only
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts S₂.2
    have hx₁ : x ∈ S₁.1 := hSeq.symm ▸ hx
    have hpart_x : (⟨(colorFiberFinpartition (M := M) g).part x,
        (colorFiberFinpartition (M := M) g).part_mem.2 (Finset.mem_univ x)⟩ :
        (colorFiberFinpartition (M := M) g).parts) = S₁ :=
      Subtype.ext ((colorFiberFinpartition (M := M) g).part_eq_of_mem S₁.2 hx₁)
    rw [← hpart_x, colorFiberEmbedding_apply_part g x]
    exact congrArg φ (Subtype.ext (P.part_eq_of_mem S₂.2 hx))

/-- Evaluating `arboricityPoly M` at any `k : ℕ` yields `arboricityCount M k`, the number of
`k`-tuples of independent subsets covering `M.E`. -/
theorem eval_arboricityPoly_natCast {α : Type*} (M : Matroid α) [M.Finite] (k : ℕ) :
    (arboricityPoly M).eval (k : ℤ) = (arboricityCount M k : ℤ) := by
  classical
  let _ : Fintype M.E := @Fintype.ofFinite M.E M.ground_finite.to_subtype
  rw [arboricityPoly_def, arboricityCount_def, Nat.card_eq_fintype_card,
    Fintype.card_congr (indepCoverEquivSigmaFinpartitionEmbedding M k), Fintype.card_sigma,
    Polynomial.eval_finsetSum, Nat.cast_sum]
  rw [← Finset.sum_subtype
    (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset M.E) ↦
      ∀ S ∈ P.parts, M.Indep (Subtype.val '' (S : Set M.E)))
    (fun _ ↦ by simp) (fun P ↦ (Fintype.card (P.parts ↪ Fin k) : ℤ))]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
    descPochhammer_eval_eq_descFactorial]

/-- Uniqueness of the arboricity polynomial: any integer polynomial agreeing with
`arboricityCount M k` at all `k : ℕ` equals `arboricityPoly M`. -/
theorem eq_arboricityPoly_of_eval_natCast {α : Type*} (M : Matroid α) [M.Finite]
    (p : Polynomial ℤ) (hp : ∀ k : ℕ, p.eval (k : ℤ) = (arboricityCount M k : ℤ)) :
    p = arboricityPoly M := by
  by_contra hne
  have hsub : p - arboricityPoly M ≠ 0 := sub_ne_zero.mpr hne
  have hroots : ∀ k : ℕ, (k : ℤ) ∈ (p - arboricityPoly M).roots := fun k ↦
    (Polynomial.mem_roots hsub).mpr (by simp [hp k, eval_arboricityPoly_natCast])
  have hinj : Function.Injective (fun k : ℕ ↦ (k : ℤ)) := Nat.cast_injective
  let S₀ : Finset ℤ := (Finset.range ((p - arboricityPoly M).roots.card + 1)).image Nat.cast
  have hsub_roots : S₀ ⊆ (p - arboricityPoly M).roots.toFinset := fun z hz ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr (hroots k)
  have hcard : S₀.card ≤ (p - arboricityPoly M).roots.card :=
    (Finset.card_le_card hsub_roots).trans (Multiset.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
  omega

/-- The arboricity polynomial of a finite matroid `M` has degree at most `M.E.ncard`. -/
theorem natDegree_arboricityPoly_le {α : Type*} (M : Matroid α) [M.Finite] :
    (arboricityPoly M).natDegree ≤ M.E.ncard := by
  classical
  let _ : Fintype M.E := @Fintype.ofFinite M.E M.ground_finite.to_subtype
  rw [arboricityPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun P _ ↦ ?_
  rw [descPochhammer_natDegree]
  have hle := P.card_parts_le_card
  rwa [Finset.card_univ, card_coe_eq_ncard] at hle

/-- When `M : Matroid (Fin n)` has `M.E = Set.univ`, mapping `arboricityPoly M` to `ℚ[X]` recovers
`schedulingPoly (arboricitySchedule M)`. -/
theorem map_arboricityPoly_eq_schedulingPoly {n : ℕ} {M : Matroid (Fin n)} (hE : M.E = Set.univ) :
    (arboricityPoly M).map (Int.castRingHom ℚ) = schedulingPoly (arboricitySchedule M) := by
  refine schedulingPoly_eq_of_eval_natCast _ _ fun k ↦ ?_
  rw [show (k : ℚ) = Int.castRingHom ℚ (k : ℤ) by simp, Polynomial.eval_map_apply,
    eval_arboricityPoly_natCast, ← arboricityCount_eq_schedulingCount hE k]
  simp

/-- Exact `f`-vector formula for `arboricitySchedule M`: `fCoeff (arboricitySchedule M) i` equals
`i!` times the number of `i`-block partitions of `M.E` into independent sets. -/
theorem fCoeff_arboricitySchedule_eq {n : ℕ} {M : Matroid (Fin n)} (hE : M.E = Set.univ) (i : ℕ) :
    let _ : DecidablePred (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
        #P.parts = i ∧ ∀ S ∈ P.parts, M.Indep (S : Set (Fin n))) := Classical.decPred _
    fCoeff (arboricitySchedule M) i =
      i.factorial * #{P : Finpartition (Finset.univ : Finset (Fin n)) |
        #P.parts = i ∧ ∀ S ∈ P.parts, M.Indep (S : Set (Fin n))} := by
  classical
  dsimp only
  have hS_iff : ∀ (P : Finpartition (Finset.univ : Finset (Fin n))) (e : P.parts ≃ Fin i),
      (arboricitySchedule M).evalSurj
        (fun x ↦ e ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩) ↔
      ∀ S ∈ P.parts, M.Indep (S : Set (Fin n)) := by
    intro P e
    rw [evalSurj_arboricitySchedule]
    constructor
    · intro h S hS
      rw [Matroid.indep_iff_forall_subset_not_isCircuit
        (fun x _ ↦ hE ▸ Set.mem_univ x)]
      intro C hCS hC
      let C₀ : Finset (Fin n) := C.toFinite.toFinset
      have hC₀ : (C₀ : Set (Fin n)) = C := Set.Finite.coe_toFinset _
      refine h C₀ (hC₀.symm ▸ hC) fun a ha b hb ↦ ?_
      have haS : a ∈ S := hCS (hC₀ ▸ ha)
      have hbS : b ∈ S := hCS (hC₀ ▸ hb)
      have hpa : P.part a = S := P.part_eq_of_mem hS haS
      have hpb : P.part b = S := P.part_eq_of_mem hS hbS
      congr 1
      exact Subtype.ext (hpa.trans hpb.symm)
    · intro h C hC heq
      obtain ⟨a₀, ha₀⟩ := hC.nonempty
      let S := P.part a₀
      have hS : S ∈ P.parts := P.part_mem.2 (Finset.mem_univ a₀)
      have hsub : (C : Set (Fin n)) ⊆ (S : Set (Fin n)) := fun b hb ↦ by
        have hpeq : (⟨P.part b, P.part_mem.2 (Finset.mem_univ b)⟩ : P.parts) =
            ⟨S, hS⟩ := e.injective (heq b hb a₀ ha₀)
        have hpeq' : P.part b = S := congrArg Subtype.val hpeq
        rw [← hpeq']
        exact P.mem_part (Finset.mem_univ b)
      exact hC.not_indep ((h S hS).subset hsub)
  let eqv := permInvariantSurjEquivSigmaFinpartition (i := i) (arboricitySchedule M)
    (evalSurj_arboricitySchedule_comp_perm M (i := i))
  rw [fCoeff_eq_card_surj, Fintype.card_congr eqv, Fintype.card_sigma]
  have hsub_eq : {P : Finpartition (Finset.univ : Finset (Fin n)) //
      #P.parts = i ∧ ∃ e : P.parts ≃ Fin i,
        (arboricitySchedule M).evalSurj
          (fun x ↦ e ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩)} ≃
      {P : Finpartition (Finset.univ : Finset (Fin n)) //
        #P.parts = i ∧ ∀ S ∈ P.parts, M.Indep (S : Set (Fin n))} :=
    Equiv.subtypeEquiv (Equiv.refl _) fun P ↦ by
      refine and_congr_right fun hcard ↦ ⟨fun ⟨e, he⟩ ↦ (hS_iff P e).mp he, fun h ↦ ?_⟩
      have hfc : Fintype.card P.parts = Fintype.card (Fin i) :=
        (Fintype.card_coe P.parts).trans (hcard.trans (Fintype.card_fin i).symm)
      let e := Fintype.equivOfCardEq hfc
      exact ⟨e, (hS_iff P e).mpr h⟩
  have hsum_eq :
      ∑ P : {P : Finpartition (Finset.univ : Finset (Fin n)) //
          #P.parts = i ∧ ∃ e : P.parts ≃ Fin i,
            (arboricitySchedule M).evalSurj
              (fun x ↦ e ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩)},
        Fintype.card (P.1.parts ≃ Fin i) =
      ∑ P : {P : Finpartition (Finset.univ : Finset (Fin n)) //
          #P.parts = i ∧ ∀ S ∈ P.parts, M.Indep (S : Set (Fin n))},
        i.factorial := by
    refine Fintype.sum_equiv hsub_eq _ _ fun P ↦ ?_
    have hcard : Fintype.card P.1.parts = i := (Fintype.card_coe P.1.parts).trans P.2.1
    rw [Fintype.card_congr (Equiv.equivCongr
        (Fintype.equivOfCardEq (hcard.trans (Fintype.card_fin i).symm)) (Equiv.refl (Fin i))),
      Fintype.card_perm, Fintype.card_fin]
  rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_subtype, smul_eq_mul, mul_comm]
  convert rfl

/-- Isomorphic finite matroids have the same arboricity polynomial. -/
theorem IsIso.arboricityPoly_eq {α β : Type*} {M : Matroid α} {N : Matroid β} [M.Finite]
    [N.Finite] (h : M.IsIso N) :
    arboricityPoly M = arboricityPoly N :=
  eq_arboricityPoly_of_eval_natCast N (arboricityPoly M) fun k ↦ by
    rw [eval_arboricityPoly_natCast, IsIso.arboricityCount_eq h k]

/-- Every finite matroid `M : Matroid α` is isomorphic to a matroid `N : Matroid (Fin M.E.ncard)`
with `N.E = Set.univ`, whose scheduling polynomial equals
`(arboricityPoly M).map (Int.castRingHom ℚ)`. -/
theorem exists_schedulingPoly_eq_map_arboricityPoly {α : Type*} (M : Matroid α) [M.Finite] :
    ∃ N : Matroid (Fin M.E.ncard), N.E = Set.univ ∧ M.IsIso N ∧
      schedulingPoly (arboricitySchedule N) = (arboricityPoly M).map (Int.castRingHom ℚ) := by
  classical
  let _ : Finite M.E := M.ground_finite.to_subtype
  have hcard : Nat.card M.E = M.E.ncard := Nat.card_coe_set_eq M.E
  let e : M.E ≃ Fin M.E.ncard := (Finite.equivFin M.E).trans (finCongr hcard)
  let N : Matroid (Fin M.E.ncard) := (M.restrictSubtype M.E).mapEquiv e
  have hNE : N.E = Set.univ := by
    simp [N, Matroid.mapEquiv_ground_eq, Matroid.restrictSubtype_ground]
  let eIsoGround : M.E ≃ N.E :=
    { toFun := fun x ↦ ⟨e x, hNE ▸ Set.mem_univ (e x)⟩
      invFun := fun y ↦ e.symm y.1
      left_inv := fun x ↦ e.symm_apply_apply x
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  have hIso : M.IsIso N := ⟨Matroid.Iso.ofForallIndep eIsoGround fun I ↦ by
    have himg : (Subtype.val : N.E → Fin M.E.ncard) '' (eIsoGround '' I) = e '' I := by
      ext j
      simp only [Set.mem_image, eIsoGround]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxj⟩ ↦ ⟨x, hx, hxj⟩,
        fun ⟨x, hx, hxj⟩ ↦ ⟨⟨e x, hNE ▸ Set.mem_univ _⟩, ⟨x, hx, rfl⟩, hxj⟩⟩
    dsimp only [N]
    rw [Matroid.mapEquiv_indep_iff, Matroid.restrictSubtype_indep_iff, himg,
      Equiv.symm_image_image]⟩
  refine ⟨N, hNE, hIso, ?_⟩
  rw [← map_arboricityPoly_eq_schedulingPoly hNE, IsIso.arboricityPoly_eq hIso]

/-- The arboricity polynomial of a finite free matroid `Matroid.freeOn E` is `X ^ E.ncard`. -/
@[simp, grind =]
theorem arboricityPoly_freeOn {α : Type*} (E : Set α) [Finite E] :
    arboricityPoly (Matroid.freeOn E) = Polynomial.X ^ E.ncard := by
  refine (eq_arboricityPoly_of_eval_natCast (Matroid.freeOn E) (Polynomial.X ^ E.ncard)
    fun k ↦ ?_).symm
  rw [Polynomial.eval_pow, Polynomial.eval_X, arboricityCount_freeOn E k, Nat.cast_pow]

/-- On a `Fintype α`, `arboricityPoly (Matroid.freeOn Set.univ) = X ^ Fintype.card α`. -/
theorem arboricityPoly_freeOn_univ {α : Type*} [Fintype α] :
    arboricityPoly (Matroid.freeOn (Set.univ : Set α)) = Polynomial.X ^ Fintype.card α := by
  simp [arboricityPoly_freeOn, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- `arboricityCount` is multiplicative under matroid direct sum `M.sum N`. -/
theorem arboricityCount_sum {α β : Type*} (M : Matroid α) (N : Matroid β) (k : ℕ) :
    arboricityCount (M.sum N) k = arboricityCount M k * arboricityCount N k := by
  classical
  let eSum : (M.sum N).E ≃ M.E ⊕ N.E :=
    { toFun := fun ⟨z, hz⟩ ↦ match z, hz with
        | .inl a, ha => .inl ⟨a, by simpa [Matroid.sum_ground] using ha⟩
        | .inr b, hb => .inr ⟨b, by simpa [Matroid.sum_ground] using hb⟩
      invFun := fun
        | .inl ⟨a, ha⟩ => ⟨.inl a, by simpa [Matroid.sum_ground] using ha⟩
        | .inr ⟨b, hb⟩ => ⟨.inr b, by simpa [Matroid.sum_ground] using hb⟩
      left_inv := fun ⟨z, hz⟩ ↦ by cases z <;> rfl
      right_inv := fun z ↦ by cases z <;> rfl }
  let eqv : {g : (M.sum N).E → Fin k // IsIndepCover (M.sum N) k g} ≃
      {g₁ : M.E → Fin k // IsIndepCover M k g₁} ×
        {g₂ : N.E → Fin k // IsIndepCover N k g₂} :=
    { toFun := fun g ↦
        ⟨⟨fun a ↦ g.1 (eSum.symm (.inl a)), fun t ↦ by
          have ht := (isIndepCover_iff.mp g.2) t
          rw [Matroid.sum_indep_iff] at ht
          have hpre : Sum.inl ⁻¹' {e | ∃ he : e ∈ (M.sum N).E, g.1 ⟨e, he⟩ = t} =
              {a | ∃ ha : a ∈ M.E, g.1 (eSum.symm (.inl ⟨a, ha⟩)) = t} := by
            ext a
            simp only [Set.mem_preimage, Set.mem_ofPred_eq]
            exact ⟨fun ⟨he, hge⟩ ↦ ⟨by simpa [Matroid.sum_ground] using he, hge⟩,
              fun ⟨ha, hga⟩ ↦ ⟨by simpa [Matroid.sum_ground] using ha, hga⟩⟩
          exact hpre ▸ ht.1⟩,
        ⟨fun b ↦ g.1 (eSum.symm (.inr b)), fun t ↦ by
          have ht := (isIndepCover_iff.mp g.2) t
          rw [Matroid.sum_indep_iff] at ht
          have hpre : Sum.inr ⁻¹' {e | ∃ he : e ∈ (M.sum N).E, g.1 ⟨e, he⟩ = t} =
              {b | ∃ hb : b ∈ N.E, g.1 (eSum.symm (.inr ⟨b, hb⟩)) = t} := by
            ext b
            simp only [Set.mem_preimage, Set.mem_ofPred_eq]
            exact ⟨fun ⟨he, hge⟩ ↦ ⟨by simpa [Matroid.sum_ground] using he, hge⟩,
              fun ⟨hb, hgb⟩ ↦ ⟨by simpa [Matroid.sum_ground] using hb, hgb⟩⟩
          exact hpre ▸ ht.2⟩⟩
      invFun := fun ⟨g₁, g₂⟩ ↦
        ⟨fun x ↦ Sum.elim g₁.1 g₂.1 (eSum x), fun t ↦ by
          rw [Matroid.sum_indep_iff]
          have hpre₁ : Sum.inl ⁻¹' {e | ∃ he : e ∈ (M.sum N).E,
              Sum.elim g₁.1 g₂.1 (eSum ⟨e, he⟩) = t} =
              {a | ∃ ha : a ∈ M.E, g₁.1 ⟨a, ha⟩ = t} := by
            ext a
            simp only [Set.mem_preimage, Set.mem_ofPred_eq]
            exact ⟨fun ⟨he, hge⟩ ↦ ⟨by simpa [Matroid.sum_ground] using he, hge⟩,
              fun ⟨ha, hga⟩ ↦ ⟨by simpa [Matroid.sum_ground] using ha, hga⟩⟩
          have hpre₂ : Sum.inr ⁻¹' {e | ∃ he : e ∈ (M.sum N).E,
              Sum.elim g₁.1 g₂.1 (eSum ⟨e, he⟩) = t} =
              {b | ∃ hb : b ∈ N.E, g₂.1 ⟨b, hb⟩ = t} := by
            ext b
            simp only [Set.mem_preimage, Set.mem_ofPred_eq]
            exact ⟨fun ⟨he, hge⟩ ↦ ⟨by simpa [Matroid.sum_ground] using he, hge⟩,
              fun ⟨hb, hgb⟩ ↦ ⟨by simpa [Matroid.sum_ground] using hb, hgb⟩⟩
          rw [hpre₁, hpre₂]
          exact ⟨(isIndepCover_iff.mp g₁.2) t, (isIndepCover_iff.mp g₂.2) t⟩⟩
      left_inv := fun g ↦ Subtype.ext <| funext fun ⟨z, hz⟩ ↦ by cases z <;> rfl
      right_inv := fun ⟨g₁, g₂⟩ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  rw [arboricityCount_def, arboricityCount_def, arboricityCount_def, Nat.card_congr eqv,
    Nat.card_prod]

/-- **Multiplicativity of the arboricity polynomial under direct sum**:
$\mathcal{A}_{M \oplus N} = \mathcal{A}_M \cdot \mathcal{A}_N$. -/
theorem arboricityPoly_sum {α β : Type*} (M : Matroid α) (N : Matroid β) [M.Finite] [N.Finite] :
    arboricityPoly (M.sum N) = arboricityPoly M * arboricityPoly N :=
  (eq_arboricityPoly_of_eval_natCast (M.sum N) (arboricityPoly M * arboricityPoly N) fun k ↦ by
    rw [Polynomial.eval_mul, eval_arboricityPoly_natCast, eval_arboricityPoly_natCast,
      arboricityCount_sum, Nat.cast_mul]).symm

/-! ### 3. Basic Properties and Boundary Witnesses (Proposition 4.2) -/

/-- For a matroid `M` with nonempty ground set, evaluating `arboricityPoly M` at `0` gives `0`. -/
@[simp]
theorem arboricityPoly_eval_zero {α : Type*} (M : Matroid α) [M.Finite] (hE : M.E.Nonempty) :
    (arboricityPoly M).eval 0 = 0 := by
  have hz : (0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
  rw [hz, eval_arboricityPoly_natCast]
  obtain ⟨e, he⟩ := hE
  have hcount : arboricityCount M 0 = 0 := by
    classical
    rw [arboricityCount_def, Nat.card_eq_zero]
    exact Or.inl ⟨fun g ↦ Fin.elim0 (g.1 ⟨e, he⟩)⟩
  simp [hcount]

/-- For a matroid `M` with nonempty ground set, the constant term of `arboricityPoly M` is `0`. -/
@[simp]
theorem arboricityPoly_coeff_zero {α : Type*} (M : Matroid α) [M.Finite] (hE : M.E.Nonempty) :
    (arboricityPoly M).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, arboricityPoly_eval_zero M hE]

/-- For a matroid `M` with nonempty ground set, `Polynomial.X` divides `arboricityPoly M`. -/
theorem X_dvd_arboricityPoly {α : Type*} (M : Matroid α) [M.Finite] (hE : M.E.Nonempty) :
    Polynomial.X ∣ arboricityPoly M :=
  Polynomial.X_dvd_iff.mpr (arboricityPoly_coeff_zero M hE)

private lemma sum_coeff_eq_eval_one (p : Polynomial ℤ) :
    ∑ i ∈ p.support, p.coeff i = p.eval 1 := by
  rw [Polynomial.eval_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private lemma isIndepCover_one_iff_indep {α : Type*} (M : Matroid α) (g : M.E → Fin 1) :
    IsIndepCover M 1 g ↔ M.Indep M.E := by
  rw [isIndepCover_iff]
  constructor
  · intro h
    have hset : {e | ∃ he : e ∈ M.E, g ⟨e, he⟩ = 0} = M.E := Set.ext fun e ↦
      ⟨fun ⟨he, _⟩ ↦ he, fun he ↦ ⟨he, Subsingleton.elim _ _⟩⟩
    rw [← hset]
    exact h 0
  · intro h t
    have hset : {e | ∃ he : e ∈ M.E, g ⟨e, he⟩ = t} = M.E := Set.ext fun e ↦
      ⟨fun ⟨he, _⟩ ↦ he, fun he ↦ ⟨he, Subsingleton.elim _ _⟩⟩
    rw [hset]
    exact h

/-- Evaluating `arboricityPoly M` at `1` equals `1` when `M` is free (`M.Indep M.E`). -/
theorem arboricityPoly_eval_one_of_indep {α : Type*} (M : Matroid α) [M.Finite]
    (hM : M.Indep M.E) :
    (arboricityPoly M).eval 1 = 1 := by
  have h1 : (1 : ℤ) = ((1 : ℕ) : ℤ) := rfl
  rw [h1, eval_arboricityPoly_natCast]
  classical
  let _ : Fintype M.E := @Fintype.ofFinite M.E M.ground_finite.to_subtype
  rw [arboricityCount_def, Nat.card_eq_fintype_card]
  have hcard : Fintype.card {g : M.E → Fin 1 // IsIndepCover M 1 g} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨fun _ ↦ 0, (isIndepCover_one_iff_indep M _).mpr hM⟩,
      fun g ↦ Subtype.ext (funext fun x ↦ Subsingleton.elim _ _)⟩
  rw [hcard, Nat.cast_one]

/-- Evaluating `arboricityPoly M` at `1` equals `0` when `M` is not free (`¬ M.Indep M.E`). -/
theorem arboricityPoly_eval_one_of_not_indep {α : Type*} (M : Matroid α) [M.Finite]
    (hM : ¬ M.Indep M.E) :
    (arboricityPoly M).eval 1 = 0 := by
  have h1 : (1 : ℤ) = ((1 : ℕ) : ℤ) := rfl
  rw [h1, eval_arboricityPoly_natCast]
  classical
  let _ : Fintype M.E := @Fintype.ofFinite M.E M.ground_finite.to_subtype
  rw [arboricityCount_def, Nat.card_eq_fintype_card]
  have hcard : Fintype.card {g : M.E → Fin 1 // IsIndepCover M 1 g} = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun g ↦ hM ((isIndepCover_one_iff_indep M g.1).mp g.2)⟩
  rw [hcard, Nat.cast_zero]

/-- The sum of the coefficients of `arboricityPoly M` equals `1` when `M` is free. -/
theorem sum_coeff_arboricityPoly_of_indep {α : Type*} (M : Matroid α) [M.Finite]
    (hM : M.Indep M.E) :
    ∑ i ∈ (arboricityPoly M).support, (arboricityPoly M).coeff i = 1 :=
  (sum_coeff_eq_eval_one _).trans (arboricityPoly_eval_one_of_indep M hM)

/-- The sum of the coefficients of `arboricityPoly M` equals `0` when `M` is not free. -/
theorem sum_coeff_arboricityPoly_of_not_indep {α : Type*} (M : Matroid α) [M.Finite]
    (hM : ¬ M.Indep M.E) :
    ∑ i ∈ (arboricityPoly M).support, (arboricityPoly M).coeff i = 0 :=
  (sum_coeff_eq_eval_one _).trans (arboricityPoly_eval_one_of_not_indep M hM)

/-- The sum of the coefficients of `arboricityPoly M` equals `1` if `M = Matroid.freeOn M.E` and
`0` otherwise. -/
theorem sum_coeff_arboricityPoly_eq_ite {α : Type*} (M : Matroid α) [M.Finite]
    [Decidable (M = Matroid.freeOn M.E)] :
    ∑ i ∈ (arboricityPoly M).support, (arboricityPoly M).coeff i =
      if M = Matroid.freeOn M.E then 1 else 0 := by
  by_cases hM : M = Matroid.freeOn M.E
  · rw [ite_eq_left hM]
    exact sum_coeff_arboricityPoly_of_indep M (Matroid.ground_indep_iff_eq_freeOn.mpr hM)
  · rw [ite_eq_right hM]
    exact sum_coeff_arboricityPoly_of_not_indep M (mt Matroid.ground_indep_iff_eq_freeOn.mp hM)

/-- The coefficient sum of `arboricityPoly M` equals `1` if and only if
`M = Matroid.freeOn M.E`. -/
theorem arboricityPoly_eval_one_eq_one_iff {α : Type*} (M : Matroid α) [M.Finite] :
    (arboricityPoly M).eval 1 = 1 ↔ M = Matroid.freeOn M.E := by
  rw [← Matroid.ground_indep_iff_eq_freeOn]
  by_cases hM : M.Indep M.E
  · simp [arboricityPoly_eval_one_of_indep M hM, hM]
  · simp [arboricityPoly_eval_one_of_not_indep M hM, hM]

private lemma arboricityPoly_split_bot {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless]
    [Fintype M.E] [DecidableEq M.E]
    [DecidablePred fun P : Finpartition (Finset.univ : Finset M.E) ↦
      ∀ S ∈ P.parts, M.Indep (Subtype.val '' (S : Set M.E))] :
    arboricityPoly M =
      descPochhammer ℤ M.E.ncard +
        ∑ P ∈ (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset M.E) ↦
            ∀ S ∈ P.parts, M.Indep (Subtype.val '' (S : Set M.E))).erase ⊥,
          descPochhammer ℤ P.parts.card := by
  rw [arboricityPoly_def]
  have hbot_mem : (⊥ : Finpartition (Finset.univ : Finset M.E)) ∈
      Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset M.E) ↦
        ∀ S ∈ P.parts, M.Indep (Subtype.val '' (S : Set M.E))) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun S hS ↦ ?_⟩
    obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.1 hS
    simpa [Matroid.indep_singleton] using M.isNonloop_of_loopless x.2
  have hbot_card : (⊥ : Finpartition (Finset.univ : Finset M.E)).parts.card = M.E.ncard := by
    rw [Finpartition.card_bot, Finset.card_univ, card_coe_eq_ncard M.E]
  rw [← Finset.add_sum_erase _ _ hbot_mem, hbot_card]

private lemma card_parts_lt_of_ne_bot {α : Type*} (M : Matroid α)
    [Fintype M.E] [DecidableEq M.E] (P : Finpartition (Finset.univ : Finset M.E)) (hP : P ≠ ⊥) :
    P.parts.card < M.E.ncard := by
  have hle : P.parts.card ≤ M.E.ncard := by
    have h := P.card_parts_le_card
    rwa [Finset.card_univ, card_coe_eq_ncard M.E] at h
  refine lt_of_le_of_ne hle fun heq ↦ hP ?_
  have hbot_le : (⊥ : Finpartition (Finset.univ : Finset M.E)) ≤ P := bot_le
  have hbot_card : (⊥ : Finpartition (Finset.univ : Finset M.E)).parts.card = M.E.ncard := by
    rw [Finpartition.card_bot, Finset.card_univ, card_coe_eq_ncard M.E]
  exact (Finpartition.eq_of_le_of_card_parts_le hbot_le (by omega)).symm

/-- For any finite loopless matroid `M`, `arboricityPoly M` is monic. -/
theorem monic_arboricityPoly_of_loopless {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless] :
    (arboricityPoly M).Monic := by
  classical
  let _ : Fintype M.E := @Fintype.ofFinite M.E M.ground_finite.to_subtype
  rw [arboricityPoly_split_bot M]
  refine (monic_descPochhammer ℤ M.E.ncard).add_of_left ?_
  rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero (monic_descPochhammer ℤ M.E.ncard)),
    descPochhammer_natDegree]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (by simp)]
  intro P hP
  rw [Finset.mem_erase] at hP
  rw [Polynomial.degree_eq_natDegree
      (Polynomial.Monic.ne_zero (monic_descPochhammer ℤ P.parts.card)),
    descPochhammer_natDegree]
  exact_mod_cast card_parts_lt_of_ne_bot M P hP.1

/-- For any finite loopless matroid `M`, the degree of `arboricityPoly M` equals `M.E.ncard`. -/
theorem natDegree_arboricityPoly_of_loopless {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless] :
    (arboricityPoly M).natDegree = M.E.ncard := by
  classical
  let _ : Fintype M.E := @Fintype.ofFinite M.E M.ground_finite.to_subtype
  rw [arboricityPoly_split_bot M]
  set R : Polynomial ℤ :=
    ∑ P ∈ (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset M.E) ↦
        ∀ S ∈ P.parts, M.Indep (Subtype.val '' (S : Set M.E))).erase ⊥,
      descPochhammer ℤ P.parts.card
  rcases eq_or_ne R 0 with hR | hR
  · rw [hR, add_zero, descPochhammer_natDegree]
  · have hdeg : R.degree < (descPochhammer ℤ M.E.ncard).degree := by
      rw [Polynomial.degree_eq_natDegree
          (Polynomial.Monic.ne_zero (monic_descPochhammer ℤ M.E.ncard)),
        descPochhammer_natDegree]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (by simp)]
      intro P hP
      rw [Finset.mem_erase] at hP
      rw [Polynomial.degree_eq_natDegree
          (Polynomial.Monic.ne_zero (monic_descPochhammer ℤ P.parts.card)),
        descPochhammer_natDegree]
      exact_mod_cast card_parts_lt_of_ne_bot M P hP.1
    have hnat : R.natDegree < (descPochhammer ℤ M.E.ncard).natDegree :=
      Polynomial.natDegree_lt_natDegree hR hdeg
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hnat, descPochhammer_natDegree]

/-- Boundary witness for the empty-ground-set case: on `Matroid.freeOn ∅` over `Fin 0`,
`arboricityPoly M = 1`, so its constant term is `1 ≠ 0` and `Polynomial.X` does not divide it. -/
theorem arboricityPoly_emptyOn_zero :
    let M : Matroid (Fin 0) := Matroid.freeOn ∅
    arboricityPoly M = 1 ∧ (arboricityPoly M).eval 0 = 1 ∧
      (arboricityPoly M).coeff 0 ≠ 0 ∧ ¬ Polynomial.X ∣ arboricityPoly M := by
  intro M
  have hpoly : arboricityPoly M = 1 := by
    dsimp only [M]
    rw [arboricityPoly_freeOn]
    simp
  refine ⟨hpoly, ?_, ?_, ?_⟩
  · simp [hpoly]
  · simp [hpoly]
  · simp [hpoly, Polynomial.X_dvd_iff]

/-- Boundary witness for constant/degree edge case: on the all-loop matroid
`Matroid.loopyOn Set.univ` over `Fin 2`, `arboricityPoly M = 0`, which is not monic and has
`natDegree = 0 ≠ M.E.ncard = 2`. -/
theorem arboricityPoly_loopyOn_two :
    let M : Matroid (Fin 2) := Matroid.loopyOn Set.univ
    arboricityPoly M = 0 ∧ ¬ (arboricityPoly M).Monic ∧
      (arboricityPoly M).natDegree ≠ M.E.ncard := by
  intro M
  have hcount : ∀ k : ℕ, arboricityCount M k = 0 := fun k ↦ by
    classical
    rw [arboricityCount_def, Nat.card_eq_zero]
    refine Or.inl ⟨fun g ↦ ?_⟩
    have hind := (isIndepCover_iff.mp g.2) (g.1 ⟨0, Set.mem_univ _⟩)
    rw [Matroid.loopyOn_indep_iff] at hind
    have h0 : (0 : Fin 2) ∈ {e | ∃ he : e ∈ M.E, g.1 ⟨e, he⟩ = g.1 ⟨0, Set.mem_univ _⟩} :=
      ⟨Set.mem_univ _, rfl⟩
    rw [hind] at h0
    exact h0
  have hpoly : arboricityPoly M = 0 :=
    (eq_arboricityPoly_of_eval_natCast M 0 fun k ↦ by simp [hcount k]).symm
  refine ⟨hpoly, ?_, ?_⟩
  · simp [hpoly]
  · simp [hpoly, M, Set.ncard_univ]

end Papers.arxiv_2505_02822

end
