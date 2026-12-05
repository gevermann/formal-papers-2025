module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siye Wu, Haoran Yang, "On a new filtration
   of the variational bicomplex", arXiv:2512.24931, https://arxiv.org/abs/2512.24931. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.JetBundle.InteriorEuler
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Definitions for the Jet-Order Filtration of the Variational Bicomplex

Core definitions from Sections 2–4 of Siye Wu and Haoran Yang, *On a new filtration of the
variational bicomplex* (`arXiv:2512.24931v1`):

- Total jet order `jetOrderSet` of a basis multi-generator subset `S : Finset (ContactGen m q)`.
- Ascending jet-order filtration `filtTopVertForm` ($F^l \Omega^{n,s}$), its strict predecessor
  `prevFiltTopVertForm` ($F^{l-1} \Omega^{n,s}$, with $F^{-1} = 0$), homogeneous summands
  `homogTopVertForm`, opposite descending filtration `descFiltTopVertForm` (${}'F^l \Omega^{n,s}$),
  and associated graded $\mathcal{R}^\infty$-modules `grTopVertForm` ($\mathrm{Gr}^l \Omega^{n,s}$).
- The zero-order-factor $\mathcal{R}^\infty$-submodule `topVertFormZero` ($\Omega^{n,s}_0$), its
  induced filtration `filtTopVertFormZero` ($F^l \Omega^{n,s}_0$), predecessor
  `prevFiltTopVertFormZero` ($F^{l-1} \Omega^{n,s}_0$), homogeneous summands
  `homogTopVertFormZero`, and associated graded modules `grTopVertFormZero`
  ($\mathrm{Gr}^l \Omega^{n,s}_0$).
- The induced filtration `filtFunctionalForms` ($F^l \mathcal{F}^s$), predecessor
  `prevFiltFunctionalForms` ($F^{l-1} \mathcal{F}^s$), and associated graded $\mathbb{R}$-vector
  spaces `grFunctionalForms` ($\mathrm{Gr}^l \mathcal{F}^s$) on functional $s$-forms.
-/

public section

namespace Papers.arxiv_2512_24931

open Manifold

/-! ### 1. Total jet order on contact basis subsets -/

/-- Total jet order $|I_1| + \cdots + |I_s|$ of a finite set of contact generators. -/
def jetOrderSet {m q : ℕ} (S : Finset (ContactGen m q)) : ℕ :=
  S.sum ContactGen.order

theorem jetOrderSet_def {m q : ℕ} (S : Finset (ContactGen m q)) :
    jetOrderSet S = S.sum ContactGen.order := by rfl

@[simp] theorem jetOrderSet_empty {m q : ℕ} :
    jetOrderSet (∅ : Finset (ContactGen m q)) = 0 :=
  Finset.sum_empty

@[simp] theorem jetOrderSet_singleton {m q : ℕ} (g : ContactGen m q) :
    jetOrderSet ({g} : Finset (ContactGen m q)) = g.order :=
  Finset.sum_singleton _ _

/-- Predicate asserting that a finite set of contact generators contains at least one
zero-order generator $\theta^\alpha = \theta^\alpha_0$. -/
def HasZeroOrderGen {m q : ℕ} (S : Finset (ContactGen m q)) : Prop :=
  ∃ g ∈ S, g.jet = 0

theorem hasZeroOrderGen_iff {m q : ℕ} (S : Finset (ContactGen m q)) :
    HasZeroOrderGen S ↔ ∃ g ∈ S, g.jet = 0 := Iff.rfl

/-! ### 2. Filtration and associated graded modules on $\Omega^{m,s}$ -/

/-- The $\mathcal{R}^\infty$-submodule of `TopVertForm m q s` whose basis support satisfies a
predicate `P` on `Finset (ContactGen m q)`. -/
noncomputable def topVertFormBySupport (m q s : ℕ) (P : Finset (ContactGen m q) → Prop) :
    Submodule (JetSmoothRing m q) (TopVertForm m q s) where
  carrier := {ω | ∀ S, (contactAlgBasis m q).repr (ω : ContactAlgebra m q) S ≠ 0 → P S}
  add_mem' {x y} hx hy S hS := by
    have hxy : (contactAlgBasis m q).repr (x : ContactAlgebra m q) S ≠ 0 ∨
        (contactAlgBasis m q).repr (y : ContactAlgebra m q) S ≠ 0 := by
      by_contra h
      push Not at h
      apply hS
      simp [map_add, h.1, h.2]
    exact hxy.elim (hx S) (hy S)
  zero_mem' S hS := absurd (by simp) hS
  smul_mem' c x hx S hS := by
    apply hx S
    intro h0
    apply hS
    simp [map_smul, h0]

@[simp] theorem mem_topVertFormBySupport {m q s : ℕ} {P : Finset (ContactGen m q) → Prop}
    {ω : TopVertForm m q s} :
    ω ∈ topVertFormBySupport m q s P ↔
      ∀ S, (contactAlgBasis m q).repr (ω : ContactAlgebra m q) S ≠ 0 → P S := Iff.rfl

/-- Ascending jet-order filtration $F^l \Omega^{m,s}$ (`filt.tex` Section 2, line 274). -/
noncomputable def filtTopVertForm (m q s l : ℕ) :
    Submodule (JetSmoothRing m q) (TopVertForm m q s) :=
  topVertFormBySupport m q s (fun S ↦ jetOrderSet S ≤ l)

/-- Previous filtration step $F^{l-1} \Omega^{m,s}$ (with $F^{-1} \Omega^{m,s} = 0$). -/
noncomputable def prevFiltTopVertForm (m q s l : ℕ) :
    Submodule (JetSmoothRing m q) (TopVertForm m q s) :=
  topVertFormBySupport m q s (fun S ↦ jetOrderSet S < l)

/-- Homogeneous degree-$l$ jet-order summand inside $\Omega^{m,s}$. -/
noncomputable def homogTopVertForm (m q s l : ℕ) :
    Submodule (JetSmoothRing m q) (TopVertForm m q s) :=
  topVertFormBySupport m q s (fun S ↦ jetOrderSet S = l)

/-- Opposite descending jet-order filtration ${}'F^l \Omega^{m,s}$ (`filt.tex` line 295). -/
noncomputable def descFiltTopVertForm (m q s l : ℕ) :
    Submodule (JetSmoothRing m q) (TopVertForm m q s) :=
  topVertFormBySupport m q s (fun S ↦ l ≤ jetOrderSet S)

@[simp] theorem mem_filtTopVertForm {m q s l : ℕ} {ω : TopVertForm m q s} :
    ω ∈ filtTopVertForm m q s l ↔
      ∀ S, (contactAlgBasis m q).repr (ω : ContactAlgebra m q) S ≠ 0 → jetOrderSet S ≤ l :=
  Iff.rfl

@[simp] theorem mem_prevFiltTopVertForm {m q s l : ℕ} {ω : TopVertForm m q s} :
    ω ∈ prevFiltTopVertForm m q s l ↔
      ∀ S, (contactAlgBasis m q).repr (ω : ContactAlgebra m q) S ≠ 0 → jetOrderSet S < l :=
  Iff.rfl

@[simp] theorem mem_homogTopVertForm {m q s l : ℕ} {ω : TopVertForm m q s} :
    ω ∈ homogTopVertForm m q s l ↔
      ∀ S, (contactAlgBasis m q).repr (ω : ContactAlgebra m q) S ≠ 0 → jetOrderSet S = l :=
  Iff.rfl

@[simp] theorem mem_descFiltTopVertForm {m q s l : ℕ} {ω : TopVertForm m q s} :
    ω ∈ descFiltTopVertForm m q s l ↔
      ∀ S, (contactAlgBasis m q).repr (ω : ContactAlgebra m q) S ≠ 0 → l ≤ jetOrderSet S :=
  Iff.rfl

@[simp] theorem prevFiltTopVertForm_zero (m q s : ℕ) :
    prevFiltTopVertForm m q s 0 = ⊥ := by
  ext ω
  simp only [mem_prevFiltTopVertForm, Nat.not_lt_zero, imp_false, not_not, Submodule.mem_bot]
  constructor
  · intro h
    ext
    apply (contactAlgBasis m q).repr.injective
    ext S
    simp [h S]
  · rintro rfl S
    simp

@[simp] theorem prevFiltTopVertForm_succ (m q s l : ℕ) :
    prevFiltTopVertForm m q s (l + 1) = filtTopVertForm m q s l := by
  ext ω
  simp

theorem prevFiltTopVertForm_le_filtTopVertForm (m q s l : ℕ) :
    prevFiltTopVertForm m q s l ≤ filtTopVertForm m q s l :=
  fun _ h S hS ↦ (h S hS).le

/-- The associated graded $\mathcal{R}^\infty$-module $\mathrm{Gr}^l \Omega^{m,s}
= F^l \Omega^{m,s} / F^{l-1} \Omega^{m,s}$ (`filt.tex` line 278). -/
abbrev GrTopVertForm (m q s l : ℕ) : Type :=
  (filtTopVertForm m q s l) ⧸
    (prevFiltTopVertForm m q s l).comap (filtTopVertForm m q s l).subtype

/-! ### 3. The submodule $\Omega^{m,s}_0$, its filtration, and associated graded modules -/

/-- The $\mathcal{R}^\infty$-submodule $\Omega^{m,s}_0 \subset \Omega^{m,s}$ generated by forms
containing at least one zero-order contact $1$-form $\theta^{\alpha_1}$ (`filt.tex` line 303). -/
noncomputable def topVertFormZero (m q s : ℕ) :
    Submodule (JetSmoothRing m q) (TopVertForm m q s) :=
  topVertFormBySupport m q s HasZeroOrderGen

/-- Induced ascending filtration $F^l \Omega^{m,s}_0 = \Omega^{m,s}_0 \cap F^l \Omega^{m,s}$
(`filt.tex` line 308). -/
noncomputable def filtTopVertFormZero (m q s l : ℕ) :
    Submodule (JetSmoothRing m q) (TopVertForm m q s) :=
  topVertFormZero m q s ⊓ filtTopVertForm m q s l

/-- Previous filtration step $F^{l-1} \Omega^{m,s}_0 = \Omega^{m,s}_0 \cap F^{l-1} \Omega^{m,s}$
(with $F^{-1} \Omega^{m,s}_0 = 0$). -/
noncomputable def prevFiltTopVertFormZero (m q s l : ℕ) :
    Submodule (JetSmoothRing m q) (TopVertForm m q s) :=
  topVertFormZero m q s ⊓ prevFiltTopVertForm m q s l

/-- Homogeneous degree-$l$ summand inside $\Omega^{m,s}_0$. -/
noncomputable def homogTopVertFormZero (m q s l : ℕ) :
    Submodule (JetSmoothRing m q) (TopVertForm m q s) :=
  topVertFormZero m q s ⊓ homogTopVertForm m q s l

@[simp] theorem mem_topVertFormZero {m q s : ℕ} {ω : TopVertForm m q s} :
    ω ∈ topVertFormZero m q s ↔
      ∀ S, (contactAlgBasis m q).repr (ω : ContactAlgebra m q) S ≠ 0 → HasZeroOrderGen S :=
  Iff.rfl

theorem filtTopVertFormZero_def (m q s l : ℕ) :
    filtTopVertFormZero m q s l = topVertFormZero m q s ⊓ filtTopVertForm m q s l := by rfl

theorem prevFiltTopVertFormZero_def (m q s l : ℕ) :
    prevFiltTopVertFormZero m q s l = topVertFormZero m q s ⊓ prevFiltTopVertForm m q s l := by rfl

theorem homogTopVertFormZero_def (m q s l : ℕ) :
    homogTopVertFormZero m q s l = topVertFormZero m q s ⊓ homogTopVertForm m q s l := by rfl

@[simp] theorem mem_filtTopVertFormZero {m q s l : ℕ} {ω : TopVertForm m q s} :
    ω ∈ filtTopVertFormZero m q s l ↔
      ω ∈ topVertFormZero m q s ∧ ω ∈ filtTopVertForm m q s l := Iff.rfl

@[simp] theorem mem_prevFiltTopVertFormZero {m q s l : ℕ} {ω : TopVertForm m q s} :
    ω ∈ prevFiltTopVertFormZero m q s l ↔
      ω ∈ topVertFormZero m q s ∧ ω ∈ prevFiltTopVertForm m q s l := Iff.rfl

@[simp] theorem mem_homogTopVertFormZero {m q s l : ℕ} {ω : TopVertForm m q s} :
    ω ∈ homogTopVertFormZero m q s l ↔
      ω ∈ topVertFormZero m q s ∧ ω ∈ homogTopVertForm m q s l := Iff.rfl

@[simp] theorem prevFiltTopVertFormZero_zero (m q s : ℕ) :
    prevFiltTopVertFormZero m q s 0 = ⊥ := by
  simp [prevFiltTopVertFormZero]

@[simp] theorem prevFiltTopVertFormZero_succ (m q s l : ℕ) :
    prevFiltTopVertFormZero m q s (l + 1) = filtTopVertFormZero m q s l := by
  simp [prevFiltTopVertFormZero, filtTopVertFormZero]

theorem prevFiltTopVertFormZero_le_filtTopVertFormZero (m q s l : ℕ) :
    prevFiltTopVertFormZero m q s l ≤ filtTopVertFormZero m q s l :=
  inf_le_inf_left _ (prevFiltTopVertForm_le_filtTopVertForm m q s l)

/-- The associated graded $\mathcal{R}^\infty$-module $\mathrm{Gr}^l \Omega^{m,s}_0
= F^l \Omega^{m,s}_0 / F^{l-1} \Omega^{m,s}_0$ (`filt.tex` line 312). -/
abbrev GrTopVertFormZero (m q s l : ℕ) : Type :=
  (filtTopVertFormZero m q s l) ⧸
    (prevFiltTopVertFormZero m q s l).comap (filtTopVertFormZero m q s l).subtype

/-! ### 4. Induced filtration and associated graded spaces on functional forms $\mathcal{F}^s$ -/

/-- Induced ascending filtration $F^l \mathcal{F}^s = \mathcal{F}^s \cap F^l \Omega^{m,s}_0$
(`filt.tex` line 450), as an $\mathbb{R}$-linear subspace of `TopVertForm m q s`. -/
noncomputable def filtFunctionalForms (m q s l : ℕ) :
    Submodule ℝ (TopVertForm m q s) :=
  functionalForms m q s ⊓ (filtTopVertFormZero m q s l).restrictScalars ℝ

/-- Previous filtration step $F^{l-1} \mathcal{F}^s = \mathcal{F}^s \cap F^{l-1} \Omega^{m,s}_0$
(with $F^{-1} \mathcal{F}^s = 0$). -/
noncomputable def prevFiltFunctionalForms (m q s l : ℕ) :
    Submodule ℝ (TopVertForm m q s) :=
  functionalForms m q s ⊓ (prevFiltTopVertFormZero m q s l).restrictScalars ℝ

theorem filtFunctionalForms_def (m q s l : ℕ) :
    filtFunctionalForms m q s l =
      functionalForms m q s ⊓ (filtTopVertFormZero m q s l).restrictScalars ℝ := by rfl

theorem prevFiltFunctionalForms_def (m q s l : ℕ) :
    prevFiltFunctionalForms m q s l =
      functionalForms m q s ⊓ (prevFiltTopVertFormZero m q s l).restrictScalars ℝ := by rfl

@[simp] theorem mem_filtFunctionalForms {m q s l : ℕ} {ω : TopVertForm m q s} :
    ω ∈ filtFunctionalForms m q s l ↔
      ω ∈ functionalForms m q s ∧ ω ∈ filtTopVertFormZero m q s l := Iff.rfl

@[simp] theorem mem_prevFiltFunctionalForms {m q s l : ℕ} {ω : TopVertForm m q s} :
    ω ∈ prevFiltFunctionalForms m q s l ↔
      ω ∈ functionalForms m q s ∧ ω ∈ prevFiltTopVertFormZero m q s l := Iff.rfl

@[simp] theorem prevFiltFunctionalForms_zero (m q s : ℕ) :
    prevFiltFunctionalForms m q s 0 = ⊥ := by
  simp [prevFiltFunctionalForms]

@[simp] theorem prevFiltFunctionalForms_succ (m q s l : ℕ) :
    prevFiltFunctionalForms m q s (l + 1) = filtFunctionalForms m q s l := by
  simp [prevFiltFunctionalForms, filtFunctionalForms]

theorem prevFiltFunctionalForms_le_filtFunctionalForms (m q s l : ℕ) :
    prevFiltFunctionalForms m q s l ≤ filtFunctionalForms m q s l :=
  inf_le_inf_left _ (prevFiltTopVertFormZero_le_filtTopVertFormZero m q s l)

/-- The associated graded $\mathbb{R}$-vector space $\mathrm{Gr}^l \mathcal{F}^s
= F^l \mathcal{F}^s / F^{l-1} \mathcal{F}^s$ (`filt.tex` line 455). -/
abbrev GrFunctionalForms (m q s l : ℕ) : Type :=
  (filtFunctionalForms m q s l) ⧸
    (prevFiltFunctionalForms m q s l).comap (filtFunctionalForms m q s l).subtype

end Papers.arxiv_2512_24931
