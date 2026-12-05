module

public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Defs

import Mathlib.Analysis.Real.Cardinality

/-!
# Cover-Preserving Bijection Approximation

Formalization of the cover-preserving bijection approximation theorem from Section 3 of S. A.
Bogatyi, E. A. Reznichenko, and A. A. Tuzhilin,
*Surjective Mappings in the Hyers--Ulam Theorem and the Gromov--Hausdorff Distance*
(`arXiv:2512.22776`, `ghm-10english.tex`).

Given sets $X$ and $Y$ of the same cardinality together with covers $\mathcal{L}_X$ of $X$ and
$\mathcal{L}_Y$ of $Y$ whose members all have full cardinality ($\#V = \#X$ for
$V \in \mathcal{L}_X$ and $\#U = \#Y$ for $U \in \mathcal{L}_Y$), any pair of maps
$f : X \to Y$ and $g : Y \to X$ can be approximated by a bijection $f' : X \simeq Y$ so that
every $x \in X$ belongs either to
$X_I = \{x \mid \exists U \in \mathcal{L}_Y,\, f'(x) \in U \land f(x) \in U\}$ or to
$X_{II} = \{x \mid \exists V \in \mathcal{L}_X,\, g(f'(x)) \in V \land x \in V\}$.

## Main declarations

- `Papers.arxiv_2512_22776.approxBranchI`,
  `Papers.arxiv_2512_22776.approxBranchI_def`,
  `Papers.arxiv_2512_22776.mem_approxBranchI_iff`:
  the branch-$I$ set $X_I$ where $f'(x)$ and $f(x)$ lie in a common member of $\mathcal{L}_Y$.
- `Papers.arxiv_2512_22776.approxBranchII`,
  `Papers.arxiv_2512_22776.approxBranchII_def`,
  `Papers.arxiv_2512_22776.mem_approxBranchII_iff`:
  the branch-$II$ set $X_{II}$ where $g(f'(x))$ and $x$ lie in a common member of $\mathcal{L}_X$.
- `Papers.arxiv_2512_22776.exists_bijection_mem_cover`:
  the same-universe cover-preserving bijection approximation theorem.
- `Papers.arxiv_2512_22776.exists_bijection_mem_cover_lift`:
  the cross-universe version for $X : \mathrm{Type}\ u$, $Y : \mathrm{Type}\ v$ with
  `Cardinal.lift.{v} #X = Cardinal.lift.{u} #Y`.
- `Papers.arxiv_2512_22776.exists_bijection_mem_cover_real_witness`:
  nontrivial witness on $\mathbb{R}$ equipped with open unit-interval covers.

## Source correspondence

In `ghm-10english.tex`, Section 3:

- Sets $X_I$ and $X_{II}$ (`line 225`):
  `Papers.arxiv_2512_22776.approxBranchI`,
  `Papers.arxiv_2512_22776.approxBranchI_def`,
  `Papers.arxiv_2512_22776.mem_approxBranchI_iff`,
  `Papers.arxiv_2512_22776.approxBranchII`,
  `Papers.arxiv_2512_22776.approxBranchII_def`,
  `Papers.arxiv_2512_22776.mem_approxBranchII_iff`
- Main approximation theorem:
  `Papers.arxiv_2512_22776.exists_bijection_mem_cover`,
  `Papers.arxiv_2512_22776.exists_bijection_mem_cover_lift`,
  `Papers.arxiv_2512_22776.exists_bijection_mem_cover_real_witness`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_22776

open Function
open scoped Cardinal

section Definitions

/-- Elements $x \in X$ at which $f'(x)$ and $f(x)$ lie in a common member of the cover
$\mathcal{L}_Y$. -/
def approxBranchI {X Y : Type*} (ℒY : Set (Set Y)) (f f' : X → Y) : Set X :=
  {x | ∃ U ∈ ℒY, f' x ∈ U ∧ f x ∈ U}

/-- Definitional unfolding of `Papers.arxiv_2512_22776.approxBranchI`. -/
lemma approxBranchI_def {X Y : Type*} (ℒY : Set (Set Y)) (f f' : X → Y) :
    approxBranchI ℒY f f' = {x | ∃ U ∈ ℒY, f' x ∈ U ∧ f x ∈ U} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2512_22776.approxBranchI`. -/
@[simp, grind =]
lemma mem_approxBranchI_iff {X Y : Type*} {ℒY : Set (Set Y)} {f f' : X → Y} {x : X} :
    x ∈ approxBranchI ℒY f f' ↔ ∃ U ∈ ℒY, f' x ∈ U ∧ f x ∈ U := by
  rfl

/-- Elements $x \in X$ at which $g(f'(x))$ and $x$ lie in a common member of the cover
$\mathcal{L}_X$. -/
def approxBranchII {X Y : Type*} (ℒX : Set (Set X)) (g : Y → X) (f' : X → Y) : Set X :=
  {x | ∃ V ∈ ℒX, g (f' x) ∈ V ∧ x ∈ V}

/-- Definitional unfolding of `Papers.arxiv_2512_22776.approxBranchII`. -/
lemma approxBranchII_def {X Y : Type*} (ℒX : Set (Set X)) (g : Y → X) (f' : X → Y) :
    approxBranchII ℒX g f' = {x | ∃ V ∈ ℒX, g (f' x) ∈ V ∧ x ∈ V} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2512_22776.approxBranchII`. -/
@[simp, grind =]
lemma mem_approxBranchII_iff {X Y : Type*} {ℒX : Set (Set X)} {g : Y → X} {f' : X → Y} {x : X} :
    x ∈ approxBranchII ℒX g f' ↔ ∃ V ∈ ℒX, g (f' x) ∈ V ∧ x ∈ V := by
  rfl

end Definitions

section InfiniteHelpers

universe u

private lemma nonempty_diff_of_mk_lt {Z : Type u} {U s : Set Z}
    (hU : #U = #Z) (hs : #s < #Z) : (U \ s).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
  exact hs.not_ge (hU ▸ Cardinal.mk_le_mk_of_subset h)

private lemma mk_lt_subtype_lt {X : Type u} (α : (#X).ord.ToType) :
    #{β : (#X).ord.ToType // β < α} < #X := by
  have hIio : #(Set.Iio α) < #X := by
    simpa using Cardinal.mk_Iio_lt α (by simp)
  have heq : #{β : (#X).ord.ToType // β < α} = #(Set.Iio α) :=
    Cardinal.mk_congr
      { toFun := fun β ↦ ⟨β.1, β.2⟩
        invFun := fun β ↦ ⟨β.1, β.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  exact heq.trans_lt hIio

private lemma nonempty_stepY_diff {X Y : Type u} [Infinite X] {U : Set Y}
    (hU : #U = #Y) (hcardXY : #X = #Y) (eY : (#X).ord.ToType ≃ Y)
    (α : (#X).ord.ToType) (ih : {β : (#X).ord.ToType // β < α} → Y) :
    (U \ (eY '' Set.Iio α ∪ Set.range ih)).Nonempty := by
  refine nonempty_diff_of_mk_lt hU ?_
  have hIio : #(Set.Iio α) < #X := by
    simpa using Cardinal.mk_Iio_lt α (by simp)
  have h1 : #(eY '' Set.Iio α) < #X := Cardinal.mk_image_le.trans_lt hIio
  have h2 : #(Set.range ih) < #X := Cardinal.mk_range_le.trans_lt (mk_lt_subtype_lt α)
  have hsum := (Cardinal.mk_union_le (eY '' Set.Iio α) (Set.range ih)).trans_lt
    (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk X) h1 h2)
  rwa [← hcardXY]

private lemma nonempty_stepX_diff {X : Type u} [Infinite X] {V : Set X}
    (hV : #V = #X) (eX : (#X).ord.ToType ≃ X)
    (α : (#X).ord.ToType) (ih : {β : (#X).ord.ToType // β < α} → X) :
    (V \ (eX '' Set.Iic α ∪ Set.range ih)).Nonempty := by
  refine nonempty_diff_of_mk_lt hV ?_
  have hinf : ℵ₀ ≤ #((#X).ord.ToType) := by simp
  have hIic : #(Set.Iic α) < #X := by
    simpa using Cardinal.mk_Iic_lt α (by simp) hinf
  have h1 : #(eX '' Set.Iic α) < #X := Cardinal.mk_image_le.trans_lt hIic
  have h2 : #(Set.range ih) < #X := Cardinal.mk_range_le.trans_lt (mk_lt_subtype_lt α)
  exact (Cardinal.mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk X) h1 h2)

private noncomputable def stepY {X Y : Type u} [Infinite X]
    (ℒY : Set (Set Y)) (hcardU : ∀ U ∈ ℒY, #U = #Y) (hcardXY : #X = #Y)
    (coverY : Y → Set Y) (hcoverY_mem : ∀ y, coverY y ∈ ℒY)
    (f : X → Y) (eX : (#X).ord.ToType ≃ X) (eY : (#X).ord.ToType ≃ Y)
    (α : (#X).ord.ToType) (ih : ∀ β : (#X).ord.ToType, β < α → Y × X) : Y := by
  classical
  exact if h : ∃ β : {β : (#X).ord.ToType // β < α}, (ih β.1 β.2).2 = eX α then
    eY h.choose.1
  else
    (nonempty_stepY_diff (hcardU _ (hcoverY_mem (f (eX α)))) hcardXY eY α
      (fun β ↦ (ih β.1 β.2).1)).some

private noncomputable def stepX {X Y : Type u} [Infinite X]
    (ℒX : Set (Set X)) (hcardV : ∀ V ∈ ℒX, #V = #X)
    (coverX : X → Set X) (hcoverX_mem : ∀ x, coverX x ∈ ℒX)
    (g : Y → X) (eX : (#X).ord.ToType ≃ X) (eY : (#X).ord.ToType ≃ Y)
    (α : (#X).ord.ToType) (ih : ∀ β : (#X).ord.ToType, β < α → Y × X) (y : Y) : X := by
  classical
  exact if h : ∃ β : {β : (#X).ord.ToType // β < α}, (ih β.1 β.2).1 = eY α then
    eX h.choose.1
  else if y = eY α then
    eX α
  else
    (nonempty_stepX_diff (hcardV _ (hcoverX_mem (g (eY α)))) eX α
      (fun β ↦ (ih β.1 β.2).2)).some

private noncomputable def approxPair {X Y : Type u} [Infinite X]
    (ℒX : Set (Set X)) (ℒY : Set (Set Y))
    (hcardV : ∀ V ∈ ℒX, #V = #X) (hcardU : ∀ U ∈ ℒY, #U = #Y) (hcardXY : #X = #Y)
    (coverX : X → Set X) (hcoverX_mem : ∀ x, coverX x ∈ ℒX)
    (coverY : Y → Set Y) (hcoverY_mem : ∀ y, coverY y ∈ ℒY)
    (f : X → Y) (g : Y → X) (eX : (#X).ord.ToType ≃ X) (eY : (#X).ord.ToType ≃ Y) :
    (#X).ord.ToType → Y × X :=
  wellFounded_lt.fix fun α ih ↦
    (stepY ℒY hcardU hcardXY coverY hcoverY_mem f eX eY α ih,
      stepX ℒX hcardV coverX hcoverX_mem g eX eY α ih
        (stepY ℒY hcardU hcardXY coverY hcoverY_mem f eX eY α ih))

private lemma approxPair_fst_eq {X Y : Type u} [Infinite X]
    (ℒX : Set (Set X)) (ℒY : Set (Set Y))
    (hcardV : ∀ V ∈ ℒX, #V = #X) (hcardU : ∀ U ∈ ℒY, #U = #Y) (hcardXY : #X = #Y)
    (coverX : X → Set X) (hcoverX_mem : ∀ x, coverX x ∈ ℒX)
    (coverY : Y → Set Y) (hcoverY_mem : ∀ y, coverY y ∈ ℒY)
    (f : X → Y) (g : Y → X) (eX : (#X).ord.ToType ≃ X) (eY : (#X).ord.ToType ≃ Y)
    (α : (#X).ord.ToType) :
    (approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
      coverY hcoverY_mem f g eX eY α).1 =
      stepY ℒY hcardU hcardXY coverY hcoverY_mem f eX eY α
        (fun β _ ↦ approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
          coverY hcoverY_mem f g eX eY β) := by
  rw [approxPair, wellFounded_lt.fix_eq]

private lemma approxPair_snd_eq {X Y : Type u} [Infinite X]
    (ℒX : Set (Set X)) (ℒY : Set (Set Y))
    (hcardV : ∀ V ∈ ℒX, #V = #X) (hcardU : ∀ U ∈ ℒY, #U = #Y) (hcardXY : #X = #Y)
    (coverX : X → Set X) (hcoverX_mem : ∀ x, coverX x ∈ ℒX)
    (coverY : Y → Set Y) (hcoverY_mem : ∀ y, coverY y ∈ ℒY)
    (f : X → Y) (g : Y → X) (eX : (#X).ord.ToType ≃ X) (eY : (#X).ord.ToType ≃ Y)
    (α : (#X).ord.ToType) :
    (approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
      coverY hcoverY_mem f g eX eY α).2 =
      stepX ℒX hcardV coverX hcoverX_mem g eX eY α
        (fun β _ ↦ approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
          coverY hcoverY_mem f g eX eY β)
        (approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
          coverY hcoverY_mem f g eX eY α).1 := by
  rw [approxPair_fst_eq, approxPair, wellFounded_lt.fix_eq]

private lemma approxPair_fst_of_exists {X Y : Type u} [Infinite X]
    {ℒX : Set (Set X)} {ℒY : Set (Set Y)}
    {hcardV : ∀ V ∈ ℒX, #V = #X} {hcardU : ∀ U ∈ ℒY, #U = #Y} {hcardXY : #X = #Y}
    {coverX : X → Set X} {hcoverX_mem : ∀ x, coverX x ∈ ℒX}
    {coverY : Y → Set Y} {hcoverY_mem : ∀ y, coverY y ∈ ℒY}
    {f : X → Y} {g : Y → X} {eX : (#X).ord.ToType ≃ X} {eY : (#X).ord.ToType ≃ Y}
    {α : (#X).ord.ToType}
    (h : ∃ β < α, (approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
      coverY hcoverY_mem f g eX eY β).2 = eX α) :
    ∃ β < α, (approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
      coverY hcoverY_mem f g eX eY β).2 = eX α ∧
      (approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
        coverY hcoverY_mem f g eX eY α).1 = eY β := by
  rw [approxPair_fst_eq]
  unfold stepY
  split_ifs with hex
  · exact ⟨hex.choose.1, hex.choose.2, hex.choose_spec, rfl⟩
  · exfalso
    obtain ⟨β, hβα, hβ⟩ := h
    exact hex ⟨⟨β, hβα⟩, hβ⟩

private lemma approxPair_fst_of_not_exists {X Y : Type u} [Infinite X]
    {ℒX : Set (Set X)} {ℒY : Set (Set Y)}
    {hcardV : ∀ V ∈ ℒX, #V = #X} {hcardU : ∀ U ∈ ℒY, #U = #Y} {hcardXY : #X = #Y}
    {coverX : X → Set X} {hcoverX_mem : ∀ x, coverX x ∈ ℒX}
    {coverY : Y → Set Y} {hcoverY_mem : ∀ y, coverY y ∈ ℒY}
    {f : X → Y} {g : Y → X} {eX : (#X).ord.ToType ≃ X} {eY : (#X).ord.ToType ≃ Y}
    {α : (#X).ord.ToType}
    (h : ∀ β < α, (approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
      coverY hcoverY_mem f g eX eY β).2 ≠ eX α) :
    let F := approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
      coverY hcoverY_mem f g eX eY
    (F α).1 ∈ coverY (f (eX α)) ∧
      (∀ β < α, (F α).1 ≠ eY β) ∧ (∀ β < α, (F α).1 ≠ (F β).1) := by
  intro F
  dsimp only [F]
  rw [approxPair_fst_eq]
  unfold stepY
  split_ifs with hex
  · exfalso
    exact h hex.choose.1 hex.choose.2 hex.choose_spec
  · have hmem := (nonempty_stepY_diff (hcardU _ (hcoverY_mem (f (eX α)))) hcardXY eY α
      (fun β : {β // β < α} ↦ (F β.1).1)).some_mem
    exact ⟨hmem.1, fun β hβα heq ↦ hmem.2 (Or.inl ⟨β, hβα, heq.symm⟩),
      fun β hβα heq ↦ hmem.2 (Or.inr ⟨⟨β, hβα⟩, heq.symm⟩)⟩

private lemma approxPair_snd_of_exists {X Y : Type u} [Infinite X]
    {ℒX : Set (Set X)} {ℒY : Set (Set Y)}
    {hcardV : ∀ V ∈ ℒX, #V = #X} {hcardU : ∀ U ∈ ℒY, #U = #Y} {hcardXY : #X = #Y}
    {coverX : X → Set X} {hcoverX_mem : ∀ x, coverX x ∈ ℒX}
    {coverY : Y → Set Y} {hcoverY_mem : ∀ y, coverY y ∈ ℒY}
    {f : X → Y} {g : Y → X} {eX : (#X).ord.ToType ≃ X} {eY : (#X).ord.ToType ≃ Y}
    {α : (#X).ord.ToType}
    (h : ∃ β < α, (approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
      coverY hcoverY_mem f g eX eY β).1 = eY α) :
    ∃ β < α, (approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
      coverY hcoverY_mem f g eX eY β).1 = eY α ∧
      (approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
        coverY hcoverY_mem f g eX eY α).2 = eX β := by
  rw [approxPair_snd_eq]
  unfold stepX
  split_ifs with hex
  · exact ⟨hex.choose.1, hex.choose.2, hex.choose_spec, rfl⟩
  · exfalso
    obtain ⟨β, hβα, hβ⟩ := h
    exact hex ⟨⟨β, hβα⟩, hβ⟩
  · exfalso
    obtain ⟨β, hβα, hβ⟩ := h
    exact hex ⟨⟨β, hβα⟩, hβ⟩

private lemma approxPair_snd_of_self {X Y : Type u} [Infinite X]
    {ℒX : Set (Set X)} {ℒY : Set (Set Y)}
    {hcardV : ∀ V ∈ ℒX, #V = #X} {hcardU : ∀ U ∈ ℒY, #U = #Y} {hcardXY : #X = #Y}
    {coverX : X → Set X} {hcoverX_mem : ∀ x, coverX x ∈ ℒX}
    {coverY : Y → Set Y} {hcoverY_mem : ∀ y, coverY y ∈ ℒY}
    {f : X → Y} {g : Y → X} {eX : (#X).ord.ToType ≃ X} {eY : (#X).ord.ToType ≃ Y}
    {α : (#X).ord.ToType}
    (h1 : ∀ β < α, (approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
      coverY hcoverY_mem f g eX eY β).1 ≠ eY α)
    (h2 : (approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
      coverY hcoverY_mem f g eX eY α).1 = eY α) :
    (approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
      coverY hcoverY_mem f g eX eY α).2 = eX α := by
  rw [approxPair_snd_eq]
  unfold stepX
  split_ifs with hex
  · exfalso
    exact h1 hex.choose.1 hex.choose.2 hex.choose_spec
  · rfl

private lemma approxPair_snd_of_not_exists {X Y : Type u} [Infinite X]
    {ℒX : Set (Set X)} {ℒY : Set (Set Y)}
    {hcardV : ∀ V ∈ ℒX, #V = #X} {hcardU : ∀ U ∈ ℒY, #U = #Y} {hcardXY : #X = #Y}
    {coverX : X → Set X} {hcoverX_mem : ∀ x, coverX x ∈ ℒX}
    {coverY : Y → Set Y} {hcoverY_mem : ∀ y, coverY y ∈ ℒY}
    {f : X → Y} {g : Y → X} {eX : (#X).ord.ToType ≃ X} {eY : (#X).ord.ToType ≃ Y}
    {α : (#X).ord.ToType}
    (h1 : ∀ β < α, (approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
      coverY hcoverY_mem f g eX eY β).1 ≠ eY α)
    (h2 : (approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
      coverY hcoverY_mem f g eX eY α).1 ≠ eY α) :
    let F := approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
      coverY hcoverY_mem f g eX eY
    (F α).2 ∈ coverX (g (eY α)) ∧
      (∀ β ≤ α, (F α).2 ≠ eX β) ∧ (∀ β < α, (F α).2 ≠ (F β).2) := by
  intro F
  dsimp only [F]
  rw [approxPair_snd_eq]
  unfold stepX
  split_ifs with hex
  · exfalso
    exact h1 hex.choose.1 hex.choose.2 hex.choose_spec
  · have hmem := (nonempty_stepX_diff (hcardV _ (hcoverX_mem (g (eY α)))) eX α
      (fun β : {β // β < α} ↦ (F β.1).2)).some_mem
    exact ⟨hmem.1, fun β hβα heq ↦ hmem.2 (Or.inl ⟨β, hβα, heq.symm⟩),
      fun β hβα heq ↦ hmem.2 (Or.inr ⟨⟨β, hβα⟩, heq.symm⟩)⟩

private structure ApproxInv {X Y : Type u} (eX : (#X).ord.ToType ≃ X)
    (eY : (#X).ord.ToType ≃ Y) (F : (#X).ord.ToType → Y × X) (α : (#X).ord.ToType) : Prop where
  inj_fst : ∀ β < α, (F β).1 ≠ (F α).1
  inj_snd : ∀ β < α, (F β).2 ≠ (F α).2
  back_fst : ∀ β < α, (F α).1 = eY β → (F β).2 = eX α
  forth_fst : ∀ β < α, (F β).2 = eX α → (F α).1 = eY β
  back_snd : ∀ β ≤ α, (F α).2 = eX β → (F β).1 = eY α
  forth_snd : ∀ β ≤ α, (F β).1 = eY α → (F α).2 = eX β

private lemma approxPair_inv {X Y : Type u} [Infinite X]
    {ℒX : Set (Set X)} {ℒY : Set (Set Y)}
    {hcardV : ∀ V ∈ ℒX, #V = #X} {hcardU : ∀ U ∈ ℒY, #U = #Y} {hcardXY : #X = #Y}
    {coverX : X → Set X} {hcoverX_mem : ∀ x, coverX x ∈ ℒX}
    {coverY : Y → Set Y} {hcoverY_mem : ∀ y, coverY y ∈ ℒY}
    {f : X → Y} {g : Y → X} {eX : (#X).ord.ToType ≃ X} {eY : (#X).ord.ToType ≃ Y}
    (α : (#X).ord.ToType) :
    ApproxInv eX eY (approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
      coverY hcoverY_mem f g eX eY) α := by
  classical
  let F := approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
    coverY hcoverY_mem f g eX eY
  change ApproxInv eX eY F α
  induction α using WellFoundedLT.induction with | ind α ih =>
  have hFst_inj_lt : ∀ {γ₁ γ₂}, γ₁ < α → γ₂ < α → (F γ₁).1 = (F γ₂).1 → γ₁ = γ₂ := by
    intro γ₁ γ₂ hγ₁ hγ₂ heq
    rcases lt_trichotomy γ₁ γ₂ with hlt | rfl | hgt
    · exact False.elim ((ih γ₂ hγ₂).inj_fst γ₁ hlt heq)
    · rfl
    · exact False.elim ((ih γ₁ hγ₁).inj_fst γ₂ hgt heq.symm)
  have hSnd_inj_lt : ∀ {γ₁ γ₂}, γ₁ < α → γ₂ < α → (F γ₁).2 = (F γ₂).2 → γ₁ = γ₂ := by
    intro γ₁ γ₂ hγ₁ hγ₂ heq
    rcases lt_trichotomy γ₁ γ₂ with hlt | rfl | hgt
    · exact False.elim ((ih γ₂ hγ₂).inj_snd γ₁ hlt heq)
    · rfl
    · exact False.elim ((ih γ₁ hγ₁).inj_snd γ₂ hgt heq.symm)
  have hback_fst : ∀ β < α, (F α).1 = eY β → (F β).2 = eX α := by
    intro β hβα heq
    by_cases hex : ∃ γ < α, (F γ).2 = eX α
    · obtain ⟨γ, -, hγ_snd, hγ_fst⟩ := approxPair_fst_of_exists hex
      have hγβ : γ = β := eY.injective (hγ_fst.symm.trans heq)
      exact hγβ ▸ hγ_snd
    · push Not at hex
      exact False.elim ((approxPair_fst_of_not_exists hex).2.1 β hβα heq)
  have hforth_fst : ∀ β < α, (F β).2 = eX α → (F α).1 = eY β := by
    intro β hβα heq
    obtain ⟨γ, hγα, hγ_snd, hγ_fst⟩ := approxPair_fst_of_exists ⟨β, hβα, heq⟩
    have hγβ : γ = β := hSnd_inj_lt hγα hβα (hγ_snd.trans heq.symm)
    exact hγβ ▸ hγ_fst
  have hinj_fst : ∀ β < α, (F β).1 ≠ (F α).1 := by
    intro β hβα heq
    by_cases hex : ∃ γ < α, (F γ).2 = eX α
    · obtain ⟨γ, hγα, hγ_snd, hγ_fst⟩ := approxPair_fst_of_exists hex
      have hβγ_eq : (F β).1 = eY γ := heq.trans hγ_fst
      have h_snd_eq : (F γ).2 = eX β := by
        rcases lt_or_ge γ β with hlt | hle
        · exact (ih β hβα).back_fst γ hlt hβγ_eq
        · exact (ih γ hγα).forth_snd β hle hβγ_eq
      exact hβα.ne (eX.injective (h_snd_eq.symm.trans hγ_snd))
    · push Not at hex
      exact (approxPair_fst_of_not_exists hex).2.2 β hβα heq.symm
  have hback_snd : ∀ β ≤ α, (F α).2 = eX β → (F β).1 = eY α := by
    intro β hβα heq
    by_cases hex : ∃ γ < α, (F γ).1 = eY α
    · obtain ⟨γ, -, hγ_fst, hγ_snd⟩ := approxPair_snd_of_exists hex
      have hγβ : γ = β := eX.injective (hγ_snd.symm.trans heq)
      exact hγβ ▸ hγ_fst
    · push Not at hex
      by_cases hself : (F α).1 = eY α
      · have hα_snd := approxPair_snd_of_self hex hself
        have hαβ : α = β := eX.injective (hα_snd.symm.trans heq)
        exact hαβ ▸ hself
      · exact False.elim ((approxPair_snd_of_not_exists hex hself).2.1 β hβα heq)
  have hforth_snd : ∀ β ≤ α, (F β).1 = eY α → (F α).2 = eX β := by
    intro β hβα heq
    rcases lt_or_eq_of_le hβα with hlt | rfl
    · obtain ⟨γ, hγα, hγ_fst, hγ_snd⟩ := approxPair_snd_of_exists ⟨β, hlt, heq⟩
      have hγβ : γ = β := hFst_inj_lt hγα hlt (hγ_fst.trans heq.symm)
      exact hγβ ▸ hγ_snd
    · have hex : ∀ γ < β, (F γ).1 ≠ eY β := fun γ hγβ hγ_eq ↦
        hinj_fst γ hγβ (hγ_eq.trans heq.symm)
      exact approxPair_snd_of_self hex heq
  have hinj_snd : ∀ β < α, (F β).2 ≠ (F α).2 := by
    intro β hβα heq
    by_cases hex : ∃ γ < α, (F γ).1 = eY α
    · obtain ⟨γ, hγα, hγ_fst, hγ_snd⟩ := approxPair_snd_of_exists hex
      have hβγ_eq : (F β).2 = eX γ := heq.trans hγ_snd
      have h_fst_eq : (F γ).1 = eY β := by
        rcases le_or_gt γ β with hle | hlt
        · exact (ih β hβα).back_snd γ hle hβγ_eq
        · exact (ih γ hγα).forth_fst β hlt hβγ_eq
      exact hβα.ne (eY.injective (h_fst_eq.symm.trans hγ_fst))
    · push Not at hex
      by_cases hself : (F α).1 = eY α
      · have hα_snd := approxPair_snd_of_self hex hself
        have hβ_eq : (F α).1 = eY β := hforth_fst β hβα (heq.trans hα_snd)
        exact hβα.ne (eY.injective (hβ_eq.symm.trans hself))
      · exact (approxPair_snd_of_not_exists hex hself).2.2 β hβα heq.symm
  exact ⟨hinj_fst, hinj_snd, hback_fst, hforth_fst, hback_snd, hforth_snd⟩

end InfiniteHelpers

section MainTheorem

universe u v

/-- **Cover-preserving bijection approximation** (same-universe version): given sets $X$ and $Y$
of the same cardinality equipped with covers $\mathcal{L}_X$ of $X$ and $\mathcal{L}_Y$ of $Y$
whose members all satisfy $\#V = \#X$ ($V \in \mathcal{L}_X$) and $\#U = \#Y$
($U \in \mathcal{L}_Y$), for any maps $f : X \to Y$ and $g : Y \to X$ there exists a bijection
$f' : X \simeq Y$ such that every $x \in X$ lies in `approxBranchI ℒY f f'` or in
`approxBranchII ℒX g f'`. -/
theorem exists_bijection_mem_cover {X Y : Type u} (ℒX : Set (Set X)) (ℒY : Set (Set Y))
    (hcovX : ⋃₀ ℒX = Set.univ) (hcovY : ⋃₀ ℒY = Set.univ)
    (hcardV : ∀ V ∈ ℒX, #V = #X) (hcardU : ∀ U ∈ ℒY, #U = #Y)
    (hcardXY : #X = #Y) (f : X → Y) (g : Y → X) :
    ∃ f' : X ≃ Y, ∀ x : X, x ∈ approxBranchI ℒY f f' ∨ x ∈ approxBranchII ℒX g f' := by
  classical
  rcases finite_or_infinite X with hfinX | hinfX
  · obtain ⟨eXY⟩ := Cardinal.eq.mp hcardXY
    have hfinY : Finite Y := Finite.of_equiv X eXY
    refine ⟨eXY, fun x ↦ Or.inl ?_⟩
    have hfx : f x ∈ ⋃₀ ℒY := hcovY ▸ Set.mem_univ (f x)
    obtain ⟨U, hU, hfxU⟩ := Set.mem_sUnion.mp hfx
    have hUuniv : U = Set.univ := by
      by_contra hne
      have hlt : #U < #Y := by
        simpa using Cardinal.card_lt_card_of_left_finite (Set.toFinite U)
          (Set.ssubset_univ_iff.mpr hne)
      exact hlt.ne (hcardU U hU)
    exact mem_approxBranchI_iff.mpr ⟨U, hU, hUuniv ▸ Set.mem_univ _, hfxU⟩
  · have : Infinite X := hinfX
    obtain ⟨eX⟩ := Cardinal.eq.mp (Cardinal.mk_ord_toType #X)
    obtain ⟨eY⟩ := Cardinal.eq.mp ((Cardinal.mk_ord_toType #X).trans hcardXY)
    have hcoverX : ∀ x : X, ∃ V ∈ ℒX, x ∈ V := fun x ↦
      Set.mem_sUnion.mp (hcovX ▸ Set.mem_univ x)
    have hcoverY : ∀ y : Y, ∃ U ∈ ℒY, y ∈ U := fun y ↦
      Set.mem_sUnion.mp (hcovY ▸ Set.mem_univ y)
    choose coverX hcoverX_mem hcoverX_self using hcoverX
    choose coverY hcoverY_mem hcoverY_self using hcoverY
    let F := approxPair ℒX ℒY hcardV hcardU hcardXY coverX hcoverX_mem
      coverY hcoverY_mem f g eX eY
    have hinv : ∀ α, ApproxInv eX eY F α := fun α ↦ approxPair_inv α
    have hφ_inj : Injective (fun α ↦ (F α).1) := by
      intro α₁ α₂ heq
      rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
      · exact False.elim ((hinv α₂).inj_fst α₁ hlt heq)
      · rfl
      · exact False.elim ((hinv α₁).inj_fst α₂ hgt heq.symm)
    have hφ_surj : Surjective (fun α ↦ (F α).1) := by
      intro y
      let α := eY.symm y
      let β := eX.symm (F α).2
      have hβ_eq : (F α).2 = eX β := (eX.apply_symm_apply _).symm
      refine ⟨β, ?_⟩
      have hα_eq : eY α = y := eY.apply_symm_apply y
      rw [← hα_eq]
      rcases le_or_gt β α with hle | hlt
      · exact (hinv α).back_snd β hle hβ_eq
      · exact (hinv β).forth_fst α hlt hβ_eq
    let φEquiv : (#X).ord.ToType ≃ Y :=
      Equiv.ofBijective (fun α ↦ (F α).1) ⟨hφ_inj, hφ_surj⟩
    let f' : X ≃ Y := eX.symm.trans φEquiv
    refine ⟨f', fun x ↦ ?_⟩
    let α := eX.symm x
    have hαx : eX α = x := eX.apply_symm_apply x
    have hf'x : f' x = (F α).1 := rfl
    by_cases hex : ∃ β < α, (F β).2 = eX α
    · right
      obtain ⟨β, hβα, hβ_snd, hβ_fst⟩ := approxPair_fst_of_exists hex
      have h1 : ∀ δ < β, (F δ).1 ≠ eY β := by
        intro δ hδβ hδ_eq
        have heq_α : δ = α := hφ_inj (hδ_eq.trans hβ_fst.symm)
        exact (hδβ.trans hβα).ne heq_α
      have h2 : (F β).1 ≠ eY β := by
        intro hβ_eq
        have heq_α : β = α := hφ_inj (hβ_eq.trans hβ_fst.symm)
        exact hβα.ne heq_α
      have hmem := (approxPair_snd_of_not_exists h1 h2).1
      rw [hβ_snd, hαx, ← hβ_fst, ← hf'x] at hmem
      exact mem_approxBranchII_iff.mpr
        ⟨coverX (g (f' x)), hcoverX_mem _, hcoverX_self _, hmem⟩
    · left
      push Not at hex
      have hmem := (approxPair_fst_of_not_exists hex).1
      rw [hαx, ← hf'x] at hmem
      exact mem_approxBranchI_iff.mpr
        ⟨coverY (f x), hcoverY_mem _, hmem, hcoverY_self _⟩

/-- **Cover-preserving bijection approximation** (cross-universe version): given types
$X : \mathrm{Type}\ u$ and $Y : \mathrm{Type}\ v$ with
`Cardinal.lift.{v} #X = Cardinal.lift.{u} #Y`, covers $\mathcal{L}_X$ of $X$ and $\mathcal{L}_Y$
of $Y$ whose members satisfy $\#V = \#X$ ($V \in \mathcal{L}_X$) and $\#U = \#Y$
($U \in \mathcal{L}_Y$), and maps $f : X \to Y$ and $g : Y \to X$, there exists a bijection
$f' : X \simeq Y$ such that every $x \in X$ lies in `approxBranchI ℒY f f'` or in
`approxBranchII ℒX g f'`. -/
theorem exists_bijection_mem_cover_lift {X : Type u} {Y : Type v}
    (ℒX : Set (Set X)) (ℒY : Set (Set Y))
    (hcovX : ⋃₀ ℒX = Set.univ) (hcovY : ⋃₀ ℒY = Set.univ)
    (hcardV : ∀ V ∈ ℒX, #V = #X) (hcardU : ∀ U ∈ ℒY, #U = #Y)
    (hcardXY : Cardinal.lift.{v} #X = Cardinal.lift.{u} #Y) (f : X → Y) (g : Y → X) :
    ∃ f' : X ≃ Y, ∀ x : X, x ∈ approxBranchI ℒY f f' ∨ x ∈ approxBranchII ℒX g f' := by
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp hcardXY
  let ℒY' : Set (Set X) := (fun U ↦ e ⁻¹' U) '' ℒY
  have hcovY' : ⋃₀ ℒY' = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hex : e x ∈ ⋃₀ ℒY := hcovY ▸ Set.mem_univ (e x)
    obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp hex
    exact Set.mem_sUnion.mpr ⟨e ⁻¹' U, ⟨U, hU, rfl⟩, hxU⟩
  have hcardU' : ∀ U' ∈ ℒY', #U' = #X := by
    rintro U' ⟨U, hU, rfl⟩
    let eU : ↥(e ⁻¹' U) ≃ ↥U := Equiv.subtypeEquiv e fun _ ↦ Iff.rfl
    have h1 : Cardinal.lift.{v} #(↥(e ⁻¹' U)) = Cardinal.lift.{u} #(↥U) :=
      Cardinal.lift_mk_eq'.mpr ⟨eU⟩
    rw [hcardU U hU, ← hcardXY, Cardinal.lift_inj] at h1
    exact h1
  obtain ⟨f'', hf''⟩ := exists_bijection_mem_cover ℒX ℒY' hcovX hcovY'
    hcardV hcardU' rfl (e.symm ∘ f) (g ∘ e)
  refine ⟨f''.trans e, fun x ↦ ?_⟩
  rcases hf'' x with hxI | hxII
  · left
    obtain ⟨U', ⟨U, hU, rfl⟩, hf''x, hfx⟩ := mem_approxBranchI_iff.mp hxI
    refine mem_approxBranchI_iff.mpr ⟨U, hU, hf''x, ?_⟩
    simpa [Set.mem_preimage] using hfx
  · right
    obtain ⟨V, hV, hgV, hxV⟩ := mem_approxBranchII_iff.mp hxII
    exact mem_approxBranchII_iff.mpr ⟨V, hV, hgV, hxV⟩

/-- Non-vacuity witness on $\mathbb{R}$: covering $\mathbb{R}$ by open unit intervals
$\{(a, a + 1) : a \in \mathbb{R}\}$, any maps $f, g : \mathbb{R} \to \mathbb{R}$ admit a
bijection $f' : \mathbb{R} \simeq \mathbb{R}$ satisfying the cover-preserving branch
disjunction at every $x \in \mathbb{R}$. -/
theorem exists_bijection_mem_cover_real_witness (f g : ℝ → ℝ) :
    ∃ f' : ℝ ≃ ℝ, ∀ x : ℝ,
      x ∈ approxBranchI (Set.range fun a : ℝ ↦ Set.Ioo a (a + 1)) f f' ∨
      x ∈ approxBranchII (Set.range fun a : ℝ ↦ Set.Ioo a (a + 1)) g f' := by
  let ℒ : Set (Set ℝ) := Set.range fun a : ℝ ↦ Set.Ioo a (a + 1)
  have hcov : ⋃₀ ℒ = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_sUnion.mpr ?_
    refine ⟨Set.Ioo (x - 1 / 2) (x - 1 / 2 + 1), ⟨x - 1 / 2, rfl⟩, ?_⟩
    constructor <;> linarith
  have hcard : ∀ U ∈ ℒ, #U = #ℝ := by
    rintro U ⟨a, rfl⟩
    rw [Cardinal.mk_Ioo_real (by linarith), Cardinal.mk_real]
  exact exists_bijection_mem_cover ℒ ℒ hcov hcov hcard hcard rfl f g

end MainTheorem

end Papers.arxiv_2512_22776
