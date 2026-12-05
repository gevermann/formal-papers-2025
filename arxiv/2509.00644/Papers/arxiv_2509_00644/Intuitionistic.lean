module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Suzuki, Katsuhiko Sano, "Undecidability
   of Linear Logics without Weakening", arXiv:2509.00644, https://arxiv.org/abs/2509.00644.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00644.CLLRRSimulation

import Mathlib.Data.Multiset.AddSub

/-!
# Intuitionistic Linear Logics Without Weakening ($\mathbf{ILLR}$ and $\mathbf{ILLRR}$)

This module formalizes Section 5 of Suzuki and Sano, *Undecidability of Linear Logics without
Weakening* (`arXiv:2509.00644`, `main.tex:815-961`).

## Formalization note on the Section 5 Lemma (`main.tex:948-950`)

The source preprint states the Section 5 Lemma (`main.tex:948-950`) as:
"$t[\Gamma] \Rightarrow C$ is provable in $\mathbf{ILLR}$ iff $\Gamma \Rightarrow C$ is
provable in $\mathbf{ILL}$", without applying $t$ to the succedent $C$.
As formalized in `section5_lemma_literal_counterexample` and `not_section5_lemma_literal`,
the literal statement fails for $\Gamma = \emptyset$ and $C = \oc p \multimap \mathbf{1}$:
$\Rightarrow \oc p \multimap \mathbf{1}$ is provable in $\mathbf{ILL}$, whereas it is not
provable in $\mathbf{ILLR}$ (as witnessed by a two-element Boolean quantale model for
$\mathbf{ILLR}$). Applying $t$ to both sides yields the sharp equivalence
`lemma_illr_iff_ill`:
`ILLRProvable (Γ.map illTrans) (illTrans C) ↔ ILLProvable Γ C`,
from which the undecidability of $\mathbf{ILLR}$ (`theorem_undecidable_illr`,
`main.tex:953-955`) follows directly.

## Main definitions

* `illTrans`: the translation $t : \mathcal{L}_{\mathbf{I}} \to \mathcal{L}_{\mathbf{I}}$
  defined by $t(\oc A) = \oc(t(A) \with \mathbf{1})$ (`main.tex:941-946`).

## Main results

* `section5_lemma_literal_counterexample` and `not_section5_lemma_literal`: refutation of the
  untranslated-succedent formulation at `main.tex:948-950`.
* `lemma_illr_iff_ill`: sharp repair — $t[\Gamma] \Rightarrow t(C)$ is provable in
  $\mathbf{ILLR}$ iff $\Gamma \Rightarrow C$ is provable in $\mathbf{ILL}$.
* `primrec_illTrans` and `ill_manyOneReducible_illr`: primitive-recursive many-one reduction
  from $\mathbf{ILL}$ to $\mathbf{ILLR}$.
* `theorem_undecidable_illr`: Section 5 Theorem (`main.tex:953-955`) — the provability problem
  for $\mathbf{ILLR}$ is undecidable.
-/

public section

namespace Papers.arxiv_2509_00644

universe u

/-! ## The Intuitionistic Translation $t : \mathcal{L}_{\mathbf{I}} \to \mathcal{L}_{\mathbf{I}}$ -/

/-- Translation $t : \mathcal{L}_{\mathbf{I}} \to \mathcal{L}_{\mathbf{I}}$ from Section 5
(`main.tex:941-946` of `arXiv:2509.00644`), mapping $\oc A$ to $\oc(t(A) \with \mathbf{1})$
and commuting with all other connectives. -/
@[expose]
def illTrans {α : Type u} : IFormula α → IFormula α
  | .var p => .var p
  | .one => .one
  | .top => .top
  | .zero => .zero
  | .tensor A B => .tensor (illTrans A) (illTrans B)
  | .amp A B => .amp (illTrans A) (illTrans B)
  | .oplus A B => .oplus (illTrans A) (illTrans B)
  | .lolli A B => .lolli (illTrans A) (illTrans B)
  | .bang A => .bang (.amp (illTrans A) .one)

/-! ## Counterexample to the Literal Section 5 Lemma (`main.tex:948-950`) -/

section BoolQuantaleSoundness

private def setOr (X Y : Set Bool) : Set Bool :=
  {z | ∃ x ∈ X, ∃ y ∈ Y, z = (x || y)}

private theorem setOr_comm (X Y : Set Bool) : setOr X Y = setOr Y X := by
  ext z
  simp only [setOr, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨x, hx, y, hy, rfl⟩ <;> exact ⟨y, hy, x, hx, Bool.or_comm _ _⟩

private theorem setOr_assoc (X Y Z : Set Bool) :
    setOr (setOr X Y) Z = setOr X (setOr Y Z) := by
  ext w
  simp only [setOr, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
    exact ⟨x, hx, y || z, ⟨y, hy, z, hz, rfl⟩, Bool.or_assoc x y z⟩
  · rintro ⟨x, hx, u, ⟨y, hy, z, hz, rfl⟩, rfl⟩
    exact ⟨x || y, ⟨x, hx, y, hy, rfl⟩, z, hz, (Bool.or_assoc x y z).symm⟩

private theorem setOr_one_left (X : Set Bool) : setOr {false} X = X := by
  ext z
  cases z <;> simp [setOr]

private theorem setOr_mono {X X' Y Y' : Set Bool} (hX : X ⊆ X') (hY : Y ⊆ Y') :
    setOr X Y ⊆ setOr X' Y' := by
  rintro z ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, hX hx, y, hY hy, rfl⟩

private theorem subset_setOr_self (X : Set Bool) : X ⊆ setOr X X := by
  intro x hx
  exact ⟨x, hx, x, hx, (Bool.or_self x).symm⟩

private def evalBool {α : Type u} : IFormula α → Set Bool
  | .var _ => {true}
  | .one => {false}
  | .top => Set.univ
  | .zero => ∅
  | .tensor A B => setOr (evalBool A) (evalBool B)
  | .amp A B => evalBool A ∩ evalBool B
  | .oplus A B => evalBool A ∪ evalBool B
  | .lolli A B => {z | ∀ x ∈ evalBool A, (x || z) ∈ evalBool B}
  | .bang A => evalBool A

private theorem setOr_comm_op : Std.Commutative setOr := ⟨setOr_comm⟩

private theorem setOr_assoc_op : Std.Associative setOr := ⟨setOr_assoc⟩

private def evalBoolAnt {α : Type u} (Γ : Multiset (IFormula α)) : Set Bool :=
  let _ := setOr_comm_op
  let _ := setOr_assoc_op
  Multiset.fold setOr {false} (Γ.map evalBool)

private theorem evalBoolAnt_zero {α : Type u} :
    evalBoolAnt (0 : Multiset (IFormula α)) = {false} := by
  let _ := setOr_comm_op
  let _ := setOr_assoc_op
  simp [evalBoolAnt]

private theorem evalBoolAnt_cons {α : Type u} (A : IFormula α) (Γ : Multiset (IFormula α)) :
    evalBoolAnt (A ::ₘ Γ) = setOr (evalBool A) (evalBoolAnt Γ) := by
  let _ := setOr_comm_op
  let _ := setOr_assoc_op
  simp [evalBoolAnt]

private theorem evalBoolAnt_singleton {α : Type u} (A : IFormula α) :
    evalBoolAnt ({A} : Multiset (IFormula α)) = evalBool A := by
  rw [← Multiset.cons_zero, evalBoolAnt_cons, evalBoolAnt_zero, setOr_comm, setOr_one_left]

private theorem evalBoolAnt_add {α : Type u} (Γ Δ : Multiset (IFormula α)) :
    evalBoolAnt (Γ + Δ) = setOr (evalBoolAnt Γ) (evalBoolAnt Δ) := by
  induction Γ using Multiset.induction_on with
  | empty =>
      rw [zero_add, evalBoolAnt_zero, setOr_one_left]
  | cons A Γ ih =>
      rw [Multiset.cons_add, evalBoolAnt_cons, evalBoolAnt_cons, ih, setOr_assoc]

private theorem evalBoolAnt_map_bang {α : Type u} (Γ : Multiset (IFormula α)) :
    evalBoolAnt (Γ.map IFormula.bang) = evalBoolAnt Γ := by
  let _ := setOr_comm_op
  let _ := setOr_assoc_op
  simp only [evalBoolAnt, Multiset.map_map]
  congr 1

private theorem illr_boolQuantale_sound {α : Type u} {Γ : Multiset (IFormula α)}
    {C : IFormula α} (h : ILLRProvable Γ C) :
    evalBoolAnt Γ ⊆ evalBool C := by
  induction h with
  | id A =>
      rw [evalBoolAnt_singleton]
  | cut A _ _ ih₁ ih₂ =>
      rw [evalBoolAnt_cons] at ih₂
      rw [evalBoolAnt_add]
      exact (setOr_mono ih₁ subset_rfl).trans ih₂
  | oneR =>
      rw [evalBoolAnt_zero]
      exact subset_rfl
  | oneL _ ih =>
      rw [evalBoolAnt_cons, evalBool, setOr_one_left]
      exact ih
  | topR _ =>
      exact Set.subset_univ _
  | zeroL Γ C =>
      rw [evalBoolAnt_cons, evalBool]
      rintro z ⟨x, hx, _⟩
      exact False.elim hx
  | tensorR _ _ ih₁ ih₂ =>
      rw [evalBoolAnt_add, evalBool]
      exact setOr_mono ih₁ ih₂
  | tensorL _ ih =>
      rw [evalBoolAnt_cons, evalBoolAnt_cons] at ih
      rw [evalBoolAnt_cons, evalBool, setOr_assoc]
      exact ih
  | withR _ _ ih₁ ih₂ =>
      exact Set.subset_inter ih₁ ih₂
  | withL0 B _ ih =>
      rw [evalBoolAnt_cons] at ih
      rw [evalBoolAnt_cons, evalBool]
      exact (setOr_mono Set.inter_subset_left subset_rfl).trans ih
  | withL1 A _ ih =>
      rw [evalBoolAnt_cons] at ih
      rw [evalBoolAnt_cons, evalBool]
      exact (setOr_mono Set.inter_subset_right subset_rfl).trans ih
  | oplusR0 B _ ih =>
      exact ih.trans Set.subset_union_left
  | oplusR1 A _ ih =>
      exact ih.trans Set.subset_union_right
  | oplusL _ _ ih₁ ih₂ =>
      rw [evalBoolAnt_cons] at ih₁ ih₂
      rw [evalBoolAnt_cons, evalBool]
      rintro z ⟨x, hx | hx, y, hy, rfl⟩
      · exact ih₁ ⟨x, hx, y, hy, rfl⟩
      · exact ih₂ ⟨x, hx, y, hy, rfl⟩
  | lolliR _ ih =>
      rw [evalBoolAnt_cons] at ih
      intro z hz x hx
      exact ih ⟨x, hx, z, hz, rfl⟩
  | lolliL _ _ ih₁ ih₂ =>
      rw [evalBoolAnt_cons] at ih₂
      rw [evalBoolAnt_cons, evalBoolAnt_add]
      rintro w ⟨f, hf, u, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      have hfx : (x || f) ∈ evalBool _ := hf x (ih₁ hx)
      have hmem : ((x || f) || y) ∈ evalBool _ := ih₂ ⟨x || f, hfx, y, hy, rfl⟩
      have heq : (f || (x || y)) = ((x || f) || y) := by
        cases f <;> cases x <;> cases y <;> rfl
      rwa [heq]
  | @bangC A _ Γ' _ ih =>
      rw [evalBoolAnt_cons, evalBoolAnt_cons] at ih
      rw [evalBoolAnt_cons]
      have hdup : setOr (evalBool A.bang) (evalBoolAnt Γ') ⊆
          setOr (evalBool A.bang) (setOr (evalBool A.bang) (evalBoolAnt Γ')) := by
        rw [← setOr_assoc]
        exact setOr_mono (subset_setOr_self (evalBool A.bang)) subset_rfl
      exact hdup.trans ih
  | bangR _ ih =>
      simpa only [evalBool] using ih
  | bangL _ ih =>
      simpa only [evalBoolAnt_cons, evalBool] using ih

end BoolQuantaleSoundness

/-- Concrete counterexample to the literal wording of the Section 5 Lemma (`main.tex:948-950` of
`arXiv:2509.00644`): for $\Gamma = \emptyset$ and $C = \oc p \multimap \mathbf{1}$, the sequent
$\Rightarrow \oc p \multimap \mathbf{1}$ is provable in $\mathbf{ILL}$, whereas
$t[\emptyset] \Rightarrow \oc p \multimap \mathbf{1}$ is not provable in $\mathbf{ILLR}$. -/
theorem section5_lemma_literal_counterexample {α : Type u} (p : α) :
    ILLProvable 0 ((IFormula.var p).bang.lolli .one) ∧
      ¬ ILLRProvable ((0 : Multiset (IFormula α)).map illTrans)
          ((IFormula.var p).bang.lolli .one) := by
  constructor
  · exact ILLProvable.lolliR (ILLProvable.bangW (.var p) ILLProvable.oneR)
  · intro h
    simp only [Multiset.map_zero] at h
    have hsound := illr_boolQuantale_sound h
    rw [evalBoolAnt_zero] at hsound
    have hfalse : false ∈ evalBool ((IFormula.var p).bang.lolli .one) :=
      hsound (Set.mem_singleton false)
    have htrue : (true || false) ∈ ({false} : Set Bool) :=
      hfalse true (Set.mem_singleton true)
    simp at htrue

/-- Refutation of the universal literal statement of the Section 5 Lemma (`main.tex:948-950` of
`arXiv:2509.00644`) without translating the succedent $C$. -/
theorem not_section5_lemma_literal {α : Type u} [Nonempty α] :
    ¬ ∀ (Γ : Multiset (IFormula α)) (C : IFormula α),
      (ILLRProvable (Γ.map illTrans) C ↔ ILLProvable Γ C) := by
  intro hall
  obtain ⟨p⟩ := ‹Nonempty α›
  have hce := section5_lemma_literal_counterexample p
  exact hce.2 ((hall 0 ((IFormula.var p).bang.lolli .one)).mpr hce.1)

/-! ## Sharp Repair of the Section 5 Lemma (`main.tex:948-950`) -/

private theorem illr_bang_trans_one {α : Type u} (Γ : Multiset (IFormula α)) :
    ILLRProvable ((Γ.map fun A => IFormula.amp (illTrans A) .one).map IFormula.bang) .one := by
  induction Γ using Multiset.induction_on with
  | empty =>
      simp only [Multiset.map_zero]
      exact ILLRProvable.oneR
  | cons A Γ ih =>
      simp only [Multiset.map_cons]
      exact ILLRProvable.bangL (ILLRProvable.withL1 (illTrans A) (ILLRProvable.oneL ih))

/-- Forward direction of the repaired Section 5 Lemma (`main.tex:948-950`): every sequent
$\Gamma \Rightarrow C$ provable in $\mathbf{ILL}$ translates to a sequent
$t[\Gamma] \Rightarrow t(C)$ provable in $\mathbf{ILLR}$. -/
theorem ill_to_illr_illTrans {α : Type u} {Γ : Multiset (IFormula α)} {C : IFormula α}
    (h : ILLProvable Γ C) :
    ILLRProvable (Γ.map illTrans) (illTrans C) := by
  induction h with
  | id A =>
      simpa only [Multiset.map_singleton] using ILLRProvable.id (illTrans A)
  | cut A _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, Multiset.map_add] at ih₁ ih₂ ⊢
      exact ILLRProvable.cut (illTrans A) ih₁ ih₂
  | oneR =>
      simpa only [Multiset.map_zero, illTrans] using ILLRProvable.oneR
  | oneL _ ih =>
      simp only [Multiset.map_cons, illTrans]
      exact ILLRProvable.oneL ih
  | topR Γ =>
      exact ILLRProvable.topR (Γ.map illTrans)
  | zeroL Γ C =>
      simp only [Multiset.map_cons, illTrans]
      exact ILLRProvable.zeroL (Γ.map illTrans) (illTrans C)
  | tensorR _ _ ih₁ ih₂ =>
      simp only [Multiset.map_add, illTrans]
      exact ILLRProvable.tensorR ih₁ ih₂
  | tensorL _ ih =>
      simp only [Multiset.map_cons, illTrans] at ih ⊢
      exact ILLRProvable.tensorL ih
  | withR _ _ ih₁ ih₂ =>
      exact ILLRProvable.withR ih₁ ih₂
  | withL0 B _ ih =>
      simp only [Multiset.map_cons, illTrans] at ih ⊢
      exact ILLRProvable.withL0 (illTrans B) ih
  | withL1 A _ ih =>
      simp only [Multiset.map_cons, illTrans] at ih ⊢
      exact ILLRProvable.withL1 (illTrans A) ih
  | oplusR0 B _ ih =>
      exact ILLRProvable.oplusR0 (illTrans B) ih
  | oplusR1 A _ ih =>
      exact ILLRProvable.oplusR1 (illTrans A) ih
  | oplusL _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, illTrans] at ih₁ ih₂ ⊢
      exact ILLRProvable.oplusL ih₁ ih₂
  | lolliR _ ih =>
      simp only [Multiset.map_cons, illTrans] at ih ⊢
      exact ILLRProvable.lolliR ih
  | lolliL _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, Multiset.map_add, illTrans] at ih₁ ih₂ ⊢
      exact ILLRProvable.lolliL ih₁ ih₂
  | bangW A _ ih =>
      simp only [Multiset.map_cons, illTrans]
      exact ILLRProvable.bangL (ILLRProvable.withL1 (illTrans A) (ILLRProvable.oneL ih))
  | bangC _ ih =>
      simp only [Multiset.map_cons, illTrans] at ih ⊢
      exact ILLRProvable.bangC ih
  | @bangR A Γ _ ih =>
      have hmap : (Γ.map IFormula.bang).map illTrans =
          (Γ.map fun X => IFormula.amp (illTrans X) .one).map IFormula.bang := by
        simp [Multiset.map_map, Function.comp_def, illTrans]
      rw [hmap] at ih ⊢
      exact ILLRProvable.bangR (ILLRProvable.withR ih (illr_bang_trans_one Γ))
  | bangL _ ih =>
      simp only [Multiset.map_cons, illTrans] at ih ⊢
      exact ILLRProvable.bangL (ILLRProvable.withL0 .one ih)

/-- In $\mathbf{ILL}$, every formula $A$ is interderivable with its translation $t(A)$. -/
theorem ill_equiv_illTrans {α : Type u} (A : IFormula α) :
    ILLProvable {A} (illTrans A) ∧ ILLProvable {illTrans A} A := by
  induction A with
  | var p => exact ⟨.id (.var p), .id (.var p)⟩
  | one => exact ⟨.id .one, .id .one⟩
  | top => exact ⟨.id .top, .id .top⟩
  | zero => exact ⟨.id .zero, .id .zero⟩
  | tensor A B ihA ihB =>
      constructor
      · refine ILLProvable.tensorL ?_
        have h := ILLProvable.tensorR ihA.1 ihB.1
        simpa [Multiset.singleton_add, illTrans] using h
      · refine ILLProvable.tensorL ?_
        have h := ILLProvable.tensorR ihA.2 ihB.2
        simpa [Multiset.singleton_add, illTrans] using h
  | amp A B ihA ihB =>
      constructor
      · exact ILLProvable.withR (ILLProvable.withL0 B ihA.1) (ILLProvable.withL1 A ihB.1)
      · exact ILLProvable.withR (ILLProvable.withL0 (illTrans B) ihA.2)
          (ILLProvable.withL1 (illTrans A) ihB.2)
  | oplus A B ihA ihB =>
      constructor
      · exact ILLProvable.oplusL (ILLProvable.oplusR0 (illTrans B) ihA.1)
          (ILLProvable.oplusR1 (illTrans A) ihB.1)
      · exact ILLProvable.oplusL (ILLProvable.oplusR0 B ihA.2) (ILLProvable.oplusR1 A ihB.2)
  | lolli A B ihA ihB =>
      have hswap : ∀ X Y : IFormula α, X ::ₘ ({Y} : Multiset (IFormula α)) = Y ::ₘ {X} := by
        intro X Y
        rw [← Multiset.cons_zero, ← Multiset.cons_zero, Multiset.cons_swap]
      constructor
      · refine ILLProvable.lolliR ?_
        have h := ILLProvable.lolliL ihA.2 ihB.1
        rw [Multiset.singleton_add, Multiset.cons_zero] at h
        rwa [hswap] at h
      · refine ILLProvable.lolliR ?_
        have h := ILLProvable.lolliL ihA.1 ihB.2
        rw [Multiset.singleton_add, Multiset.cons_zero] at h
        simpa only [illTrans, hswap] using h
  | bang A ihA =>
      constructor
      · have h1 : ILLProvable (({A} : Multiset (IFormula α)).map IFormula.bang) (illTrans A) := by
          simpa using ILLProvable.bangL ihA.1
        have h2 : ILLProvable (({A} : Multiset (IFormula α)).map IFormula.bang) .one := by
          simpa using ILLProvable.bangW A ILLProvable.oneR
        simpa [illTrans] using ILLProvable.bangR (ILLProvable.withR h1 h2)
      · have h1 : ILLProvable
            (({IFormula.amp (illTrans A) .one} : Multiset (IFormula α)).map IFormula.bang) A := by
          simpa using ILLProvable.bangL (ILLProvable.withL0 .one ihA.2)
        simpa [illTrans] using ILLProvable.bangR h1

/-- **Repaired Section 5 Lemma** (`main.tex:948-950` of `arXiv:2509.00644`):
for every $\mathcal{L}_{\mathbf{I}}$-sequent $\Gamma \Rightarrow C$, the translated sequent
$t[\Gamma] \Rightarrow t(C)$ is provable in $\mathbf{ILLR}$ if and only if
$\Gamma \Rightarrow C$ is provable in $\mathbf{ILL}$. -/
theorem lemma_illr_iff_ill {α : Type u} (Γ : Multiset (IFormula α)) (C : IFormula α) :
    ILLRProvable (Γ.map illTrans) (illTrans C) ↔ ILLProvable Γ C := by
  constructor
  · intro h
    have h1 : ILLProvable (Γ.map illTrans) C := by
      have hcut := ILLProvable.cut (illTrans C) h.toILL (ill_equiv_illTrans C).2
      simpa using hcut
    have h2 := ILLProvable.cut_map_left illTrans id
      (fun A => (ill_equiv_illTrans A).1) (Γ₀ := 0) (by simpa using h1)
    simpa [Multiset.map_id] using h2
  · exact ill_to_illr_illTrans

/-! ## Computability of `illTrans` and Undecidability of $\mathbf{ILLR}$ -/

private def illTransFormula {α : Type u} : Formula α → Formula α
  | .var p => .var p
  | .one => .one
  | .bot => .bot
  | .top => .top
  | .zero => .zero
  | .neg A => .neg (illTransFormula A)
  | .tensor A B => .tensor (illTransFormula A) (illTransFormula B)
  | .parr A B => .parr (illTransFormula A) (illTransFormula B)
  | .amp A B => .amp (illTransFormula A) (illTransFormula B)
  | .oplus A B => .oplus (illTransFormula A) (illTransFormula B)
  | .lolli A B => .lolli (illTransFormula A) (illTransFormula B)
  | .bang A => .bang (.amp (illTransFormula A) .one)
  | .quest A => .quest (illTransFormula A)

private theorem illTrans_toFormula {α : Type u} (A : IFormula α) :
    (illTrans A).toFormula = illTransFormula A.toFormula := by
  induction A with
  | var _ | one | top | zero => rfl
  | bang _ ih => simp [illTrans, illTransFormula, ih]
  | tensor _ _ ih₁ ih₂ | amp _ _ ih₁ ih₂ | oplus _ _ ih₁ ih₂ | lolli _ _ ih₁ ih₂ =>
      simp [illTrans, illTransFormula, ih₁, ih₂]

/-- The intuitionistic translation `illTrans` is primitive recursive. -/
theorem primrec_illTrans {α : Type*} [Primcodable α] :
    Primrec (illTrans : IFormula α → IFormula α) := by
  have hg : Primrec (illTransFormula : Formula α → Formula α) :=
    primrec_formula_rec illTransFormula
      Formula.var .one .bot .top .zero
      Formula.neg (fun x => .bang (.amp x .one)) Formula.quest
      Formula.tensor Formula.parr Formula.amp Formula.oplus Formula.lolli
      primrec_formula_var primrec_formula_neg
      (primrec_formula_bang.comp
        (primrec_formula_amp.comp Primrec.id (Primrec.const (Formula.one : Formula α))))
      primrec_formula_quest
      primrec_formula_tensor primrec_formula_parr primrec_formula_amp
      primrec_formula_oplus primrec_formula_lolli
      (fun _ => rfl) rfl rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
  exact primrec_iFormula_of_toFormula hg illTrans_toFormula

/-- Many-one reduction from $\mathbf{ILL}$ provability to $\mathbf{ILLR}$ provability via
$(\Gamma \Rightarrow C) \mapsto (t[\Gamma] \Rightarrow t(C))$. -/
theorem ill_manyOneReducible_illr {α : Type*} [Primcodable α] :
    (fun s : ISequent α => ILLProvable s.ant s.suc) ≤₀
      (fun s : ISequent α => ILLRProvable s.ant s.suc) := by
  refine ⟨fun s => ⟨s.ant.map illTrans, illTrans s.suc⟩,
    (primrec_isequent_map primrec_illTrans).to_comp, fun s => ?_⟩
  exact (lemma_illr_iff_ill s.ant s.suc).symm

/-- **Section 5 Theorem** (`main.tex:953-955` of `arXiv:2509.00644`):
the provability problem for $\mathbf{ILLR}$ is undecidable. -/
theorem theorem_undecidable_illr :
    ¬ ComputablePred (fun s : ISequent ℕ => ILLRProvable s.ant s.suc) :=
  fun hcomp =>
    theorem_undecidable_ill
      (ComputablePred.computable_of_manyOneReducible (ill_manyOneReducible_illr (α := ℕ)) hcomp)

/-! ## Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- A concrete two-state two-counter machine over `Fin 2` that decrements counter `A` down to `0`
and transitions to terminal state `1`. It accepts `(0, p, q)` if and only if `q = 0`. -/
def sampleDecrementMachine : TwoCounterMachine (Fin 2) where
  terminal := 1
  tau _ := .dec .A 0 1

/-- Non-vacuity witness: `sampleDecrementMachine` accepts `(0, 2, 0)` in three steps, and its
encoded $\mathbf{CLLRR}$ and $\mathbf{ILLRR}$ sequents are provable. -/
theorem sampleDecrementMachine_accepts_witness :
    sampleDecrementMachine.Accepts (0, 2, 0) ∧
      CLLRRProvable
        (encodeSequentMinus sampleDecrementMachine (natCounterVar 2) (0, 2, 0)).ant
        (encodeSequentMinus sampleDecrementMachine (natCounterVar 2) (0, 2, 0)).suc ∧
      ILLRRProvable
        (encodeISequentMinus sampleDecrementMachine (natCounterVar 2) (0, 2, 0)).ant
        (encodeISequentMinus sampleDecrementMachine (natCounterVar 2) (0, 2, 0)).suc := by
  have h1 : sampleDecrementMachine.Step (0, 2, 0) (0, 1, 0) := by
    rw [TwoCounterMachine.step_iff]; decide
  have h2 : sampleDecrementMachine.Step (0, 1, 0) (0, 0, 0) := by
    rw [TwoCounterMachine.step_iff]; decide
  have h3 : sampleDecrementMachine.Step (0, 0, 0) (1, 0, 0) := by
    rw [TwoCounterMachine.step_iff]; decide
  have hacc : sampleDecrementMachine.Accepts (0, 2, 0) :=
    sampleDecrementMachine.accepts_of_step h1
      (sampleDecrementMachine.accepts_of_step h2
        (sampleDecrementMachine.accepts_of_step h3 sampleDecrementMachine.accepts_terminal_zero))
  exact ⟨hacc,
    lemma_main_theorem_2 sampleDecrementMachine (natCounterVar 2) (0, 2, 0) hacc,
    lemma_main_theorem_2_illrr sampleDecrementMachine (natCounterVar 2) (0, 2, 0) hacc⟩

/-- Negative witness: `sampleDecrementMachine` rejects `(0, 1, 1)` (since counter `B` remains `1`),
and its encoded $\mathbf{CLLRR}$ sequent is unprovable. -/
theorem sampleDecrementMachine_rejects_witness :
    ¬ sampleDecrementMachine.Accepts (0, 1, 1) ∧
      ¬ CLLRRProvable
          (encodeSequentMinus sampleDecrementMachine (natCounterVar 2) (0, 1, 1)).ant
          (encodeSequentMinus sampleDecrementMachine (natCounterVar 2) (0, 1, 1)).suc := by
  have hnot : ¬ sampleDecrementMachine.Accepts (0, 1, 1) := by
    intro hacc
    have h1 : sampleDecrementMachine.Step (0, 1, 1) (0, 0, 1) := by
      rw [TwoCounterMachine.step_iff]; decide
    have h2 : sampleDecrementMachine.Step (0, 0, 1) (1, 0, 1) := by
      rw [TwoCounterMachine.step_iff]; decide
    rcases (sampleDecrementMachine.accepts_iff_exists_acceptsIn _).mp hacc with ⟨n, hn⟩
    cases hn with
    | succ hs₁ hn₁ =>
        have heq₁ := sampleDecrementMachine.step_deterministic hs₁ h1
        rw [heq₁] at hn₁
        cases hn₁ with
        | succ hs₂ hn₂ =>
            have heq₂ := sampleDecrementMachine.step_deterministic hs₂ h2
            rw [heq₂] at hn₂
            have hterm : sampleDecrementMachine.Accepts (1, 0, 1) :=
              (sampleDecrementMachine.accepts_iff_exists_acceptsIn _).mpr ⟨_, hn₂⟩
            have h01 := (sampleDecrementMachine.accepts_terminal_iff 0 1).mp hterm
            omega
  exact ⟨hnot, fun hprov => hnot (lemma_main_lemma_2 sampleDecrementMachine (natCounterVar 2)
    (0, 1, 1) hprov)⟩

end Papers.arxiv_2509_00644
