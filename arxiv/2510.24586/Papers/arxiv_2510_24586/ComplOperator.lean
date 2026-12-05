module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Botur, Ivan Chajda, Helmut Länger,
   "Operators on complemented posets", arXiv:2510.24586, https://arxiv.org/abs/2510.24586.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24586.Basic
public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Order.Lattice.Pentagon
public import Mathlib.Order.Closure

/-!
# The Operator $^+$ and Complete Ortholattice $\mathbf{Cl}(\mathbf{P})$

Section 3 (Part 1) of Michal Botur, Ivan Chajda, and Helmut Länger, *Operators on complemented
posets* (`arXiv:2510.24586`): the operator $A^+$ (`complSet`), elementwise complements $x^+$
(`complElem`), Galois laws, the complete ortholattice $\mathbf{Cl}(\mathbf{P})$ (`ComplClosed`),
`PentagonN5` and $\mathbf{Cl}(\mathbf{N}_5) \simeq_o \mathcal{M}_4$, the antichain criterion via
bounded $\mathbf{N}_5$ sublattices, convexity of $a^+$, the 10- and 12-element examples, and
fixed points under injectivity of $x \mapsto (x^+)^+$.

## Main declarations

- `complSet`, `complElem`, `complElem_bot`, `complElem_top`, `subset_complSet_iff`,
  `subset_complSet_complSet`, `complSet_anti`, `complSet_complSet_complSet`: $^+$ and Galois laws.
- `complClosure`, `ComplClosed`, `ComplClosed.instCompleteLattice`,
  `ComplClosed.instOrtholattice`, `complSet_eq_biInter`,
  `complClosed_range_eq_of_isUniqueComplemented`: $\mathbf{Cl}(\mathbf{P})$.
- `pentagonN5_isComplemented`, `pentagonN5_complElem_c`, `pentagonN5_complClosed_orderIso`:
  `PentagonN5` and $\mathbf{Cl}(\mathbf{N}_5) \simeq_o \mathcal{M}_4$.
- `ContainsBoundedSublatticeN5`, `forall_isAntichain_complElem_iff`, `ordConnected_complElem`,
  `not_forall_complSet_complElem_eq_singleton_of_not_injective`: Proposition 3.2.
- `Fig4Poset`, `Fig6Poset`, `fig4Poset_complClosed_orderIso`,
  `fig6Poset_containsBoundedSublatticeN5`,
  `exists_mem_complSet_complElem_eq_singleton_of_injective`: Examples 3.3–3.4 and Prop. 3.5.

## Source correspondence

`Bot_Cha_Lae_Operators_on_complemented_posets.tex`
(`arXiv:2510.24586`, Section 3, lines 237–531):
- Lines 239–265: Lemma 3.1 (`complSet`, `complElem`, `subset_complSet_iff`) and
  $\mathbf{Cl}(\mathbf{P})$ (`ComplClosed`, `ComplClosed.instOrtholattice`).
- Lines 266–327 (Figs. 2–3): `pentagonN5_isComplemented`, `pentagonN5_complElem_c`,
  `pentagonN5_complClosed_orderIso`.
- Lines 331–349 (`\label{prop1}`, Prop. 3.2): `ContainsBoundedSublatticeN5`,
  `forall_isAntichain_complElem_iff`, `ordConnected_complElem`,
  `not_forall_complSet_complElem_eq_singleton_of_not_injective`.
- Lines 353–530 (Ex. 3.3–3.4 & Prop. 3.5): `Fig4Poset`, `Fig6Poset`, and
  `exists_mem_complSet_complElem_eq_singleton_of_injective`.
-/

@[expose] public section

namespace Papers.arxiv_2510_24586

/-! ### Operator $^+$ and Lemma 3.1 -/

section ComplOperator

variable {P : Type*} [PartialOrder P] [BoundedOrder P]

/-- The set $A^+ = \{x \in P \mid x \perp y \text{ for all } y \in A\}$ of common complements. -/
def complSet (A : Set P) : Set P := {x : P | ∀ y ∈ A, IsCompl x y}
theorem complSet_def (A : Set P) : complSet A = {x : P | ∀ y ∈ A, IsCompl x y} := rfl
@[simp, grind =] lemma mem_complSet_iff {A : Set P} {x : P} :
    x ∈ complSet A ↔ ∀ y ∈ A, IsCompl x y := Iff.rfl

/-- The set $x^+ = \{x\}^+$ of all complements of `x : P`. -/
def complElem (x : P) : Set P := complSet {x}
theorem complElem_def (x : P) : complElem x = complSet {x} := rfl
@[simp, grind =] lemma mem_complElem_iff {x y : P} : y ∈ complElem x ↔ IsCompl x y :=
  ⟨fun h ↦ (h x (Set.mem_singleton x)).symm, fun h _ hz ↦ hz ▸ h.symm⟩

private lemma isCompl_bot_iff {x : P} : IsCompl (⊥ : P) x ↔ x = ⊤ :=
  ⟨fun h ↦ bot_codisjoint.mp h.codisjoint, fun h ↦ h ▸ ⟨disjoint_bot_left, codisjoint_top_right⟩⟩

private lemma isCompl_top_iff {x : P} : IsCompl (⊤ : P) x ↔ x = ⊥ :=
  ⟨fun h ↦ top_disjoint.mp h.disjoint, fun h ↦ h ▸ ⟨top_disjoint.mpr rfl, codisjoint_bot.mpr rfl⟩⟩

@[simp, grind =] theorem complElem_bot : complElem (⊥ : P) = {⊤} := by ext x; simp [isCompl_bot_iff]
@[simp, grind =] theorem complElem_top : complElem (⊤ : P) = {⊥} := by ext x; simp [isCompl_top_iff]

/-- In a uniquely complemented bounded poset, `IsCompl x y` implies `complElem x = {y}`. -/
theorem complElem_eq_singleton_of_isUniqueComplemented (huniq : IsUniqueComplemented P)
    {x y : P} (hxy : IsCompl x y) : complElem x = {y} := by
  ext z; rw [mem_complElem_iff, Set.mem_singleton_iff]
  exact ⟨fun hxz ↦ (isUniqueComplemented_iff P).mp huniq x z y hxz hxy, fun hzy ↦ hzy ▸ hxy⟩

/-- In a uniquely complemented complemented poset, every `complElem x` is a singleton `{y}`. -/
theorem exists_complElem_eq_singleton_of_isUniqueComplemented [IsComplementedPoset P]
    (huniq : IsUniqueComplemented P) (x : P) : ∃ y : P, complElem x = {y} :=
  let ⟨y, hxy⟩ := (isComplementedPoset_iff P).mp inferInstance x
  ⟨y, complElem_eq_singleton_of_isUniqueComplemented huniq hxy⟩

/-- Galois polarity equivalence for `complSet`: $A \subseteq B^+$ iff $B \subseteq A^+$. -/
theorem subset_complSet_iff (A B : Set P) : A ⊆ complSet B ↔ B ⊆ complSet A :=
  ⟨fun h _ hb _ ha ↦ (h ha _ hb).symm, fun h _ ha _ hb ↦ (h hb _ ha).symm⟩

/-- Extensivity of double complementation: $A \subseteq (A^+)^+$. -/
theorem subset_complSet_complSet (A : Set P) : A ⊆ complSet (complSet A) :=
  (subset_complSet_iff A (complSet A)).mpr Set.Subset.rfl

/-- Antitonicity of `complSet`: $A \subseteq B$ implies $B^+ \subseteq A^+$. -/
theorem complSet_anti {A B : Set P} (h : A ⊆ B) : complSet B ⊆ complSet A :=
  fun _ hx _ ha ↦ hx _ (h ha)

/-- Triple complementation collapses: $((A^+)^+)^+ = A^+$. -/
theorem complSet_complSet_complSet (A : Set P) :
    complSet (complSet (complSet A)) = complSet A :=
  Set.Subset.antisymm (complSet_anti (subset_complSet_complSet A))
    (subset_complSet_complSet (complSet A))

/-- Expressing $A^+$ as the intersection $\bigcap_{x \in A} x^+$. -/
theorem complSet_eq_biInter (A : Set P) : complSet A = ⋂ x ∈ A, complElem x := by
  ext z; simp only [mem_complSet_iff, Set.mem_iInter, mem_complElem_iff, isCompl_comm]

@[simp, grind =] theorem complSet_empty : complSet (∅ : Set P) = Set.univ := by ext x; simp

section NontrivialBoundary

variable [Nontrivial P]

@[simp, grind =] theorem complSet_univ : complSet (Set.univ : Set P) = ∅ := by
  apply Set.eq_empty_of_forall_notMem; intro x hx
  have hxx : IsCompl x x := hx x trivial
  exact bot_ne_top ((disjoint_self.mp hxx.disjoint).symm.trans (codisjoint_self.mp hxx.codisjoint))

/-- In a nontrivial bounded poset, $A^+$ and $(A^+)^+$ are disjoint. -/
theorem complSet_disjoint_complSet_complSet (A : Set P) :
    Disjoint (complSet A) (complSet (complSet A)) := by
  rw [Set.disjoint_left]; intro x hx hxx; have hself : IsCompl x x := hxx x hx
  exact bot_ne_top
    ((disjoint_self.mp hself.disjoint).symm.trans (codisjoint_self.mp hself.codisjoint))

end NontrivialBoundary

end ComplOperator

/-! ### Complete ortholattice $\mathbf{Cl}(\mathbf{P})$ -/

section ComplLattice

/-- The closure operator $A \mapsto (A^+)^+$ on subsets of a bounded poset `P`. -/
def complClosure (P : Type*) [PartialOrder P] [BoundedOrder P] : ClosureOperator (Set P) where
  toFun A := complSet (complSet A)
  monotone' _ _ h := complSet_anti (complSet_anti h)
  le_closure' := subset_complSet_complSet
  idempotent' A := congrArg complSet (complSet_complSet_complSet A)

@[simp, grind =] theorem complClosure_apply {P : Type*} [PartialOrder P] [BoundedOrder P]
    (A : Set P) : complClosure P A = complSet (complSet A) := rfl
@[simp, grind =] theorem complClosure_isClosed_iff {P : Type*} [PartialOrder P] [BoundedOrder P]
    {A : Set P} : (complClosure P).IsClosed A ↔ complSet (complSet A) = A := Iff.rfl

/-- The type $\mathrm{Cl}(\mathbf{P}) = \{A \subseteq P \mid (A^+)^+ = A\}$ of closed subsets. -/
def ComplClosed (P : Type*) [PartialOrder P] [BoundedOrder P] : Type _ :=
  (complClosure P).Closeds

namespace ComplClosed

variable {P : Type*} [PartialOrder P] [BoundedOrder P]

/-- `SetLike` membership for `ComplClosed P` inherited from `Set P`. -/
instance instSetLike : SetLike (ComplClosed P) P where
  coe A := A.1; coe_injective := Subtype.val_injective

@[ext] theorem ext {A B : ComplClosed P} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := SetLike.ext h

/-- Map sending `A : Set P` to its closure `(A^+)^+` in `ComplClosed P`. -/
def toComplClosed (A : Set P) : ComplClosed P :=
  ⟨complSet (complSet A), congrArg complSet (complSet_complSet_complSet A)⟩

@[simp, grind =] theorem coe_toComplClosed (A : Set P) :
    ((toComplClosed A : ComplClosed P) : Set P) = complSet (complSet A) := rfl

/-- Complete lattice structure on `ComplClosed P` ordered by subset inclusion. -/
instance instCompleteLattice : CompleteLattice (ComplClosed P) :=
  let _ := PartialOrder.ofSetLike (ComplClosed P)
  GaloisInsertion.liftCompleteLattice
    ({ choice := fun A hA ↦ ⟨A, le_antisymm hA (subset_complSet_complSet A)⟩
       gc := fun A B ↦
         ⟨fun h ↦ (subset_complSet_complSet A).trans h, fun h ↦
           (complSet_anti (complSet_anti h)).trans_eq (complClosure_isClosed_iff.mp B.2)⟩
       le_l_u := fun _ ↦ subset_complSet_complSet _
       choice_eq := fun A hA ↦ Subtype.ext (le_antisymm (subset_complSet_complSet A) hA) } :
      GaloisInsertion (toComplClosed (P := P)) ((↑) : ComplClosed P → Set P))

@[simp] theorem coe_sSup (S : Set (ComplClosed P)) :
    ((sSup S : ComplClosed P) : Set P) = complSet (complSet (⋃ A ∈ S, (A : Set P))) := by
  change complSet (complSet (⋃₀ (SetLike.coe '' S))) = _; rw [Set.sUnion_image]
@[simp] theorem coe_sInf (S : Set (ComplClosed P)) :
    ((sInf S : ComplClosed P) : Set P) = ⋂ A ∈ S, (A : Set P) := by
  change ⋂₀ (SetLike.coe '' S) = _; rw [Set.sInter_image]
@[simp] theorem coe_sup (A B : ComplClosed P) :
    ((A ⊔ B : ComplClosed P) : Set P) = complSet (complSet ((A : Set P) ∪ B)) := rfl
@[simp] theorem coe_inf (A B : ComplClosed P) :
    ((A ⊓ B : ComplClosed P) : Set P) = (A : Set P) ∩ B := rfl
@[simp] theorem coe_top : ((⊤ : ComplClosed P) : Set P) = Set.univ := rfl
@[simp] theorem coe_bot [Nontrivial P] : ((⊥ : ComplClosed P) : Set P) = ∅ := by
  change complSet (complSet (∅ : Set P)) = ∅; rw [complSet_empty, complSet_univ]

/-- Orthocomplementation `Aᶜ = A⁺` on `ComplClosed P`. -/
instance instCompl : Compl (ComplClosed P) where
  compl A := ⟨complSet (A : Set P), complSet_complSet_complSet (A : Set P)⟩
@[simp] theorem coe_compl (A : ComplClosed P) :
    ((Aᶜ : ComplClosed P) : Set P) = complSet (A : Set P) := rfl

/-- Complete ortholattice structure $\mathbf{Cl}(\mathbf{P})$ when `P` is nontrivial. -/
instance instOrtholattice [Nontrivial P] : Ortholattice (ComplClosed P) where
  compl_compl A := SetLike.coe_injective A.2
  compl_anti {A B} h := fun _ hx b hb ↦ hx b (h hb)
  inf_compl_eq_bot A := SetLike.coe_injective <| by
    rw [coe_inf, coe_compl, coe_bot]
    have hdisj := (complSet_disjoint_complSet_complSet (A : Set P)).symm
    have hA : complSet (complSet (A : Set P)) = A := A.2
    rw [hA] at hdisj; exact hdisj.inter_eq
  sup_compl_eq_top A := SetLike.coe_injective <| by
    rw [coe_sup, coe_compl, coe_top]
    have hemp : complSet ((A : Set P) ∪ complSet (A : Set P)) = ∅ := by
      apply Set.eq_empty_of_forall_notMem; intro x hx
      exact Set.disjoint_left.mp (complSet_disjoint_complSet_complSet (A : Set P))
        (complSet_anti Set.subset_union_left hx) (complSet_anti Set.subset_union_right hx)
    rw [hemp, complSet_empty]

end ComplClosed

/-- In a nontrivial uniquely complemented poset, closed subsets are `{∅, Set.univ}` together
with `complElem x` (`x ∈ P`). -/
theorem complClosed_range_eq_of_isUniqueComplemented {P : Type*} [PartialOrder P]
    [BoundedOrder P] [Nontrivial P] (huniq : IsUniqueComplemented P) :
    Set.range ((↑) : ComplClosed P → Set P) = {∅, Set.univ} ∪ Set.range complElem := by
  ext S; refine ⟨?_, ?_⟩
  · rintro ⟨A, rfl⟩
    let B : Set P := complSet (A : Set P); have hAB : (A : Set P) = complSet B := A.2.symm
    by_cases hB0 : B = ∅
    · left; right; rw [hAB, hB0, complSet_empty]; exact Set.mem_singleton _
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hB0
      by_cases hB1 : ∀ y ∈ B, y = x
      · right
        exact ⟨x, by rw [complElem_def, ← Set.eq_singleton_iff_unique_mem.mpr ⟨hx, hB1⟩, ← hAB]⟩
      · left; left; push Not at hB1; obtain ⟨y, hy, hyx⟩ := hB1
        rw [hAB]; apply Set.eq_empty_of_forall_notMem; intro z hz
        exact hyx ((isUniqueComplemented_iff P).mp huniq z y x (hz y hy) (hz x hx))
  · rintro ((rfl | rfl) | ⟨x, rfl⟩)
    · exact ⟨⊥, ComplClosed.coe_bot⟩
    · exact ⟨⊤, ComplClosed.coe_top⟩
    · exact ⟨⟨complElem x, complSet_complSet_complSet {x}⟩, rfl⟩

end ComplLattice

/-! ### Pentagon $\mathbf{N}_5$ and $\mathbf{Cl}(\mathbf{N}_5)$ -/

section PentagonAndModularIso

/-- Constructs `ComplClosed P ≃o ModularM (Fin n)` from a partition of `P` into `n > 1` blocks
with uniform, nonempty, pairwise disjoint `complElem` fibers. -/
noncomputable def complClosedOrderIsoModularMOfPartition {P : Type*} [PartialOrder P]
    [BoundedOrder P] [Nontrivial P] {n : ℕ} (hn : 1 < n) (block : P → Fin n)
    (rep : Fin n → P) (hcompl : ∀ x, complElem x = complElem (rep (block x)))
    (hdisj : ∀ i j, i ≠ j → Disjoint (complElem (rep i)) (complElem (rep j)))
    (hne : ∀ i, (complElem (rep i)).Nonempty) : ComplClosed P ≃o ModularM (Fin n) := by
  let atom : Fin n → ComplClosed P :=
    fun i ↦ ⟨complElem (rep i), complSet_complSet_complSet {rep i}⟩
  have hbot_ne : ∀ i, atom i ≠ ⊥ := fun i hi ↦ by
    obtain ⟨z, hz⟩ := hne i; have hz' : z ∈ ((⊥ : ComplClosed P) : Set P) := hi ▸ hz
    rw [ComplClosed.coe_bot] at hz'; exact Set.notMem_empty z hz'
  have htop_ne : ∀ i, atom i ≠ ⊤ := fun i hi ↦ by
    rcases eq_or_ne i.val 0 with h0 | h0
    · obtain ⟨z, hz⟩ := hne ⟨1, hn⟩
      exact Set.disjoint_left.mp
        (hdisj i ⟨1, hn⟩ fun h ↦ by have hv : i.val = 1 := congrArg Fin.val h; omega)
        (show z ∈ (atom i : Set P) from by rw [hi, ComplClosed.coe_top]; trivial) hz
    · obtain ⟨z, hz⟩ := hne ⟨0, by omega⟩
      exact Set.disjoint_left.mp (hdisj i ⟨0, by omega⟩ fun h ↦ h0 (congrArg Fin.val h))
        (show z ∈ (atom i : Set P) from by rw [hi, ComplClosed.coe_top]; trivial) hz
  have hnot_le : ∀ i j, i ≠ j → ¬ atom i ≤ atom j := fun i j hij hle ↦ by
    obtain ⟨z, hz⟩ := hne i; exact Set.disjoint_left.mp (hdisj i j hij) hz (hle hz)
  have hbt : (⊥ : ComplClosed P) ≠ ⊤ := fun h ↦
    hbot_ne ⟨0, by omega⟩ (le_antisymm (h ▸ le_top) bot_le)
  let invFun : ModularM (Fin n) → ComplClosed P | .bot => ⊥ | .atom i => atom i | .top => ⊤
  have hrel : ∀ x y : ModularM (Fin n), invFun x ≤ invFun y ↔ x ≤ y := fun x y ↦ by
    rcases x with _ | i | _ <;> rcases y with _ | j | _ <;>
      simp only [invFun] <;> rw [ModularM.le_def]
    all_goals first
      | exact iff_of_true le_rfl (by simp) | exact iff_of_true bot_le (by simp)
      | exact iff_of_true le_top (by simp)
      | exact iff_of_false (fun h ↦ hbot_ne _ (le_antisymm h bot_le))
          (by rintro (h | h | h) <;> cases h)
      | exact iff_of_false (fun h ↦ hbt (le_antisymm bot_le h)) (by rintro (h | h | h) <;> cases h)
      | exact iff_of_false (fun h ↦ htop_ne _ (le_antisymm le_top h))
          (by rintro (h | h | h) <;> cases h) |
      (by_cases hij : i = j
       · subst hij; exact iff_of_true le_rfl (by simp)
       · refine iff_of_false (hnot_le i j hij) ?_
         rintro (h | h | h); cases h; cases h; exact hij (ModularM.atom.inj h))
  have hinv_inj : Function.Injective invFun := fun x y h ↦
    le_antisymm ((hrel x y).mp (h ▸ le_rfl)) ((hrel y x).mp (h ▸ le_rfl))
  have hinv_surj : Function.Surjective invFun := by
    intro S; let B : Set P := complSet (S : Set P); have hSB : (S : Set P) = complSet B := S.2.symm
    by_cases hB0 : B = ∅
    · exact ⟨.top, SetLike.coe_injective (by rw [ComplClosed.coe_top, hSB, hB0, complSet_empty])⟩
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hB0
      by_cases hB1 : ∀ y ∈ B, block y = block x
      · refine ⟨.atom (block x), SetLike.coe_injective ?_⟩
        change complElem (rep (block x)) = (S : Set P); rw [hSB, complSet_eq_biInter]
        ext z; simp only [Set.mem_iInter]
        refine ⟨fun hz y hy ↦ ?_, fun hz ↦ hcompl x ▸ hz x hx⟩
        have h' : z ∈ complElem (rep (block x)) := hz; rwa [← hB1 y hy, ← hcompl y] at h'
      · refine ⟨.bot, SetLike.coe_injective ?_⟩
        push Not at hB1; obtain ⟨y, hy, hyx⟩ := hB1
        rw [ComplClosed.coe_bot, hSB]; symm; apply Set.eq_empty_of_forall_notMem; intro z hz
        rw [complSet_eq_biInter, Set.mem_iInter₂] at hz
        exact Set.disjoint_left.mp (hdisj (block x) (block y) hyx.symm)
          (hcompl x ▸ hz x hx) (hcompl y ▸ hz y hy)
  exact (⟨Equiv.ofBijective invFun ⟨hinv_inj, hinv_surj⟩, fun {x y} ↦ hrel x y⟩ :
    ModularM (Fin n) ≃o ComplClosed P).symm

/-- Characterization of complementation pairs in `PentagonN5`. -/
theorem pentagonN5_isCompl_iff (x y : PentagonN5) :
    IsCompl x y ↔
      (x = .bot ∧ y = .top) ∨ (x = .top ∧ y = .bot) ∨
      (x = .c ∧ (y = .a ∨ y = .b)) ∨ ((x = .a ∨ x = .b) ∧ y = .c) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, PentagonN5.inf_eq_infFun,
    PentagonN5.sup_eq_supFun, PentagonN5.bot_eq, PentagonN5.top_eq]
  revert x y; decide

/-- The five-element pentagon lattice `PentagonN5` ($\mathbf{N}_5$) is complemented. -/
theorem pentagonN5_isComplemented : IsComplementedPoset PentagonN5 := by
  rw [isComplementedPoset_iff]; rintro (_ | _ | _ | _ | _)
  · exact ⟨.top, (pentagonN5_isCompl_iff .bot .top).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨.c, (pentagonN5_isCompl_iff .a .c).mpr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩)))⟩
  · exact ⟨.c, (pentagonN5_isCompl_iff .b .c).mpr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩)))⟩
  · exact ⟨.a, (pentagonN5_isCompl_iff .c .a).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))⟩
  · exact ⟨.bot, (pentagonN5_isCompl_iff .top .bot).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

/-- In `PentagonN5`, the complement set of `PentagonN5.c` is `{PentagonN5.a, PentagonN5.b}`. -/
theorem pentagonN5_complElem_c : complElem PentagonN5.c = {PentagonN5.a, PentagonN5.b} := by
  ext y; rw [mem_complElem_iff, pentagonN5_isCompl_iff]; cases y <;> simp

/-- The complete ortholattice $\mathbf{Cl}(\mathbf{N}_5)$ is order-isomorphic to
$\mathcal{M}_4$ (`ModularM (Fin 4)`). -/
noncomputable def pentagonN5_complClosed_orderIso : ComplClosed PentagonN5 ≃o ModularM (Fin 4) := by
  let block : PentagonN5 → Fin 4 | .top => 0 | .bot => 1 | .c => 2 | .a | .b => 3
  let rep : Fin 4 → PentagonN5 | 0 => .top | 1 => .bot | 2 => .c | 3 => .a
  refine complClosedOrderIsoModularMOfPartition (by decide) block rep ?_ ?_ ?_
  · intro x; ext z; simp only [mem_complElem_iff, pentagonN5_isCompl_iff]
    cases x <;> cases z <;> simp [block, rep]
  · intro i j hij; rw [Set.disjoint_left]; intro z hz1 hz2
    simp only [mem_complElem_iff, pentagonN5_isCompl_iff] at hz1 hz2
    fin_cases i <;> fin_cases j <;> cases z <;> simp_all [rep]
  · intro i
    exact ((isComplementedPoset_iff PentagonN5).mp pentagonN5_isComplemented (rep i)).imp
      fun _ h ↦ mem_complElem_iff.mpr h

end PentagonAndModularIso

/-! ### Proposition 3.2 -/

section Proposition32

/-- A bounded poset `P` contains a bounded sublattice isomorphic to $\mathbf{N}_5$. -/
def ContainsBoundedSublatticeN5 (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  ∃ S : Set P, (⊥ : P) ∈ S ∧ (⊤ : P) ∈ S ∧
    (∀ x ∈ S, ∀ y ∈ S, (∃ z ∈ S, IsLUB {x, y} z) ∧ (∃ w ∈ S, IsGLB {x, y} w)) ∧
    Nonempty (S ≃o PentagonN5)

theorem containsBoundedSublatticeN5_def (P : Type*) [PartialOrder P] [BoundedOrder P] :
    ContainsBoundedSublatticeN5 P = (∃ S : Set P, (⊥ : P) ∈ S ∧ (⊤ : P) ∈ S ∧
      (∀ x ∈ S, ∀ y ∈ S, (∃ z ∈ S, IsLUB {x, y} z) ∧ (∃ w ∈ S, IsGLB {x, y} w)) ∧
      Nonempty (S ≃o PentagonN5)) := rfl
@[simp, grind =] lemma containsBoundedSublatticeN5_iff (P : Type*) [PartialOrder P]
    [BoundedOrder P] :
    ContainsBoundedSublatticeN5 P ↔ ∃ S : Set P, (⊥ : P) ∈ S ∧ (⊤ : P) ∈ S ∧
      (∀ x ∈ S, ∀ y ∈ S, (∃ z ∈ S, IsLUB {x, y} z) ∧ (∃ w ∈ S, IsGLB {x, y} w)) ∧
      Nonempty (S ≃o PentagonN5) := Iff.rfl

private lemma isLUB_of_le_pair {P : Type*} [Preorder P] {x y : P} (h : x ≤ y) : IsLUB {x, y} y :=
  ⟨fun _ hw ↦ by rcases hw with rfl | rfl <;> first | exact le_rfl | exact h,
    fun _ hz ↦ hz (Set.mem_insert_of_mem x rfl)⟩

private lemma isGLB_of_le_pair {P : Type*} [Preorder P] {x y : P} (h : x ≤ y) : IsGLB {x, y} x :=
  ⟨fun _ hw ↦ by rcases hw with rfl | rfl <;> first | exact le_rfl | exact h,
    fun _ hz ↦ hz (Set.mem_insert x {y})⟩

variable {P : Type*} [PartialOrder P] [BoundedOrder P]

/-- Every element `a` belongs to $(a^+)^+$. -/
theorem mem_complSet_complElem (a : P) : a ∈ complSet (complElem a) :=
  subset_complSet_complSet {a} (Set.mem_singleton a)

/-- Triple complementation on an element satisfies $((a^+)^+)^+ = a^+$. -/
theorem complSet_complSet_complElem (a : P) :
    complSet (complSet (complElem a)) = complElem a := complSet_complSet_complSet {a}

/-- For every `a : P`, `complElem a` is order-convex (`Set.OrdConnected`). -/
theorem ordConnected_complElem (a : P) : (complElem a).OrdConnected := by
  rw [Set.ordConnected_iff]; intro b hb c hc _ d hd; rw [mem_complElem_iff] at hb hc ⊢
  exact ⟨hc.disjoint.mono_right hd.2, hb.codisjoint.mono_right hd.1⟩

/-- If $x \mapsto (x^+)^+$ is not injective, then $(x^+)^+ = \{x\}$ fails for some $x$. -/
theorem not_forall_complSet_complElem_eq_singleton_of_not_injective
    (h : ¬ Function.Injective (fun x : P ↦ complSet (complElem x))) :
    ¬ ∀ x : P, complSet (complElem x) = {x} := by
  intro hall; apply h; intro a b hab; dsimp only at hab
  rw [hall a, hall b, Set.singleton_eq_singleton_iff] at hab; exact hab

private lemma not_containsBoundedSublatticeN5_of_forall_isAntichain
    (hanti : ∀ x : P, IsAntichain (· ≤ ·) (complElem x)) : ¬ ContainsBoundedSublatticeN5 P := by
  rintro ⟨S, hbot, htop, hsub, ⟨e⟩⟩
  have heb : e ⟨⊥, hbot⟩ = .bot :=
    le_bot_iff.mp (e.le_symm_apply.mp (bot_le : (⟨⊥, hbot⟩ : S) ≤ e.symm ⊥))
  have het : e ⟨⊤, htop⟩ = .top :=
    top_le_iff.mp (e.symm_apply_le.mp (le_top : e.symm ⊤ ≤ (⟨⊤, htop⟩ : S)))
  have hcomp_of_n5 : ∀ p : PentagonN5, (p = .a ∨ p = .b) →
      IsCompl (e.symm .c : P) (e.symm p : P) := by
    intro p hp; obtain ⟨⟨z, hzS, hz⟩, ⟨w, hwS, hw⟩⟩ := hsub _ (e.symm .c).2 _ (e.symm p).2
    have hcz : (.c : PentagonN5) ≤ e ⟨z, hzS⟩ := e.symm_apply_le.mp (hz.1 (Set.mem_insert _ _))
    have hpz : p ≤ e ⟨z, hzS⟩ := e.symm_apply_le.mp (hz.1 (Set.mem_insert_of_mem _ rfl))
    have hztop : e ⟨z, hzS⟩ = .top := by
      rcases hp with rfl | rfl <;> revert hcz hpz <;> cases e ⟨z, hzS⟩ <;> decide
    have hwc : e ⟨w, hwS⟩ ≤ (.c : PentagonN5) := e.le_symm_apply.mp (hw.1 (Set.mem_insert _ _))
    have hwp : e ⟨w, hwS⟩ ≤ p := e.le_symm_apply.mp (hw.1 (Set.mem_insert_of_mem _ rfl))
    have hwbot : e ⟨w, hwS⟩ = .bot := by
      rcases hp with rfl | rfl <;> revert hwc hwp <;> cases e ⟨w, hwS⟩ <;> decide
    have hw_eq : w = ⊥ := congrArg Subtype.val (e.injective (hwbot.trans heb.symm))
    have hz_eq : z = ⊤ := congrArg Subtype.val (e.injective (hztop.trans het.symm))
    exact (isCompl_iff_isGLB_and_isLUB _ _).mpr ⟨hw_eq ▸ hw, hz_eq ▸ hz⟩
  exact hanti _ (mem_complElem_iff.mpr (hcomp_of_n5 .a (Or.inl rfl)))
    (mem_complElem_iff.mpr (hcomp_of_n5 .b (Or.inr rfl)))
    (fun heq ↦ by cases e.symm.injective (Subtype.ext heq))
    (e.symm.monotone (by decide : (.a : PentagonN5) ≤ .b))

private lemma exists_n5_of_not_isAntichain {b c d : P} (hc : IsCompl b c) (hd : IsCompl b d)
    (hne : c ≠ d) (hcd : c ≤ d) : ContainsBoundedSublatticeN5 P := by
  have hc_ne_top : c ≠ ⊤ := fun h ↦ hne (le_antisymm hcd (h ▸ le_top))
  have hd_ne_bot : d ≠ ⊥ := fun h ↦ hne ((le_bot_iff.mp (h ▸ hcd)).trans h.symm)
  have hc_ne_bot : c ≠ ⊥ := fun h ↦
    hd_ne_bot (top_disjoint.mp ((isCompl_bot_iff.mp (h ▸ hc.symm)) ▸ hd).disjoint)
  have hd_ne_top : d ≠ ⊤ := fun h ↦
    hc_ne_top (bot_codisjoint.mp ((isCompl_top_iff.mp (h ▸ hd.symm)) ▸ hc).codisjoint)
  have hb_ne_bot : b ≠ ⊥ := fun h ↦ hc_ne_top (isCompl_bot_iff.mp (h ▸ hc))
  have hb_ne_top : b ≠ ⊤ := fun h ↦ hc_ne_bot (isCompl_top_iff.mp (h ▸ hc))
  have hbot_ne_top : (⊥ : P) ≠ ⊤ := fun h ↦ hc_ne_top (top_unique (h ▸ bot_le))
  let S : Set P := {⊥, c, d, b, ⊤}; have hS_bot : ⊥ ∈ S := by simp [S]
  have hS_top : ⊤ ∈ S := by simp [S]
  have hsub : ∀ x ∈ S, ∀ y ∈ S, (∃ z ∈ S, IsLUB {x, y} z) ∧ (∃ w ∈ S, IsGLB {x, y} w) := by
    have hpair : ∀ {x y : P}, x ∈ S → y ∈ S → ((x ≤ y ∨ y ≤ x) ∨ IsCompl x y) →
        (∃ z ∈ S, IsLUB {x, y} z) ∧ (∃ w ∈ S, IsGLB {x, y} w) := by
      rintro x y hx hy ((h | h) | h)
      · exact ⟨⟨y, hy, isLUB_of_le_pair h⟩, ⟨x, hx, isGLB_of_le_pair h⟩⟩
      · exact ⟨⟨x, hx, by simpa only [Set.pair_comm] using isLUB_of_le_pair h⟩,
          ⟨y, hy, by simpa only [Set.pair_comm] using isGLB_of_le_pair h⟩⟩
      · exact ⟨⟨⊤, hS_top, (isCompl_iff_isGLB_and_isLUB x y).mp h |>.2⟩,
          ⟨⊥, hS_bot, (isCompl_iff_isGLB_and_isLUB x y).mp h |>.1⟩⟩
    intro x hx y hy; rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl
    all_goals apply hpair (by simp [S]) (by simp [S])
    all_goals first | exact Or.inl (Or.inl le_rfl) | exact Or.inl (Or.inl bot_le) |
      exact Or.inl (Or.inl le_top) | exact Or.inl (Or.inr bot_le) | exact Or.inl (Or.inr le_top) |
      exact Or.inl (Or.inl ‹_›) | exact Or.inl (Or.inr ‹_›) | exact Or.inr ‹_› |
      exact Or.inr ‹IsCompl _ _›.symm
  let f : PentagonN5 → S
    | .bot => ⟨⊥, hS_bot⟩ | .a => ⟨c, by simp [S]⟩ | .b => ⟨d, by simp [S]⟩
    | .c => ⟨b, by simp [S]⟩ | .top => ⟨⊤, hS_top⟩
  have hrel : ∀ p q : PentagonN5, (f p : P) ≤ (f q : P) ↔ p ≤ q := fun p q ↦ by
    cases p <;> cases q <;> first | exact iff_of_true le_rfl (by decide) |
      exact iff_of_true bot_le (by decide) | exact iff_of_true le_top (by decide) |
      exact iff_of_true hcd (by decide) |
      exact iff_of_false (fun h ↦ hbot_ne_top (le_bot_iff.mp h).symm) (by decide) |
      exact iff_of_false (fun h ↦ ‹_ ≠ ⊥› (le_bot_iff.mp h)) (by decide) |
      exact iff_of_false (fun h ↦ ‹_ ≠ ⊤› (top_le_iff.mp h)) (by decide) |
      exact iff_of_false (fun h ↦ hb_ne_bot (hc.disjoint.eq_bot_of_le h)) (by decide) |
      exact iff_of_false (fun h ↦ hc_ne_bot (hc.disjoint.eq_bot_of_ge h)) (by decide) |
      exact iff_of_false (fun h ↦ hb_ne_bot (hd.disjoint.eq_bot_of_le h)) (by decide) |
      exact iff_of_false (fun h ↦ hd_ne_bot (hd.disjoint.eq_bot_of_ge h)) (by decide) |
      exact iff_of_false (fun h ↦ hne (le_antisymm hcd h)) (by decide)
  have hf_inj : Function.Injective f := fun p q h ↦
    le_antisymm ((hrel p q).mp (h ▸ le_rfl)) ((hrel q p).mp (h ▸ le_rfl))
  have hf_surj : Function.Surjective f := by
    rintro ⟨x, rfl | rfl | rfl | rfl | rfl⟩
    exacts [⟨.bot, rfl⟩, ⟨.a, rfl⟩, ⟨.b, rfl⟩, ⟨.c, rfl⟩, ⟨.top, rfl⟩]
  exact ⟨S, hS_bot, hS_top, hsub, ⟨(⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩,
    fun {p q} ↦ hrel p q⟩ : PentagonN5 ≃o S).symm⟩⟩

/-- In a nontrivial complemented poset `P`, every `complElem x` is an antichain iff `P` contains
no bounded sublattice isomorphic to `PentagonN5` ($\mathbf{N}_5$). -/
theorem forall_isAntichain_complElem_iff [IsComplementedPoset P] [Nontrivial P] :
    (∀ x : P, IsAntichain (· ≤ ·) (complElem x)) ↔ ¬ ContainsBoundedSublatticeN5 P := by
  let _ := ‹IsComplementedPoset P›; let _ := ‹Nontrivial P›
  refine ⟨not_containsBoundedSublatticeN5_of_forall_isAntichain, fun hnot x ↦ ?_⟩
  by_contra hanti; simp only [IsAntichain, Set.Pairwise, not_forall] at hanti
  obtain ⟨c, hc, d, hd, hne, hcd⟩ := hanti
  exact hnot (exists_n5_of_not_isAntichain (mem_complElem_iff.mp hc)
    (mem_complElem_iff.mp hd) hne (not_not.mp hcd))

end Proposition32

/-! ### Examples 3.3 and 3.4, and Proposition 3.5 -/

section ExamplesAndProp35

/-- Kernel-reducible `DecidableEq` via an injective index map `toNat : P → ℕ`. -/
@[instance_reducible] def decidableEqOfToNat {P : Type*} (toNat : P → ℕ)
    (hinj : Function.Injective toNat) : DecidableEq P := fun x y ↦
  match decEq (toNat x) (toNat y) with
  | isTrue h => isTrue (hinj h) | isFalse h => isFalse (fun hxy ↦ h (congrArg toNat hxy))

/-- Fast kernel-reducible `Decidable` instance for `∀ x : P, p x` via `Fin n`. -/
@[instance_reducible] def decidableForallOfFin {P : Type*} {n : ℕ} (toNat : P → ℕ) (ofNat : ℕ → P)
    (hof : ∀ x, ofNat (toNat x) = x) (hlt : ∀ x, toNat x < n) (p : P → Prop) [DecidablePred p] :
    Decidable (∀ x : P, p x) :=
  decidable_of_iff (∀ i : Fin n, p (ofNat i.val))
    ⟨fun h x ↦ hof x ▸ h ⟨toNat x, hlt x⟩, fun h i ↦ h (ofNat i.val)⟩

/-- Fast kernel-reducible `Decidable` instance for `∃ x : P, p x` via `Fin n`. -/
@[instance_reducible] def decidableExistsOfFin {P : Type*} {n : ℕ} (toNat : P → ℕ) (ofNat : ℕ → P)
    (hof : ∀ x, ofNat (toNat x) = x) (hlt : ∀ x, toNat x < n) (p : P → Prop) [DecidablePred p] :
    Decidable (∃ x : P, p x) :=
  decidable_of_iff (∃ i : Fin n, p (ofNat i.val))
    ⟨fun ⟨i, hi⟩ ↦ ⟨ofNat i.val, hi⟩, fun ⟨x, hx⟩ ↦ ⟨⟨toNat x, hlt x⟩, (hof x).symm ▸ hx⟩⟩

/-- The 10-element non-distributive complemented poset where every `complElem x` is an
antichain. -/
inductive Fig4Poset : Type | zero | a | b | c | d | e | f | g | h | one

namespace Fig4Poset

/-- Index encoding `Fig4Poset → ℕ` in `{0, ..., 9}`. -/
def toNat : Fig4Poset → ℕ
  | .zero => 0 | .a => 1 | .b => 2 | .c => 3 | .d => 4
  | .e => 5 | .f => 6 | .g => 7 | .h => 8 | .one => 9
/-- Decoding map `ℕ → Fig4Poset` inverse to `toNat` on `{0, ..., 9}`. -/
def ofNat : ℕ → Fig4Poset
  | 0 => .zero | 1 => .a | 2 => .b | 3 => .c | 4 => .d
  | 5 => .e | 6 => .f | 7 => .g | 8 => .h | 9 => .one | _ => .zero
@[simp, grind =] theorem ofNat_toNat (x : Fig4Poset) : ofNat (toNat x) = x := by cases x <;> rfl
theorem toNat_lt (x : Fig4Poset) : toNat x < 10 := by cases x <;> decide
theorem toNat_ofNat {k : ℕ} (hk : k < 10) : toNat (ofNat k) = k := by
  match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl | _ + 10 => exact absurd hk (by omega)
theorem toNat_injective : Function.Injective toNat :=
  fun _ _ h ↦ by simpa only [ofNat_toNat] using congrArg ofNat h
instance instDecidableEq : DecidableEq Fig4Poset := decidableEqOfToNat toNat toNat_injective
instance (priority := 1100) instDecidableForall (p : Fig4Poset → Prop) [DecidablePred p] :
    Decidable (∀ x : Fig4Poset, p x) := decidableForallOfFin toNat ofNat ofNat_toNat toNat_lt p
instance (priority := 1100) instDecidableExists (p : Fig4Poset → Prop) [DecidablePred p] :
    Decidable (∃ x : Fig4Poset, p x) := decidableExistsOfFin toNat ofNat ofNat_toNat toNat_lt p
/-- Upper-cone bitmasks for `Fig4Poset`. -/
def upperMask : Fig4Poset → ℕ
  | .zero => 1023 | .a => 738 | .b => 804 | .c => 808 | .d => 976
  | .e => 544 | .f => 576 | .g => 640 | .h => 768 | .one => 512
/-- Lower-cone bitmasks for `Fig4Poset`. -/
def lowerMask : Fig4Poset → ℕ
  | .zero => 1 | .a => 3 | .b => 5 | .c => 9 | .d => 17
  | .e => 47 | .f => 83 | .g => 147 | .h => 285 | .one => 1023
instance instFintype : Fintype Fig4Poset where
  elems := ⟨([.zero, .a, .b, .c, .d, .e, .f, .g, .h, .one] : List Fig4Poset), by decide⟩
  complete x := by cases x <;> decide
instance instPartialOrder : PartialOrder Fig4Poset :=
  partialOrderOfBitmask toNat upperMask toNat_injective (by decide) (by decide) (by decide)
instance instDecidableLE : DecidableLE Fig4Poset :=
  fun x y ↦ inferInstanceAs (Decidable ((upperMask x).testBit (toNat y) = true))
instance instDecidableLT : DecidableLT Fig4Poset :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))
instance instBoundedOrder : BoundedOrder Fig4Poset :=
  boundedOrderOfBitmask .zero .one (by decide) (by decide)
instance instNontrivial : Nontrivial Fig4Poset := ⟨⟨.zero, .one, by decide⟩⟩
theorem le_iff_upperMask {x y : Fig4Poset} :
    x ≤ y ↔ (upperMask x).testBit (toNat y) = true := Iff.rfl
theorem le_iff_lowerMask {x y : Fig4Poset} :
    x ≤ y ↔ (lowerMask y).testBit (toNat x) = true := by revert x y; decide
theorem isCompl_iff_masks_fig4 (x y : Fig4Poset) :
    IsCompl x y ↔
      lowerMask x &&& lowerMask y = lowerMask ⊥ ∧ upperMask x &&& upperMask y = upperMask ⊤ :=
  isCompl_iff_masks toNat lowerMask upperMask 10 (fun _ _ ↦ le_iff_lowerMask)
    (fun _ _ ↦ le_iff_upperMask) (by decide) (by decide) (fun k hk ↦ ⟨ofNat k, toNat_ofNat hk⟩)
    x y
end Fig4Poset

/-- Block map partitioning `Fig4Poset` into 8 complement equivalence classes. -/
def fig4Block : Fig4Poset → Fin 8
  | .one => 0 | .h => 1 | .f => 2 | .g => 2 | .e => 3
  | .d => 4 | .b => 5 | .c => 5 | .a => 6 | .zero => 7

/-- Canonical block representatives in `Fig4Poset`. -/
def fig4Rep : Fin 8 → Fig4Poset
  | 0 => .one | 1 => .h | 2 => .f | 3 => .e | 4 => .d | 5 => .b | 6 => .a | 7 => .zero

theorem fig4Poset_isCompl_iff (x y : Fig4Poset) :
    IsCompl x y ↔ (fig4Block x).val + (fig4Block y).val = 7 := by
  rw [Fig4Poset.isCompl_iff_masks_fig4]; revert x y; decide

theorem fig4Poset_isComplemented : IsComplementedPoset Fig4Poset :=
  isComplementedPoset_of_masks Fig4Poset.toNat Fig4Poset.lowerMask Fig4Poset.upperMask
    (fun _ _ ↦ Fig4Poset.le_iff_lowerMask) (fun _ _ ↦ Fig4Poset.le_iff_upperMask) (by decide)

/-- `Fig4Poset` is not distributive, witnessed by
$L(U(a, b), c) = \{0, c\} \ne \{0\} = LU(L(a, c), L(b, c))$. -/
theorem fig4Poset_not_isDistributivePoset : ¬ IsDistributivePoset Fig4Poset := by
  have hlhs : lowerCone (upperCone {Fig4Poset.a, Fig4Poset.b} ∪ {Fig4Poset.c}) =
      {Fig4Poset.zero, Fig4Poset.c} := by
    have hU : upperCone {Fig4Poset.a, Fig4Poset.b} = {Fig4Poset.e, Fig4Poset.one} := by
      ext z; simp only [mem_upperCone_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        forall_eq_or_imp, forall_eq]; cases z <;> decide
    rw [hU]; ext z; simp only [mem_lowerCone_iff, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, or_imp, forall_and, forall_eq]; cases z <;> decide
  have hrhs : lowerCone (upperCone (lowerCone {Fig4Poset.a, Fig4Poset.c} ∪
      lowerCone {Fig4Poset.b, Fig4Poset.c})) = {Fig4Poset.zero} := by
    have hpair : ∀ x y : Fig4Poset, (∀ z : Fig4Poset, (z ≤ x ∧ z ≤ y) ↔ z = .zero) →
        lowerCone {x, y} = {Fig4Poset.zero} := fun x y h ↦ by
      ext z; simpa only [mem_lowerCone_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        forall_eq_or_imp, forall_eq] using h z
    rw [hpair _ _ (by decide), hpair _ _ (by decide), Set.union_self]
    ext z; simp only [mem_lowerCone_iff, mem_upperCone_iff, Set.mem_singleton_iff, forall_eq]
    cases z <;> decide
  intro hdist; have heq := (isDistributivePoset_iff_d1 Fig4Poset).mp hdist .a .b .c
  rw [hlhs, hrhs] at heq
  have hc_mem : Fig4Poset.c ∈ ({Fig4Poset.zero} : Set Fig4Poset) := by rw [← heq]; simp
  exact absurd (Set.mem_singleton_iff.mp hc_mem) (by decide)

theorem fig4Poset_complElem_b : complElem Fig4Poset.b = {Fig4Poset.f, Fig4Poset.g} := by
  ext y; rw [mem_complElem_iff, fig4Poset_isCompl_iff]; cases y <;> simp [fig4Block]

theorem fig4Poset_complElem_c : complElem Fig4Poset.c = {Fig4Poset.f, Fig4Poset.g} := by
  ext y; rw [mem_complElem_iff, fig4Poset_isCompl_iff]; cases y <;> simp [fig4Block]

theorem fig4Poset_forall_isAntichain_complElem :
    ∀ x : Fig4Poset, IsAntichain (· ≤ ·) (complElem x) := by
  intro x y hy z hz hne hle; rw [mem_complElem_iff, fig4Poset_isCompl_iff] at hy hz
  exact (by decide : ∀ u v : Fig4Poset, fig4Block u = fig4Block v → u ≠ v → ¬ u ≤ v)
    y z (Fin.ext (by omega)) hne hle

theorem fig4Poset_not_containsBoundedSublatticeN5 : ¬ ContainsBoundedSublatticeN5 Fig4Poset :=
  (@forall_isAntichain_complElem_iff Fig4Poset _ _ fig4Poset_isComplemented _).mp
    fig4Poset_forall_isAntichain_complElem

/-- The complete ortholattice $\mathbf{Cl}(\mathbf{P})$ of `Fig4Poset` is order-isomorphic to
$\mathcal{M}_8$ (`ModularM (Fin 8)`). -/
noncomputable def fig4Poset_complClosed_orderIso : ComplClosed Fig4Poset ≃o ModularM (Fin 8) := by
  refine complClosedOrderIsoModularMOfPartition (by decide) fig4Block fig4Rep ?_ ?_ ?_
  · intro x; ext z; simp only [mem_complElem_iff, fig4Poset_isCompl_iff]
    have hr : fig4Block (fig4Rep (fig4Block x)) = fig4Block x := by cases x <;> rfl
    rw [hr]
  · intro i j hij; rw [Set.disjoint_left]; intro z hz1 hz2
    simp only [mem_complElem_iff, fig4Poset_isCompl_iff] at hz1 hz2
    have hb : ∀ k : Fin 8, fig4Block (fig4Rep k) = k := fun k ↦ by fin_cases k <;> rfl
    rw [hb] at hz1; rw [hb] at hz2; exact hij (Fin.ext (by omega))
  · intro i
    exact ((isComplementedPoset_iff Fig4Poset).mp fig4Poset_isComplemented (fig4Rep i)).imp
      fun _ h ↦ mem_complElem_iff.mpr h

/-- The 12-element non-distributive complemented poset obtained as the horizontal sum of
`Fig4Poset` and the four-element chain `0 < i < j < 1`. -/
inductive Fig6Poset : Type | zero | a | b | c | d | i | e | f | g | h | j | one

namespace Fig6Poset

/-- Index encoding `Fig6Poset → ℕ` in `{0, ..., 11}`. -/
def toNat : Fig6Poset → ℕ
  | .zero => 0 | .a => 1 | .b => 2 | .c => 3 | .d => 4 | .i => 5
  | .e => 6 | .f => 7 | .g => 8 | .h => 9 | .j => 10 | .one => 11
/-- Decoding map `ℕ → Fig6Poset` inverse to `toNat` on `{0, ..., 11}`. -/
def ofNat : ℕ → Fig6Poset
  | 0 => .zero | 1 => .a | 2 => .b | 3 => .c | 4 => .d | 5 => .i
  | 6 => .e | 7 => .f | 8 => .g | 9 => .h | 10 => .j | 11 => .one | _ => .zero
@[simp, grind =] theorem ofNat_toNat (x : Fig6Poset) : ofNat (toNat x) = x := by cases x <;> rfl
theorem toNat_lt (x : Fig6Poset) : toNat x < 12 := by cases x <;> decide
theorem toNat_ofNat {k : ℕ} (hk : k < 12) : toNat (ofNat k) = k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
  | _ + 12 => exact absurd hk (by omega)
theorem toNat_injective : Function.Injective toNat :=
  fun _ _ h ↦ by simpa only [ofNat_toNat] using congrArg ofNat h
instance instDecidableEq : DecidableEq Fig6Poset := decidableEqOfToNat toNat toNat_injective
instance (priority := 1100) instDecidableForall (p : Fig6Poset → Prop) [DecidablePred p] :
    Decidable (∀ x : Fig6Poset, p x) := decidableForallOfFin toNat ofNat ofNat_toNat toNat_lt p
instance (priority := 1100) instDecidableExists (p : Fig6Poset → Prop) [DecidablePred p] :
    Decidable (∃ x : Fig6Poset, p x) := decidableExistsOfFin toNat ofNat ofNat_toNat toNat_lt p
/-- Upper-cone bitmasks for `Fig6Poset`. -/
def upperMask : Fig6Poset → ℕ
  | .zero => 4095 | .a => 2498 | .b => 2628 | .c => 2632 | .d => 2960 | .i => 3104
  | .e => 2112 | .f => 2176 | .g => 2304 | .h => 2560 | .j => 3072 | .one => 2048
/-- Lower-cone bitmasks for `Fig6Poset`. -/
def lowerMask : Fig6Poset → ℕ
  | .zero => 1 | .a => 3 | .b => 5 | .c => 9 | .d => 17 | .i => 33
  | .e => 79 | .f => 147 | .g => 275 | .h => 541 | .j => 1057 | .one => 4095
instance instFintype : Fintype Fig6Poset where
  elems := ⟨([.zero, .a, .b, .c, .d, .i, .e, .f, .g, .h, .j, .one] : List Fig6Poset), by decide⟩
  complete x := by cases x <;> decide
instance instPartialOrder : PartialOrder Fig6Poset :=
  partialOrderOfBitmask toNat upperMask toNat_injective (by decide) (by decide) (by decide)
instance instDecidableLE : DecidableLE Fig6Poset :=
  fun x y ↦ inferInstanceAs (Decidable ((upperMask x).testBit (toNat y) = true))
instance instDecidableLT : DecidableLT Fig6Poset :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))
instance instBoundedOrder : BoundedOrder Fig6Poset :=
  boundedOrderOfBitmask .zero .one (by decide) (by decide)
instance instNontrivial : Nontrivial Fig6Poset := ⟨⟨.zero, .one, by decide⟩⟩
theorem le_iff_upperMask {x y : Fig6Poset} :
    x ≤ y ↔ (upperMask x).testBit (toNat y) = true := Iff.rfl
theorem le_iff_lowerMask {x y : Fig6Poset} :
    x ≤ y ↔ (lowerMask y).testBit (toNat x) = true := by revert x y; decide
theorem isCompl_iff_masks_fig6 (x y : Fig6Poset) :
    IsCompl x y ↔
      lowerMask x &&& lowerMask y = lowerMask ⊥ ∧ upperMask x &&& upperMask y = upperMask ⊤ :=
  isCompl_iff_masks toNat lowerMask upperMask 12 (fun _ _ ↦ le_iff_lowerMask)
    (fun _ _ ↦ le_iff_upperMask) (by decide) (by decide) (fun k hk ↦ ⟨ofNat k, toNat_ofNat hk⟩)
    x y
end Fig6Poset

theorem fig6Poset_isComplemented : IsComplementedPoset Fig6Poset :=
  isComplementedPoset_of_masks Fig6Poset.toNat Fig6Poset.lowerMask Fig6Poset.upperMask
    (fun _ _ ↦ Fig6Poset.le_iff_lowerMask) (fun _ _ ↦ Fig6Poset.le_iff_upperMask) (by decide)

/-- `Fig6Poset` is not distributive, witnessed by the triple `(a, b, c)`. -/
theorem fig6Poset_not_isDistributivePoset : ¬ IsDistributivePoset Fig6Poset := by
  intro hdist; have heq := (isDistributivePoset_iff_d1 Fig6Poset).mp hdist .a .b .c
  have hc_lhs : Fig6Poset.c ∈ lowerCone (upperCone {Fig6Poset.a, Fig6Poset.b} ∪ {Fig6Poset.c}) := by
    simp only [mem_lowerCone_iff, Set.mem_union, mem_upperCone_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rintro u (hu | rfl)
    · exact (by decide : ∀ z : Fig6Poset, .a ≤ z → .b ≤ z → .c ≤ z)
        u (hu _ (Or.inl rfl)) (hu _ (Or.inr rfl))
    · exact le_rfl
  rw [heq, mem_lowerCone_iff] at hc_lhs
  have ha_mem : Fig6Poset.a ∈ upperCone (lowerCone {Fig6Poset.a, Fig6Poset.c} ∪
      lowerCone {Fig6Poset.b, Fig6Poset.c}) := by
    simp only [mem_upperCone_iff, Set.mem_union, mem_lowerCone_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rintro z (hz | hz)
    · exact hz _ (Or.inl rfl)
    · exact (by decide : ∀ w : Fig6Poset, w ≤ .b → w ≤ .c → w ≤ .a)
        z (hz _ (Or.inl rfl)) (hz _ (Or.inr rfl))
  exact absurd (hc_lhs Fig6Poset.a ha_mem) (by decide)

theorem fig6Poset_containsBoundedSublatticeN5 : ContainsBoundedSublatticeN5 Fig6Poset :=
  exists_n5_of_not_isAntichain (b := Fig6Poset.i) (c := Fig6Poset.a) (d := Fig6Poset.e)
    (by rw [Fig6Poset.isCompl_iff_masks_fig6]; decide)
    (by rw [Fig6Poset.isCompl_iff_masks_fig6]; decide) (by decide) (by decide)

theorem fig6Poset_complElem_b :
    complElem Fig6Poset.b = {Fig6Poset.f, Fig6Poset.g, Fig6Poset.i, Fig6Poset.j} := by
  ext y; rw [mem_complElem_iff, Fig6Poset.isCompl_iff_masks_fig6]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert y; decide

theorem fig6Poset_not_isAntichain_complElem_b :
    ¬ IsAntichain (· ≤ ·) (complElem Fig6Poset.b) := by
  intro hanti
  have hi : Fig6Poset.i ∈ complElem Fig6Poset.b := by simp [fig6Poset_complElem_b]
  have hj : Fig6Poset.j ∈ complElem Fig6Poset.b := by simp [fig6Poset_complElem_b]
  exact hanti hi hj (show Fig6Poset.i ≠ Fig6Poset.j from by decide)
    (show Fig6Poset.i ≤ Fig6Poset.j from by decide)

/-- In a finite bounded poset where $x \mapsto (x^+)^+$ is injective, if $(a^+)^+ \ne \{a\}$, then
there exists $b \in (a^+)^+$ with $(b^+)^+ = \{b\}$. -/
theorem exists_mem_complSet_complElem_eq_singleton_of_injective {P : Type*}
    [PartialOrder P] [BoundedOrder P] [Finite P]
    (hinj : Function.Injective (fun x : P ↦ complSet (complElem x)))
    (a : P) (ha : complSet (complElem a) ≠ {a}) :
    ∃ b ∈ complSet (complElem a), complSet (complElem b) = {b} := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  have hsub : ∀ {u v : P}, v ∈ complSet (complElem u) →
      complSet (complElem v) ⊆ complSet (complElem u) := fun hv ↦ by
    simpa only [← complElem_def, complSet_complSet_complElem] using
      complSet_anti (complSet_anti (Set.singleton_subset_iff.mpr hv))
  have hrec : ∀ n : ℕ, ∀ x : P, (complSet (complElem x)).toFinset.card = n →
      ∃ b ∈ complSet (complElem x), complSet (complElem b) = {b} := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx; by_cases heq : complSet (complElem x) = {x}
      · exact ⟨x, mem_complSet_complElem x, heq⟩
      · obtain ⟨y, hy, hyne⟩ : ∃ y ∈ complSet (complElem x), y ≠ x := by
          by_contra! h
          exact heq (Set.eq_singleton_iff_unique_mem.mpr ⟨mem_complSet_complElem x, h⟩)
        have hlt : (complSet (complElem y)).toFinset.card < n := hx ▸ Finset.card_lt_card
          (Set.toFinset_ssubset_toFinset.mpr
            ⟨hsub hy, fun hxy ↦ hyne (hinj (Set.Subset.antisymm (hsub hy) hxy))⟩)
        obtain ⟨b, hb, hbeq⟩ := ih _ hlt y rfl; exact ⟨b, hsub hy hb, hbeq⟩
  obtain ⟨y, hy, _⟩ : ∃ y ∈ complSet (complElem a), y ≠ a := by
    by_contra! h; exact ha (Set.eq_singleton_iff_unique_mem.mpr ⟨mem_complSet_complElem a, h⟩)
  obtain ⟨b, hb, hbeq⟩ := hrec _ y rfl; exact ⟨b, hsub hy hb, hbeq⟩

end ExamplesAndProp35

end Papers.arxiv_2510_24586
