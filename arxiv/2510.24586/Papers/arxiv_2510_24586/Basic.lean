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

public import PaperLib.Order.Lattice.OrthomodularPoset.Basic
public import PaperLib.Order.Lattice.OrthomodularPoset.Saturated
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.TFAE

/-!
# Basic Concepts on Complemented Posets

Section 2 of Michal Botur, Ivan Chajda, and Helmut Länger, *Operators on complemented posets*
(`arXiv:2510.24586`): cones, subset comparisons, down- and up-closures, extremal sets, four-way
distributivity on `IsDistributivePoset`, bounded and Boolean posets, uniqueness and
orthocomplementation of complements, a finite bitmask poset toolkit, and the 14-element uniquely
complemented non-distributive poset `Fig1Poset`.

## Main declarations

- `lowerCone`, `upperCone`, `setLe`, `setLe₁`, `setLe₂`, `downClosureSet`, `upClosureSet`,
  `maxSet`, `minSet`: cones, subset comparisons, closures, and extremal sets.
- `IsDistributivePoset`, `distributivePoset_tfae`: distributive posets and four-way equivalence
  of the four distributivity laws.
- `IsComplementedPoset`, `IsBooleanPoset`, `IsUniqueComplemented`, `IsOrthocomplementation`,
  `unique_isCompl_of_isDistributivePoset`, `isUniqueComplemented_of_isDistributivePoset`,
  `booleanPoset_compl_isOrthocomplementation`: complementation in bounded and distributive posets.
- `partialOrderOfBitmask`, `boundedOrderOfBitmask`, `isCompl_of_masks`, `isCompl_iff_masks`,
  `isComplementedPoset_of_masks`: finite bitmask order and complementation toolkit.
- `Fig1Poset`, `fig1Poset_isComplemented`, `fig1Poset_isUniqueComplemented`,
  `fig1Poset_not_isDistributivePoset`, `fig1Poset_not_isBooleanPoset`,
  `fig1Poset_niederle_not_exists`: 14-element uniquely complemented non-Boolean poset.

## Source correspondence

- `Bot_Cha_Lae_Operators_on_complemented_posets.tex`
  (`arXiv:2510.24586`, Section 2, lines 85–236):
  - Lines 89–125, 135: `lowerCone`, `upperCone`, `setLe`, `setLe₁`, `setLe₂`, `downClosureSet`,
    `upClosureSet`, `maxSet`, `minSet`, closure laws, and quasiorder properties.
  - Lines 126–132: `isDistributivePoset_iff_d1`, `isDistributivePoset_iff_d2`,
    `isDistributivePoset_iff_d3`, `isDistributivePoset_iff_d4`, `distributivePoset_tfae`.
  - Lines 133–153 (`\label{prop2}`): `isCompl_iff_isGLB_and_isLUB`,
    `isCompl_iff_lowerCone_and_upperCone`, `IsComplementedPoset`, `IsBooleanPoset`,
    `IsUniqueComplemented`, `IsOrthocomplementation`, `unique_isCompl_of_isDistributivePoset`,
    `isUniqueComplemented_of_isDistributivePoset`, `booleanPoset_compl_isOrthocomplementation`.
  - Lines 157–236 (`\label{ex1}`, Fig. 1): `Fig1Poset`, `fig1Poset_isComplemented`,
    `fig1Poset_isUniqueComplemented`, `fig1Poset_witness_lhs`, `fig1Poset_witness_rhs`,
    `fig1Poset_not_isDistributivePoset`, `fig1Poset_not_isBooleanPoset`,
    `fig1Poset_lowerCone_a_a'`, `fig1Poset_lowerCone_a_f'`, `fig1Poset_niederle_not_exists`.
-/

@[expose] public section

namespace Papers.arxiv_2510_24586

/-! ### Cones, subset comparisons, closures, and extremal sets -/

section ConeAndComparisonLE

variable {P : Type*} [LE P]

/-- The lower cone $L(A) = \{x \in P \mid x \le A\}$ of a subset `A : Set P`. -/
def lowerCone (A : Set P) : Set P := lowerBounds A
theorem lowerCone_def (A : Set P) : lowerCone A = lowerBounds A := rfl
@[simp, grind =] lemma mem_lowerCone_iff {A : Set P} {x : P} :
    x ∈ lowerCone A ↔ ∀ y ∈ A, x ≤ y := Iff.rfl

/-- The upper cone $U(A) = \{x \in P \mid A \le x\}$ of a subset `A : Set P`. -/
def upperCone (A : Set P) : Set P := upperBounds A
theorem upperCone_def (A : Set P) : upperCone A = upperBounds A := rfl
@[simp, grind =] lemma mem_upperCone_iff {A : Set P} {x : P} :
    x ∈ upperCone A ↔ ∀ y ∈ A, y ≤ x := Iff.rfl

/-- Strong subset comparison $A \le B$: every element of `A` lies below every element of `B`. -/
def setLe (A B : Set P) : Prop := ∀ ⦃x : P⦄, x ∈ A → ∀ ⦃y : P⦄, y ∈ B → x ≤ y
theorem setLe_def (A B : Set P) : setLe A B = (∀ x ∈ A, ∀ y ∈ B, x ≤ y) := rfl
@[simp, grind =] lemma setLe_iff {A B : Set P} :
    setLe A B ↔ ∀ x ∈ A, ∀ y ∈ B, x ≤ y := Iff.rfl

/-- Cofinal subset comparison $A \le_1 B$: every element of `A` lies below some element of `B`. -/
def setLe₁ (A B : Set P) : Prop := ∀ ⦃x : P⦄, x ∈ A → ∃ y ∈ B, x ≤ y
theorem setLe₁_def (A B : Set P) : setLe₁ A B = (∀ x ∈ A, ∃ y ∈ B, x ≤ y) := rfl
@[simp, grind =] lemma setLe₁_iff {A B : Set P} :
    setLe₁ A B ↔ ∀ x ∈ A, ∃ y ∈ B, x ≤ y := Iff.rfl

/-- Coinitial subset comparison $A \le_2 B$: every element of `B` lies above some element of `A`. -/
def setLe₂ (A B : Set P) : Prop := ∀ ⦃y : P⦄, y ∈ B → ∃ x ∈ A, x ≤ y
theorem setLe₂_def (A B : Set P) : setLe₂ A B = (∀ y ∈ B, ∃ x ∈ A, x ≤ y) := rfl
@[simp, grind =] lemma setLe₂_iff {A B : Set P} :
    setLe₂ A B ↔ ∀ y ∈ B, ∃ x ∈ A, x ≤ y := Iff.rfl

/-- Galois correspondence between `upperCone` and `lowerCone`: $A \subseteq L(B)$ iff
$B \subseteq U(A)$. -/
theorem subset_lowerCone_iff {A B : Set P} : A ⊆ lowerCone B ↔ B ⊆ upperCone A :=
  ⟨fun h _ hb _ ha ↦ h ha hb, fun h _ ha _ hb ↦ h hb ha⟩

/-- Galois closure identity $U(L(U(A))) = U(A)$. -/
theorem upperCone_lowerCone_upperCone (A : Set P) :
    upperCone (lowerCone (upperCone A)) = upperCone A := by
  ext x
  exact ⟨fun hx _ hy ↦ hx (fun _ hu ↦ hu hy), fun hx _ hl ↦ hl hx⟩

/-- Galois closure identity $L(U(L(A))) = L(A)$. -/
theorem lowerCone_upperCone_lowerCone (A : Set P) :
    lowerCone (upperCone (lowerCone A)) = lowerCone A := by
  ext x
  exact ⟨fun hx _ hy ↦ hx (fun _ hl ↦ hl hy), fun hx _ hu ↦ hu hx⟩

end ConeAndComparisonLE

section ClosureAndQuasiorder

variable {P : Type*} [Preorder P]

/-- The smallest down set $A^\downarrow = \bigcup_{x \in A} \downarrow x$ containing `A`. -/
def downClosureSet (A : Set P) : Set P := (lowerClosure A : Set P)
theorem downClosureSet_def (A : Set P) : downClosureSet A = (lowerClosure A : Set P) := rfl
@[simp, grind =] lemma mem_downClosureSet_iff {A : Set P} {x : P} :
    x ∈ downClosureSet A ↔ ∃ y ∈ A, x ≤ y := Iff.rfl

/-- The smallest upset $A^\uparrow = \bigcup_{x \in A} \uparrow x$ containing `A`. -/
def upClosureSet (A : Set P) : Set P := (upperClosure A : Set P)
theorem upClosureSet_def (A : Set P) : upClosureSet A = (upperClosure A : Set P) := rfl
@[simp, grind =] lemma mem_upClosureSet_iff {A : Set P} {x : P} :
    x ∈ upClosureSet A ↔ ∃ y ∈ A, y ≤ x := Iff.rfl

/-- Extensivity of `downClosureSet`: $A \subseteq A^\downarrow$. -/
theorem subset_downClosureSet (A : Set P) : A ⊆ downClosureSet A := subset_lowerClosure
/-- Monotonicity of `downClosureSet`: $A \subseteq B$ implies $A^\downarrow \subseteq B^\downarrow$.
-/
theorem downClosureSet_mono {A B : Set P} (h : A ⊆ B) : downClosureSet A ⊆ downClosureSet B :=
  lowerClosure_mono h
/-- Idempotence of `downClosureSet`: $(A^\downarrow)^\downarrow = A^\downarrow$. -/
@[simp, grind =]
theorem downClosureSet_idem (A : Set P) : downClosureSet (downClosureSet A) = downClosureSet A :=
  (lowerClosure A).lower.lowerClosure

/-- Extensivity of `upClosureSet`: $A \subseteq A^\uparrow$. -/
theorem subset_upClosureSet (A : Set P) : A ⊆ upClosureSet A := subset_upperClosure
/-- Monotonicity of `upClosureSet`: $A \subseteq B$ implies $A^\uparrow \subseteq B^\uparrow$. -/
theorem upClosureSet_mono {A B : Set P} (h : A ⊆ B) : upClosureSet A ⊆ upClosureSet B :=
  fun _ ⟨y, hy, hyx⟩ ↦ ⟨y, h hy, hyx⟩
/-- Idempotence of `upClosureSet`: $(A^\uparrow)^\uparrow = A^\uparrow$. -/
@[simp, grind =]
theorem upClosureSet_idem (A : Set P) : upClosureSet (upClosureSet A) = upClosureSet A :=
  (upperClosure A).upper.upperClosure

/-- Characterization of $A \le_1 B$ as $A \subseteq B^\downarrow$. -/
theorem setLe₁_iff_subset_downClosureSet (A B : Set P) :
    setLe₁ A B ↔ A ⊆ downClosureSet B := Iff.rfl

/-- Characterization of $A \le_1 B$ as $A^\downarrow \subseteq B^\downarrow$. -/
theorem setLe₁_iff_downClosureSet_subset (A B : Set P) :
    setLe₁ A B ↔ downClosureSet A ⊆ downClosureSet B :=
  ⟨fun h _ ⟨_, hy, hxy⟩ ↦ let ⟨z, hz, hyz⟩ := h hy; ⟨z, hz, hxy.trans hyz⟩,
    fun h _ hx ↦ h (subset_downClosureSet A hx)⟩

/-- Characterization of $A \le_2 B$ as $B \subseteq A^\uparrow$. -/
theorem setLe₂_iff_subset_upClosureSet (A B : Set P) :
    setLe₂ A B ↔ B ⊆ upClosureSet A := Iff.rfl

/-- Characterization of $A \le_2 B$ as $B^\uparrow \subseteq A^\uparrow$. -/
theorem setLe₂_iff_upClosureSet_subset (A B : Set P) :
    setLe₂ A B ↔ upClosureSet B ⊆ upClosureSet A :=
  ⟨fun h _ ⟨_, hy, hyx⟩ ↦ let ⟨z, hz, hzy⟩ := h hy; ⟨z, hz, hzy.trans hyx⟩,
    fun h _ hy ↦ h (subset_upClosureSet B hy)⟩

/-- Reflexivity of `setLe₁`: $A \le_1 A$. -/
@[refl] theorem setLe₁_refl (A : Set P) : setLe₁ A A := fun x hx ↦ ⟨x, hx, le_rfl⟩
/-- Transitivity of `setLe₁`: $A \le_1 B$ and $B \le_1 C$ imply $A \le_1 C$. -/
theorem setLe₁_trans {A B C : Set P} (hAB : setLe₁ A B) (hBC : setLe₁ B C) : setLe₁ A C :=
  fun _ hx ↦ let ⟨_, hy, hxy⟩ := hAB hx; let ⟨z, hz, hyz⟩ := hBC hy; ⟨z, hz, hxy.trans hyz⟩
/-- Reflexivity of `setLe₂`: $A \le_2 A$. -/
@[refl] theorem setLe₂_refl (A : Set P) : setLe₂ A A := fun y hy ↦ ⟨y, hy, le_rfl⟩
/-- Transitivity of `setLe₂`: $A \le_2 B$ and $B \le_2 C$ imply $A \le_2 C$. -/
theorem setLe₂_trans {A B C : Set P} (hAB : setLe₂ A B) (hBC : setLe₂ B C) : setLe₂ A C :=
  fun _ hz ↦ let ⟨_, hy, hyz⟩ := hBC hz; let ⟨x, hx, hxy⟩ := hAB hy; ⟨x, hx, hxy.trans hyz⟩

end ClosureAndQuasiorder

section ExtremalSets

variable {P : Type*} [PartialOrder P]

/-- The set $\mathrm{Max}\,A$ of maximal elements of `A : Set P`. -/
def maxSet (A : Set P) : Set P := {x ∈ A | ∀ y ∈ A, x ≤ y → y = x}
theorem maxSet_def (A : Set P) : maxSet A = {x ∈ A | ∀ y ∈ A, x ≤ y → y = x} := rfl
@[simp, grind =] lemma mem_maxSet_iff {A : Set P} {x : P} :
    x ∈ maxSet A ↔ x ∈ A ∧ ∀ y ∈ A, x ≤ y → y = x := Iff.rfl

/-- The set $\mathrm{Min}\,A$ of minimal elements of `A : Set P`. -/
def minSet (A : Set P) : Set P := {x ∈ A | ∀ y ∈ A, y ≤ x → y = x}
theorem minSet_def (A : Set P) : minSet A = {x ∈ A | ∀ y ∈ A, y ≤ x → y = x} := rfl
@[simp, grind =] lemma mem_minSet_iff {A : Set P} {x : P} :
    x ∈ minSet A ↔ x ∈ A ∧ ∀ y ∈ A, y ≤ x → y = x := Iff.rfl

end ExtremalSets

/-! ### Distributive posets: four-way equivalence -/

/-- A partial order `P` is *distributive* if
$L(U(x, y) \cup \{z\}) = LU(L(x, z) \cup L(y, z))$ for all $x, y, z \in P$. -/
class IsDistributivePoset (P : Type*) [PartialOrder P] : Prop where
  /-- Lower-cone distributivity identity. -/
  lowerCone_upperCone_union_singleton :
    ∀ x y z : P,
      lowerCone (upperCone {x, y} ∪ {z}) =
        lowerCone (upperCone (lowerCone {x, z} ∪ lowerCone {y, z}))

section DistributivePosets

variable (P : Type*) [PartialOrder P]

/-- First distributivity condition characterizing `IsDistributivePoset`:
$L(U(x, y) \cup \{z\}) = LU(L(x, z) \cup L(y, z))$. -/
theorem isDistributivePoset_iff_d1 :
    IsDistributivePoset P ↔
      ∀ x y z : P,
        lowerCone (upperCone {x, y} ∪ {z}) =
          lowerCone (upperCone (lowerCone {x, z} ∪ lowerCone {y, z})) :=
  ⟨fun h ↦ h.lowerCone_upperCone_union_singleton, fun h ↦ ⟨h⟩⟩

/-- Second distributivity condition characterizing `IsDistributivePoset`:
$UL(U(x, y) \cup \{z\}) = U(L(x, z) \cup L(y, z))$. -/
theorem isDistributivePoset_iff_d2 :
    IsDistributivePoset P ↔
      ∀ x y z : P,
        upperCone (lowerCone (upperCone {x, y} ∪ {z})) =
          upperCone (lowerCone {x, z} ∪ lowerCone {y, z}) := by
  rw [isDistributivePoset_iff_d1]
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · have hu := congrArg upperCone (h x y z)
    simpa only [upperCone_lowerCone_upperCone] using hu
  · have hl := congrArg lowerCone (h x y z)
    simpa only [lowerCone_upperCone_lowerCone] using hl

private lemma d1_imp_d3 {Q : Type*} [PartialOrder Q]
    (h : ∀ x y z : Q,
      lowerCone (upperCone {x, y} ∪ {z}) =
        lowerCone (upperCone (lowerCone {x, z} ∪ lowerCone {y, z}))) :
    ∀ a b c : Q,
      upperCone (lowerCone {a, b} ∪ {c}) =
        upperCone (lowerCone (upperCone {a, c} ∪ upperCone {b, c})) := by
  intro a b c
  apply Set.Subset.antisymm
  · intro u hu t ht
    have huc : c ≤ u := hu (Or.inr (Set.mem_singleton c))
    have hulab : ∀ v ∈ lowerCone {a, b}, v ≤ u := fun v hv ↦ hu (Or.inl hv)
    have hta : t ∈ lowerCone (upperCone {a, c} ∪ {t}) := by
      rintro v (hv | rfl)
      · exact ht (Or.inl hv)
      · exact le_rfl
    rw [h a c t] at hta
    refine hta ?_
    rintro w (hw | hw)
    · have hwa : w ≤ a := hw (Set.mem_insert a {t})
      have hwt : w ≤ t := hw (Set.mem_insert_of_mem a rfl)
      have hwbca : w ∈ lowerCone (upperCone {b, c} ∪ {a}) := by
        rintro v (hv | rfl)
        · exact hwt.trans (ht (Or.inr hv))
        · exact hwa
      rw [h b c a] at hwbca
      refine hwbca ?_
      rintro v (hv | hv)
      · rw [Set.pair_comm] at hv
        exact hulab v hv
      · exact (hv (Set.mem_insert c {a})).trans huc
    · exact (hw (Set.mem_insert c {t})).trans huc
  · intro u hu w hw
    refine hu ?_
    rcases hw with hw | rfl
    · rintro v (hv | hv)
      · exact (hw (Set.mem_insert a {b})).trans (hv (Set.mem_insert a {c}))
      · exact (hw (Set.mem_insert_of_mem a rfl)).trans (hv (Set.mem_insert b {c}))
    · rintro v (hv | hv)
      · exact hv (Set.mem_insert_of_mem a rfl)
      · exact hv (Set.mem_insert_of_mem b rfl)

private lemma d3_imp_d1 {Q : Type*} [PartialOrder Q]
    (h : ∀ a b c : Q,
      upperCone (lowerCone {a, b} ∪ {c}) =
        upperCone (lowerCone (upperCone {a, c} ∪ upperCone {b, c}))) :
    ∀ a b c : Q,
      lowerCone (upperCone {a, b} ∪ {c}) =
        lowerCone (upperCone (lowerCone {a, c} ∪ lowerCone {b, c})) := by
  intro a b c
  apply Set.Subset.antisymm
  · intro u hu t ht
    have hcu : u ≤ c := hu (Or.inr (Set.mem_singleton c))
    have huuab : ∀ v ∈ upperCone {a, b}, u ≤ v := fun v hv ↦ hu (Or.inl hv)
    have hta : t ∈ upperCone (lowerCone {a, c} ∪ {t}) := by
      rintro v (hv | rfl)
      · exact ht (Or.inl hv)
      · exact le_rfl
    rw [h a c t] at hta
    refine hta ?_
    rintro w (hw | hw)
    · have haw : a ≤ w := hw (Set.mem_insert a {t})
      have htw : t ≤ w := hw (Set.mem_insert_of_mem a rfl)
      have hwbca : w ∈ upperCone (lowerCone {b, c} ∪ {a}) := by
        rintro v (hv | rfl)
        · exact (ht (Or.inr hv)).trans htw
        · exact haw
      rw [h b c a] at hwbca
      refine hwbca ?_
      rintro v (hv | hv)
      · rw [Set.pair_comm] at hv
        exact huuab v hv
      · exact hcu.trans (hv (Set.mem_insert c {a}))
    · exact hcu.trans (hw (Set.mem_insert c {t}))
  · intro u hu w hw
    refine hu ?_
    rcases hw with hw | rfl
    · rintro v (hv | hv)
      · exact (hv (Set.mem_insert a {c})).trans (hw (Set.mem_insert a {b}))
      · exact (hv (Set.mem_insert b {c})).trans (hw (Set.mem_insert_of_mem a rfl))
    · rintro v (hv | hv)
      · exact hv (Set.mem_insert_of_mem a rfl)
      · exact hv (Set.mem_insert_of_mem b rfl)

/-- Third distributivity condition characterizing `IsDistributivePoset`:
$U(L(x, y) \cup \{z\}) = UL(U(x, z) \cup U(y, z))$. -/
theorem isDistributivePoset_iff_d3 :
    IsDistributivePoset P ↔
      ∀ x y z : P,
        upperCone (lowerCone {x, y} ∪ {z}) =
          upperCone (lowerCone (upperCone {x, z} ∪ upperCone {y, z})) :=
  (isDistributivePoset_iff_d1 P).trans ⟨d1_imp_d3, d3_imp_d1⟩

/-- Fourth distributivity condition characterizing `IsDistributivePoset`:
$LU(L(x, y) \cup \{z\}) = L(U(x, z) \cup U(y, z))$. -/
theorem isDistributivePoset_iff_d4 :
    IsDistributivePoset P ↔
      ∀ x y z : P,
        lowerCone (upperCone (lowerCone {x, y} ∪ {z})) =
          lowerCone (upperCone {x, z} ∪ upperCone {y, z}) := by
  rw [isDistributivePoset_iff_d3]
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · have hl := congrArg lowerCone (h x y z)
    simpa only [lowerCone_upperCone_lowerCone] using hl
  · have hu := congrArg upperCone (h x y z)
    simpa only [upperCone_lowerCone_upperCone] using hu

/-- Four-way equivalence of the four cone-distributivity identities on a partial order `P`. -/
theorem distributivePoset_tfae :
    List.TFAE
      [ ∀ x y z : P,
          lowerCone (upperCone {x, y} ∪ {z}) =
            lowerCone (upperCone (lowerCone {x, z} ∪ lowerCone {y, z})),
        ∀ x y z : P,
          upperCone (lowerCone (upperCone {x, y} ∪ {z})) =
            upperCone (lowerCone {x, z} ∪ lowerCone {y, z}),
        ∀ x y z : P,
          upperCone (lowerCone {x, y} ∪ {z}) =
            upperCone (lowerCone (upperCone {x, z} ∪ upperCone {y, z})),
        ∀ x y z : P,
          lowerCone (upperCone (lowerCone {x, y} ∪ {z})) =
            lowerCone (upperCone {x, z} ∪ upperCone {y, z}) ] := by
  tfae_have 1 ↔ 2 := (isDistributivePoset_iff_d1 P).symm.trans (isDistributivePoset_iff_d2 P)
  tfae_have 2 ↔ 3 := (isDistributivePoset_iff_d2 P).symm.trans (isDistributivePoset_iff_d3 P)
  tfae_have 3 ↔ 4 := (isDistributivePoset_iff_d3 P).symm.trans (isDistributivePoset_iff_d4 P)
  tfae_finish

end DistributivePosets

/-! ### Bounded posets, complements, and Boolean posets -/

section BoundedAndBooleanPosets

section ComplBridges

variable {P : Type*} [PartialOrder P] [BoundedOrder P]

/-- A pair `(a, b)` satisfies `lowerCone {a, b} = {⊥}` iff `a` and `b` are disjoint. -/
theorem lowerCone_pair_eq_singleton_bot_iff (a b : P) :
    lowerCone {a, b} = {⊥} ↔ Disjoint a b := by
  refine ⟨fun h z hza hzb ↦ ?_, fun h ↦ ?_⟩
  · have hz : z ∈ lowerCone {a, b} := by
      simp only [mem_lowerCone_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      exact ⟨hza, hzb⟩
    rw [h, Set.mem_singleton_iff] at hz
    exact hz.le
  · ext z
    simp only [mem_lowerCone_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun ⟨hza, hzb⟩ ↦ le_bot_iff.mp (h hza hzb), fun hz ↦ hz ▸ ⟨bot_le, bot_le⟩⟩

/-- A pair `(a, b)` satisfies `upperCone {a, b} = {⊤}` iff `a` and `b` are codisjoint. -/
theorem upperCone_pair_eq_singleton_top_iff (a b : P) :
    upperCone {a, b} = {⊤} ↔ Codisjoint a b := by
  refine ⟨fun h z haz hbz ↦ ?_, fun h ↦ ?_⟩
  · have hz : z ∈ upperCone {a, b} := by
      simp only [mem_upperCone_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      exact ⟨haz, hbz⟩
    rw [h, Set.mem_singleton_iff] at hz
    exact hz.ge
  · ext z
    simp only [mem_upperCone_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun ⟨haz, hbz⟩ ↦ top_le_iff.mp (h haz hbz), fun hz ↦ hz ▸ ⟨le_top, le_top⟩⟩

/-- Characterization of `IsCompl a b` via `IsGLB {a, b} ⊥ ∧ IsLUB {a, b} ⊤`. -/
theorem isCompl_iff_isGLB_and_isLUB (a b : P) :
    IsCompl a b ↔ IsGLB {a, b} ⊥ ∧ IsLUB {a, b} ⊤ := by
  rw [isCompl_iff]
  refine ⟨fun ⟨hd, hc⟩ ↦ ⟨⟨bot_mem_lowerBounds _, fun z hz ↦ ?_⟩,
      ⟨top_mem_upperBounds _, fun z hz ↦ ?_⟩⟩,
    fun ⟨⟨_, hglb⟩, ⟨_, hlub⟩⟩ ↦ ⟨fun z hza hzb ↦ ?_, fun z haz hbz ↦ ?_⟩⟩
  · exact hd (hz (Set.mem_insert a {b})) (hz (Set.mem_insert_of_mem a rfl))
  · exact hc (hz (Set.mem_insert a {b})) (hz (Set.mem_insert_of_mem a rfl))
  · refine hglb ?_; rintro w (rfl | rfl) <;> assumption
  · refine hlub ?_; rintro w (rfl | rfl) <;> assumption

/-- Characterization of `IsCompl a b` via `lowerCone {a, b} = {⊥} ∧ upperCone {a, b} = {⊤}`. -/
theorem isCompl_iff_lowerCone_and_upperCone (a b : P) :
    IsCompl a b ↔ lowerCone {a, b} = {⊥} ∧ upperCone {a, b} = {⊤} := by
  rw [isCompl_iff, lowerCone_pair_eq_singleton_bot_iff, upperCone_pair_eq_singleton_top_iff]

private lemma union_singleton_bot_of_lowerCone (s : Set P) :
    lowerCone s ∪ {(⊥ : P)} = lowerCone s :=
  Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr (bot_mem_lowerBounds s))

private lemma lowerCone_union_singleton_top (s : Set P) :
    lowerCone ({(⊤ : P)} ∪ s) = lowerCone s := by
  ext z
  simp only [mem_lowerCone_iff, Set.mem_union, Set.mem_singleton_iff, forall_eq_or_imp,
    le_top, true_and]

end ComplBridges

/-- A bounded poset is *complemented* if every element admits at least one complement. -/
class IsComplementedPoset (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop where
  /-- Every element of `P` has at least one complement. -/
  exists_isCompl : ∀ x : P, ∃ y : P, IsCompl x y

section PosetComplementationDefs

variable (P : Type*) [PartialOrder P] [BoundedOrder P]

/-- Definitional unfolding of `IsComplementedPoset`. -/
theorem isComplementedPoset_def :
    IsComplementedPoset P ↔ ∀ x : P, ∃ y : P, IsCompl x y :=
  ⟨fun h ↦ h.exists_isCompl, fun h ↦ ⟨h⟩⟩
@[simp, grind =] lemma isComplementedPoset_iff :
    IsComplementedPoset P ↔ ∀ x : P, ∃ y : P, IsCompl x y := isComplementedPoset_def P

/-- Every complemented lattice forms a complemented poset. -/
instance (priority := 100) instIsComplementedPosetOfComplementedLattice {L : Type*} [Lattice L]
    [BoundedOrder L] [ComplementedLattice L] : IsComplementedPoset L where
  exists_isCompl := ComplementedLattice.exists_isCompl

/-- A *Boolean poset* is a distributive complemented poset. -/
def IsBooleanPoset : Prop := IsDistributivePoset P ∧ IsComplementedPoset P
theorem isBooleanPoset_def :
    IsBooleanPoset P = (IsDistributivePoset P ∧ IsComplementedPoset P) := rfl
@[simp, grind =] lemma isBooleanPoset_iff :
    IsBooleanPoset P ↔ IsDistributivePoset P ∧ IsComplementedPoset P := Iff.rfl

/-- A bounded poset is *uniquely complemented* if every element has at most one complement. -/
def IsUniqueComplemented : Prop := ∀ x y z : P, IsCompl x y → IsCompl x z → y = z
theorem isUniqueComplemented_def :
    IsUniqueComplemented P = (∀ x y z : P, IsCompl x y → IsCompl x z → y = z) := rfl
@[simp, grind =] lemma isUniqueComplemented_iff :
    IsUniqueComplemented P ↔ ∀ x y z : P, IsCompl x y → IsCompl x z → y = z := Iff.rfl

variable {P}

/-- An *orthocomplementation* on a bounded poset `P` is an antitone involutive complementation
`f : P → P`. -/
def IsOrthocomplementation (f : P → P) : Prop :=
  Function.Involutive f ∧ Antitone f ∧ ∀ x : P, IsCompl x (f x)
theorem isOrthocomplementation_def (f : P → P) :
    IsOrthocomplementation f = (Function.Involutive f ∧ Antitone f ∧ ∀ x : P, IsCompl x (f x)) :=
  rfl
@[simp, grind =] lemma isOrthocomplementation_iff (f : P → P) :
    IsOrthocomplementation f ↔ Function.Involutive f ∧ Antitone f ∧ ∀ x : P, IsCompl x (f x) :=
  Iff.rfl

end PosetComplementationDefs

section DistributiveComplements

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [IsDistributivePoset P]

/-- Uniqueness of complements in a bounded distributive poset. -/
theorem unique_isCompl_of_isDistributivePoset {a b c : P}
    (hab : IsCompl a b) (hac : IsCompl a c) : b = c := by
  have hcb_bot : lowerCone {a, b} = {⊥} := (isCompl_iff_lowerCone_and_upperCone a b).mp hab |>.1
  have hac_bot : lowerCone {a, c} = {⊥} := (isCompl_iff_lowerCone_and_upperCone a c).mp hac |>.1
  have hca_top : upperCone {c, a} = {⊤} :=
    (isCompl_iff_lowerCone_and_upperCone c a).mp hac.symm |>.2
  have hba_top : upperCone {b, a} = {⊤} :=
    (isCompl_iff_lowerCone_and_upperCone b a).mp hab.symm |>.2
  have hL : lowerCone {b} = lowerCone {c} := by
    calc lowerCone {b}
      _ = lowerCone ({⊤} ∪ {b}) := (lowerCone_union_singleton_top {b}).symm
      _ = lowerCone (upperCone {c, a} ∪ {b}) := by rw [hca_top]
      _ = lowerCone (upperCone (lowerCone {c, b} ∪ lowerCone {a, b})) :=
          IsDistributivePoset.lowerCone_upperCone_union_singleton c a b
      _ = lowerCone (upperCone (lowerCone {c, b})) := by
          rw [hcb_bot, union_singleton_bot_of_lowerCone]
      _ = lowerCone (upperCone (lowerCone {b, c})) := by rw [Set.pair_comm c b]
      _ = lowerCone (upperCone (lowerCone {b, c} ∪ lowerCone {a, c})) := by
          rw [hac_bot, union_singleton_bot_of_lowerCone]
      _ = lowerCone (upperCone {b, a} ∪ {c}) :=
          (IsDistributivePoset.lowerCone_upperCone_union_singleton b a c).symm
      _ = lowerCone ({⊤} ∪ {c}) := by rw [hba_top]
      _ = lowerCone {c} := lowerCone_union_singleton_top {c}
  have hbc : b ≤ c :=
    mem_lowerCone_iff.mp (hL ▸ mem_lowerCone_iff.mpr fun _ h ↦ h ▸ le_rfl) c (Set.mem_singleton c)
  have hcb : c ≤ b :=
    mem_lowerCone_iff.mp (hL.symm ▸ mem_lowerCone_iff.mpr fun _ h ↦ h ▸ le_rfl) b
      (Set.mem_singleton b)
  exact le_antisymm hbc hcb

/-- Every bounded distributive poset is uniquely complemented. -/
theorem isUniqueComplemented_of_isDistributivePoset : IsUniqueComplemented P :=
  fun _ _ _ hab hac ↦ unique_isCompl_of_isDistributivePoset hab hac

/-- In any Boolean poset, unique complementation is an orthocomplementation. -/
theorem booleanPoset_compl_isOrthocomplementation [IsComplementedPoset P] :
    ∃ f : P → P, IsOrthocomplementation f ∧ ∀ x y : P, IsCompl x y ↔ y = f x := by
  let f : P → P := fun x ↦ Classical.choose (IsComplementedPoset.exists_isCompl x)
  have hf : ∀ x : P, IsCompl x (f x) :=
    fun x ↦ Classical.choose_spec (IsComplementedPoset.exists_isCompl x)
  have hinv : Function.Involutive f :=
    fun x ↦ unique_isCompl_of_isDistributivePoset (hf (f x)) (hf x).symm
  have hanti : Antitone f := by
    intro x y hxy
    have hx_top : upperCone {x, f x} = {⊤} :=
      (isCompl_iff_lowerCone_and_upperCone x (f x)).mp (hf x) |>.2
    have hxfy : lowerCone {x, f y} = {⊥} :=
      (lowerCone_pair_eq_singleton_bot_iff x (f y)).mpr fun _ hzx hzfy ↦
        (hf y).disjoint (hzx.trans hxy) hzfy
    have hL : lowerCone {f y} = lowerCone {f x, f y} := by
      calc lowerCone {f y}
        _ = lowerCone ({⊤} ∪ {f y}) := (lowerCone_union_singleton_top {f y}).symm
        _ = lowerCone (upperCone {x, f x} ∪ {f y}) := by rw [hx_top]
        _ = lowerCone (upperCone (lowerCone {x, f y} ∪ lowerCone {f x, f y})) :=
            IsDistributivePoset.lowerCone_upperCone_union_singleton x (f x) (f y)
        _ = lowerCone (upperCone (lowerCone {f x, f y})) := by
            rw [hxfy, Set.union_comm, union_singleton_bot_of_lowerCone]
        _ = lowerCone {f x, f y} := lowerCone_upperCone_lowerCone {f x, f y}
    have hmem : f y ∈ lowerCone {f x, f y} := by
      rw [← hL, mem_lowerCone_iff]; exact fun _ hz ↦ hz ▸ le_rfl
    exact mem_lowerCone_iff.mp hmem (f x) (Set.mem_insert (f x) {f y})
  exact ⟨f, ⟨hinv, hanti, hf⟩,
    fun x y ↦ ⟨fun hxy ↦ unique_isCompl_of_isDistributivePoset hxy (hf x), fun hy ↦ hy ▸ hf x⟩⟩

end DistributiveComplements

end BoundedAndBooleanPosets

/-! ### Bitmask finite-poset toolkit -/

section BitmaskPosetToolkit

/-- Construct a `PartialOrder` from an injective index `toNat : P → ℕ` and upper-cone bitmasks
`upperMask : P → ℕ`. -/
@[instance_reducible]
def partialOrderOfBitmask {P : Type*} (toNat upperMask : P → ℕ)
    (hinj : Function.Injective toNat)
    (hrefl : ∀ x : P, (upperMask x).testBit (toNat x) = true)
    (htrans : ∀ x y : P, (upperMask x).testBit (toNat y) = true →
      upperMask y &&& upperMask x = upperMask y)
    (hanti : ∀ x y : P, (upperMask x).testBit (toNat y) = true →
      (upperMask y).testBit (toNat x) = true → toNat x = toNat y) :
    PartialOrder P where
  le x y := (upperMask x).testBit (toNat y) = true
  le_refl := hrefl
  le_trans x y z hxy hyz := by
    have hbit := congrArg (fun m ↦ m.testBit (toNat z)) (htrans x y hxy)
    rw [Nat.testBit_land, hyz, Bool.true_and] at hbit
    exact hbit
  le_antisymm x y hxy hyx := hinj (hanti x y hxy hyx)

/-- Construct a `BoundedOrder` on `P` from explicit bottom and top elements. -/
@[instance_reducible]
def boundedOrderOfBitmask {P : Type*} [LE P] (botVal topVal : P)
    (hbot : ∀ x : P, botVal ≤ x) (htop : ∀ x : P, x ≤ topVal) : BoundedOrder P where
  bot := botVal; bot_le := hbot; top := topVal; le_top := htop

/-- Verify `IsCompl a b` from bitwise intersections of `lowerMask` and `upperMask`. -/
theorem isCompl_of_masks {P : Type*} [PartialOrder P] [BoundedOrder P]
    (toNat lowerMask upperMask : P → ℕ)
    (hlo : ∀ x y : P, x ≤ y ↔ (lowerMask y).testBit (toNat x) = true)
    (hup : ∀ x y : P, x ≤ y ↔ (upperMask x).testBit (toNat y) = true)
    {a b : P} (hbot : lowerMask a &&& lowerMask b = lowerMask ⊥)
    (htop : upperMask a &&& upperMask b = upperMask ⊤) : IsCompl a b := by
  refine ⟨fun z hza hzb ↦ ?_, fun z haz hbz ↦ ?_⟩
  · have hbit : (lowerMask a &&& lowerMask b).testBit (toNat z) = true := by
      rw [Nat.testBit_land, (hlo z a).mp hza, (hlo z b).mp hzb, Bool.true_and]
    rw [hbot] at hbit; exact (hlo z ⊥).mpr hbit
  · have hbit : (upperMask a &&& upperMask b).testBit (toNat z) = true := by
      rw [Nat.testBit_land, (hup a z).mp haz, (hup b z).mp hbz, Bool.true_and]
    rw [htop] at hbit; exact (hup ⊤ z).mpr hbit

private lemma lt_of_testBit_eq_true {m n k : ℕ} (hm : m < 2 ^ n) (hk : m.testBit k = true) :
    k < n := by
  by_contra hnk
  have hpow : m < 2 ^ k :=
    lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hnk))
  rw [Nat.testBit_eq_false_of_lt hpow] at hk
  exact Bool.false_ne_true hk

/-- Exact equivalence between `IsCompl a b` and bitwise mask intersections for an `n`-element
bitmask poset. -/
theorem isCompl_iff_masks {P : Type*} [PartialOrder P] [BoundedOrder P]
    (toNat lowerMask upperMask : P → ℕ) (n : ℕ)
    (hlo : ∀ x y : P, x ≤ y ↔ (lowerMask y).testBit (toNat x) = true)
    (hup : ∀ x y : P, x ≤ y ↔ (upperMask x).testBit (toNat y) = true)
    (hlo_lt : ∀ x : P, lowerMask x < 2 ^ n) (hup_lt : ∀ x : P, upperMask x < 2 ^ n)
    (hsurj : ∀ k < n, ∃ z : P, toNat z = k) (a b : P) :
    IsCompl a b ↔
      lowerMask a &&& lowerMask b = lowerMask ⊥ ∧ upperMask a &&& upperMask b = upperMask ⊤ := by
  refine ⟨fun ⟨hdisj, hcodisj⟩ ↦ ⟨?_, ?_⟩,
    fun ⟨hbot, htop⟩ ↦ isCompl_of_masks toNat lowerMask upperMask hlo hup hbot htop⟩
  · apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_land, Bool.eq_iff_iff]
    refine ⟨fun hk ↦ ?_, fun hkbot ↦ ?_⟩
    · simp only [Bool.and_eq_true] at hk
      obtain ⟨z, hz⟩ := hsurj k (lt_of_testBit_eq_true (hlo_lt a) hk.1)
      exact hz ▸ (hlo z ⊥).mp (hdisj ((hlo z a).mpr (hz ▸ hk.1)) ((hlo z b).mpr (hz ▸ hk.2)))
    · obtain ⟨z, hz⟩ := hsurj k (lt_of_testBit_eq_true (hlo_lt ⊥) hkbot)
      have hzbot : z ≤ ⊥ := (hlo z ⊥).mpr (hz ▸ hkbot)
      simp only [Bool.and_eq_true]
      exact ⟨hz ▸ (hlo z a).mp (hzbot.trans bot_le), hz ▸ (hlo z b).mp (hzbot.trans bot_le)⟩
  · apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_land, Bool.eq_iff_iff]
    refine ⟨fun hk ↦ ?_, fun hktop ↦ ?_⟩
    · simp only [Bool.and_eq_true] at hk
      obtain ⟨z, hz⟩ := hsurj k (lt_of_testBit_eq_true (hup_lt a) hk.1)
      exact hz ▸ (hup ⊤ z).mp (hcodisj ((hup a z).mpr (hz ▸ hk.1)) ((hup b z).mpr (hz ▸ hk.2)))
    · obtain ⟨z, hz⟩ := hsurj k (lt_of_testBit_eq_true (hup_lt ⊤) hktop)
      have htopz : ⊤ ≤ z := (hup ⊤ z).mpr (hz ▸ hktop)
      simp only [Bool.and_eq_true]
      exact ⟨hz ▸ (hup a z).mp (le_top.trans htopz), hz ▸ (hup b z).mp (le_top.trans htopz)⟩

/-- Verify `IsComplementedPoset P` by exhibiting a bitwise-mask complement for every element. -/
theorem isComplementedPoset_of_masks {P : Type*} [PartialOrder P] [BoundedOrder P]
    (toNat lowerMask upperMask : P → ℕ)
    (hlo : ∀ x y : P, x ≤ y ↔ (lowerMask y).testBit (toNat x) = true)
    (hup : ∀ x y : P, x ≤ y ↔ (upperMask x).testBit (toNat y) = true)
    (hcomp : ∀ x : P, ∃ y : P,
      lowerMask x &&& lowerMask y = lowerMask ⊥ ∧
      upperMask x &&& upperMask y = upperMask ⊤) :
    IsComplementedPoset P where
  exists_isCompl x :=
    let ⟨y, hbot, htop⟩ := hcomp x
    ⟨y, isCompl_of_masks toNat lowerMask upperMask hlo hup hbot htop⟩

end BitmaskPosetToolkit

/-! ### 14-element uniquely complemented non-distributive poset -/

/-- The 14-element uniquely complemented poset that is neither distributive nor Boolean. -/
inductive Fig1Poset : Type
  /-- Bottom element `0`. -/ | zero
  /-- Atom `a`. -/ | a
  /-- Atom `b`. -/ | b
  /-- Atom `c`. -/ | c
  /-- Atom `d`. -/ | d
  /-- Atom `e`. -/ | e
  /-- Middle element `f` covering `a` and `b`. -/ | f
  /-- Middle element `f'` covering `d` and `e`. -/ | f'
  /-- Coatom `e'`. -/ | e'
  /-- Coatom `d'`. -/ | d'
  /-- Coatom `c'`. -/ | c'
  /-- Coatom `b'`. -/ | b'
  /-- Coatom `a'`. -/ | a'
  /-- Top element `1`. -/ | one

namespace Fig1Poset

/-- Index encoding `Fig1Poset → ℕ` in `{0, ..., 13}`. -/
def toNat : Fig1Poset → ℕ
  | .zero => 0 | .a => 1 | .b => 2 | .c => 3 | .d => 4 | .e => 5 | .f => 6
  | .f' => 7 | .e' => 8 | .d' => 9 | .c' => 10 | .b' => 11 | .a' => 12 | .one => 13

/-- Decoding map `ℕ → Fig1Poset` inverse to `toNat` on `{0, ..., 13}`. -/
def ofNat : ℕ → Fig1Poset
  | 0 => .zero | 1 => .a | 2 => .b | 3 => .c | 4 => .d | 5 => .e | 6 => .f
  | 7 => .f' | 8 => .e' | 9 => .d' | 10 => .c' | 11 => .b' | 12 => .a' | 13 => .one
  | _ => .zero

/-- Left-inverse identity `ofNat (toNat x) = x`. -/
@[simp, grind =] theorem ofNat_toNat (x : Fig1Poset) : ofNat (toNat x) = x := by cases x <;> rfl

/-- Upper bound `toNat x < 14` on indices of `Fig1Poset`. -/
theorem toNat_lt (x : Fig1Poset) : toNat x < 14 := by cases x <;> decide

/-- Right-inverse identity `toNat (ofNat k) = k` for `k < 14`. -/
theorem toNat_ofNat {k : ℕ} (hk : k < 14) : toNat (ofNat k) = k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => rfl
  | _ + 14 => exact absurd hk (by omega)

/-- Injectivity of `Fig1Poset.toNat`. -/
theorem toNat_injective : Function.Injective toNat :=
  fun _ _ h ↦ by simpa only [ofNat_toNat] using congrArg ofNat h

/-- Kernel-reducible `DecidableEq` instance via `Fig1Poset.toNat`. -/
instance instDecidableEq : DecidableEq Fig1Poset := fun x y ↦
  match decEq (toNat x) (toNat y) with
  | isTrue h => isTrue (toNat_injective h)
  | isFalse h => isFalse (fun hxy ↦ h (congrArg toNat hxy))

/-- Fast kernel-reducible `Decidable` instance for universal quantification over `Fig1Poset`. -/
instance (priority := 1100) instDecidableForall (p : Fig1Poset → Prop) [DecidablePred p] :
    Decidable (∀ x : Fig1Poset, p x) :=
  decidable_of_iff (∀ i : Fin 14, p (ofNat i.val))
    ⟨fun h x ↦ ofNat_toNat x ▸ h ⟨toNat x, toNat_lt x⟩, fun h i ↦ h (ofNat i.val)⟩

/-- Fast kernel-reducible `Decidable` instance for existential quantification over `Fig1Poset`. -/
instance (priority := 1100) instDecidableExists (p : Fig1Poset → Prop) [DecidablePred p] :
    Decidable (∃ x : Fig1Poset, p x) :=
  decidable_of_iff (∃ i : Fin 14, p (ofNat i.val))
    ⟨fun ⟨i, hi⟩ ↦ ⟨ofNat i.val, hi⟩,
      fun ⟨x, hx⟩ ↦ ⟨⟨toNat x, toNat_lt x⟩, (ofNat_toNat x).symm ▸ hx⟩⟩

/-- Bitmask encoding the upper cone `upperCone {x}` inside `{0, ..., 13}`. -/
def upperMask : Fig1Poset → ℕ
  | .zero => 16383 | .a => 12098 | .b => 14148 | .c => 15112 | .d => 15760
  | .e => 16032 | .f => 9024 | .f' => 11392 | .e' => 8448 | .d' => 8704
  | .c' => 9216 | .b' => 10240 | .a' => 12288 | .one => 8192

/-- Bitmask encoding the lower cone `lowerCone {x}` inside `{0, ..., 13}`. -/
def lowerMask : Fig1Poset → ℕ
  | .zero => 1 | .a => 3 | .b => 5 | .c => 9 | .d => 17 | .e => 33 | .f => 71
  | .f' => 177 | .e' => 351 | .d' => 623 | .c' => 1207 | .b' => 2235 | .a' => 4157
  | .one => 16383

/-- Explicit 14-element `Fintype` instance on `Fig1Poset`. -/
instance instFintype : Fintype Fig1Poset where
  elems := ⟨([.zero, .a, .b, .c, .d, .e, .f, .f', .e', .d', .c', .b', .a', .one] :
    List Fig1Poset), by decide⟩
  complete x := by cases x <;> decide

/-- `Fig1Poset` has cardinality 14. -/
@[simp, grind =] theorem card : Fintype.card Fig1Poset = 14 := by decide

/-- Partial order on `Fig1Poset` defined by `upperMask`. -/
instance instPartialOrder : PartialOrder Fig1Poset :=
  partialOrderOfBitmask toNat upperMask toNat_injective (by decide) (by decide) (by decide)

/-- Decidability of `· ≤ ·` on `Fig1Poset`. -/
instance instDecidableLE : DecidableLE Fig1Poset :=
  fun x y ↦ inferInstanceAs (Decidable ((upperMask x).testBit (toNat y) = true))

/-- Decidability of `· < ·` on `Fig1Poset`. -/
instance instDecidableLT : DecidableLT Fig1Poset :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

/-- Bounded order on `Fig1Poset` with `⊥ = Fig1Poset.zero` and `⊤ = Fig1Poset.one`. -/
instance instBoundedOrder : BoundedOrder Fig1Poset :=
  boundedOrderOfBitmask .zero .one (by decide) (by decide)

/-- `Fig1Poset` is nontrivial (`zero ≠ one`). -/
instance instNontrivial : Nontrivial Fig1Poset := ⟨⟨.zero, .one, by decide⟩⟩

/-- Bitwise characterization of `x ≤ y` via `upperMask`. -/
theorem le_iff_upperMask {x y : Fig1Poset} :
    x ≤ y ↔ (upperMask x).testBit (toNat y) = true := Iff.rfl

/-- Bitwise characterization of `x ≤ y` via `lowerMask`. -/
theorem le_iff_lowerMask {x y : Fig1Poset} :
    x ≤ y ↔ (lowerMask y).testBit (toNat x) = true := by revert x y; decide

/-- Characterization of `IsCompl x y` on `Fig1Poset` via mask intersections. -/
theorem isCompl_iff_masks_fig1 (x y : Fig1Poset) :
    IsCompl x y ↔
      lowerMask x &&& lowerMask y = lowerMask ⊥ ∧
      upperMask x &&& upperMask y = upperMask ⊤ :=
  isCompl_iff_masks toNat lowerMask upperMask 14
    (fun _ _ ↦ le_iff_lowerMask) (fun _ _ ↦ le_iff_upperMask)
    (by decide) (by decide) (fun k hk ↦ ⟨ofNat k, toNat_ofNat hk⟩) x y

end Fig1Poset

private lemma fig1Poset_lowerCone_pair_eq_zero (x y : Fig1Poset)
    (h : ∀ z : Fig1Poset, (z ≤ x ∧ z ≤ y) ↔ z = Fig1Poset.zero) :
    lowerCone {x, y} = {Fig1Poset.zero} := by
  ext z
  simpa only [mem_lowerCone_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq] using h z

/-- `Fig1Poset` is a complemented poset. -/
theorem fig1Poset_isComplemented : IsComplementedPoset Fig1Poset :=
  isComplementedPoset_of_masks Fig1Poset.toNat Fig1Poset.lowerMask Fig1Poset.upperMask
    (fun _ _ ↦ Fig1Poset.le_iff_lowerMask) (fun _ _ ↦ Fig1Poset.le_iff_upperMask) (by decide)

/-- `Fig1Poset` is uniquely complemented. -/
theorem fig1Poset_isUniqueComplemented : IsUniqueComplemented Fig1Poset := by
  intro x y z hxy hxz
  rw [Fig1Poset.isCompl_iff_masks_fig1] at hxy hxz
  revert x y z hxy hxz; decide

/-- Left-hand side of the distributivity counterexample on `Fig1Poset`:
$L(U(c, f'), a) = \{0, a\}$. -/
theorem fig1Poset_witness_lhs :
    lowerCone (upperCone {Fig1Poset.c, Fig1Poset.f'} ∪ {Fig1Poset.a}) =
      {Fig1Poset.zero, Fig1Poset.a} := by
  have hU : upperCone {Fig1Poset.c, Fig1Poset.f'} = {Fig1Poset.b', Fig1Poset.one} := by
    ext z
    simp only [mem_upperCone_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    cases z <;> decide
  rw [hU]; ext z
  simp only [mem_lowerCone_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_imp,
    forall_and, forall_eq]
  cases z <;> decide

/-- Right-hand side of the distributivity counterexample on `Fig1Poset`:
$LU(L(c, a), L(f', a)) = \{0\}$. -/
theorem fig1Poset_witness_rhs :
    lowerCone (upperCone (lowerCone {Fig1Poset.c, Fig1Poset.a} ∪
      lowerCone {Fig1Poset.f', Fig1Poset.a})) = {Fig1Poset.zero} := by
  have h1 : lowerCone {Fig1Poset.c, Fig1Poset.a} = {Fig1Poset.zero} :=
    fig1Poset_lowerCone_pair_eq_zero _ _ (by decide)
  have h2 : lowerCone {Fig1Poset.f', Fig1Poset.a} = {Fig1Poset.zero} :=
    fig1Poset_lowerCone_pair_eq_zero _ _ (by decide)
  rw [h1, h2, Set.union_self]; ext z
  simp only [mem_lowerCone_iff, mem_upperCone_iff, Set.mem_singleton_iff, forall_eq]
  cases z <;> decide

/-- `Fig1Poset` is not a distributive poset. -/
theorem fig1Poset_not_isDistributivePoset : ¬ IsDistributivePoset Fig1Poset := by
  intro hdist
  have heq := (isDistributivePoset_iff_d1 Fig1Poset).mp hdist Fig1Poset.c Fig1Poset.f' Fig1Poset.a
  rw [fig1Poset_witness_lhs, fig1Poset_witness_rhs] at heq
  have ha_mem : Fig1Poset.a ∈ ({Fig1Poset.zero} : Set Fig1Poset) := by rw [← heq]; simp
  simp only [Set.mem_singleton_iff] at ha_mem
  exact absurd ha_mem (by decide)

/-- `Fig1Poset` is not a Boolean poset. -/
theorem fig1Poset_not_isBooleanPoset : ¬ IsBooleanPoset Fig1Poset :=
  fun h ↦ fig1Poset_not_isDistributivePoset h.1

/-- On `Fig1Poset`, $L(a, a') = \{0\}$. -/
theorem fig1Poset_lowerCone_a_a' : lowerCone {Fig1Poset.a, Fig1Poset.a'} = {Fig1Poset.zero} :=
  fig1Poset_lowerCone_pair_eq_zero _ _ (by decide)

/-- On `Fig1Poset`, $L(a, f') = \{0\}$. -/
theorem fig1Poset_lowerCone_a_f' : lowerCone {Fig1Poset.a, Fig1Poset.f'} = {Fig1Poset.zero} :=
  fig1Poset_lowerCone_pair_eq_zero _ _ (by decide)

/-- `Fig1Poset` is not pseudocomplemented: although $L(a, a') = \{0\}$ and $L(a, f') = \{0\}$, no
element $x \in \mathrm{Fig1Poset}$ satisfies $a' \le x$, $f' \le x$, and $L(a, x) = \{0\}$. -/
theorem fig1Poset_niederle_not_exists :
    ¬ ∃ x : Fig1Poset, Fig1Poset.a' ≤ x ∧ Fig1Poset.f' ≤ x ∧
      lowerCone {Fig1Poset.a, x} = {Fig1Poset.zero} := by
  rintro ⟨x, ha', hf', hl⟩
  have hx : ∀ y : Fig1Poset, Fig1Poset.a' ≤ y → Fig1Poset.f' ≤ y → y = Fig1Poset.one := by decide
  obtain rfl := hx x ha' hf'
  have ha_mem : Fig1Poset.a ∈ lowerCone {Fig1Poset.a, Fig1Poset.one} := by
    simp only [mem_lowerCone_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    decide
  rw [hl, Set.mem_singleton_iff] at ha_mem
  exact absurd ha_mem (by decide)

end Papers.arxiv_2510_24586
