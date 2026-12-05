module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Gamboa Quintero, Martín Matamala,
   Juan Pablo Peña, "A characterization of locally ordered ternary relations in terms of
   digraphs", arXiv:2509.11956 (arXiv:2509.11956v1), https://arxiv.org/abs/2509.11956. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Order.Interval.Betweenness.Cyclic

import PaperLib.Order.Interval.Betweenness.Linear

/-!
# Locally Ordered Ternary Relations, Derived Postulates, and Point-Splitting Dichotomy

Formalization with standard Lean axioms of the axiomatic foundations and Section 2 preliminaries of
Guillermo Gamboa Quintero, Martín Matamala, and Juan Pablo Peña, *A characterization of locally
ordered ternary relations in terms of digraphs* (`arXiv:2509.11956v1`, `one_line.tex` lines
145–265).

## Main declarations

- `IsFlipOrShift`, `relIso_isFlipOrShift_iff`, `isFlipOrShift_of_or`: Postulate **F** and `RelIso`.
- `hasUniqueLine_of_isTripleTotal_of_isFlipOrShift`, `nonFlipOrShiftUniqueLineFin3`,
  `isFlipOrShift_of_isStrictTriple_of_isLeftAsymm_of_hasUniqueLine`,
  `nonStrictLeftAsymmUniqueLineFin2`: unique-line results and sharpness counterexamples.
- `tripleRestriction`, `symm_or_cyclic_of_cdf`, `tripleRestriction_eq_pair_or_cycle_of_bcdf`,
  `swap_left_or_swap_right_of_bcdf`, `isLeftAsymm_of_cdf`, `isLeftAsymm_of_bcdf`,
  `isInnerMidTrans_of_bcdf2`, `isInnerLeftTrans_of_bcdf2`, `isInnerShiftTrans_of_bcdf2`:
  Proposition 1 properties **L**, **G**, **C'**, **3**, **2'**, and **3'**.
- `IsSymmetricThreeSet`, `IsCyclicThreeSet`, `isSymmetricThreeSet_xor_isCyclicThreeSet`,
  `isSymmetricEnds_iff_not_exists_isCyclicThreeSet`: symmetric vs. cyclic 3-set dichotomy.
- `isInnerRightTrans_of_cdf9`, `isSymmetricEnds_or_isCyclicShift_of_bcdf9`,
  `isBetweenness_or_isStrictCycleOrder_of_bcdf9`, `isPreBetweenness_or_isStrictCycleOrder_of_bcdf9`,
  `independence_bcdf2`, `independence_bcdf9`: Theorem 1 and complete axiom independence.

## Source correspondence & errata

- `one_line.tex` lines 152–164, 185–240 (Proposition 1), and 242–265 (Theorem 1 & independence).
- Lines 162–164: **C'** and **B'** imply **F** requires **D** (`nonStrictLeftAsymmUniqueLineFin2`).
- Line 192: Property **G** omits unused $d$ and requires pairwise distinct $a, b, c$
  (`not_unrestricted_propG_zmodCycleOrder_three`).
- Line 170: Postulate **9** requires $x \neq b$ (`not_unrestricted_axiom9_zmodCycleOrder_three`).
-/

namespace Papers.arxiv_2509_11956

open Order.Betweenness

@[expose] public section

variable {V W : Type*} {r : V → V → V → Prop} {r₁ : V → V → V → Prop} {r₂ : W → W → W → Prop}

/-- Postulate **F**: $r(a, b, c) \implies r(b, c, a) \vee r(c, b, a)$. -/
def IsFlipOrShift {V : Type*} (r : V → V → V → Prop) : Prop :=
  ∀ ⦃a b c : V⦄, r a b c → r b c a ∨ r c b a
lemma isFlipOrShift_def {V : Type*} (r : V → V → V → Prop) :
    IsFlipOrShift r = ∀ ⦃a b c : V⦄, r a b c → r b c a ∨ r c b a := rfl
@[simp, grind =] lemma isFlipOrShift_iff :
    IsFlipOrShift r ↔ ∀ ⦃a b c : V⦄, r a b c → r b c a ∨ r c b a := Iff.rfl
/-- Elimination rule for `IsFlipOrShift`: $r(a, b, c)$ yields $r(b, c, a) \vee r(c, b, a)$. -/
lemma IsFlipOrShift.flip_or_shift (hr : IsFlipOrShift r) {a b c : V} (h : r a b c) :
    r b c a ∨ r c b a := hr h
private lemma relIso_isFlipOrShift_imp {A B : Type*} {s₁ : A → A → A → Prop}
    {s₂ : B → B → B → Prop} (e : RelIso s₁ s₂) (hr : IsFlipOrShift s₁) : IsFlipOrShift s₂ :=
  fun _ _ _ h ↦ (hr (e.symm.map_rel_iff.mpr h)).imp e.symm.map_rel_iff.mp e.symm.map_rel_iff.mp
/-- Invariance of Postulate **F** (`IsFlipOrShift`) across ternary relation isomorphisms. -/
theorem relIso_isFlipOrShift_iff (e : RelIso r₁ r₂) : IsFlipOrShift r₁ ↔ IsFlipOrShift r₂ :=
  ⟨relIso_isFlipOrShift_imp e, relIso_isFlipOrShift_imp e.symm⟩
/-- Endpoint symmetry **A** (`IsSymmetricEnds`) implies Postulate **F** (`IsFlipOrShift`). -/
theorem isFlipOrShift_of_isSymmetricEnds (ha : IsSymmetricEnds r) : IsFlipOrShift r :=
  fun _ _ _ h ↦ Or.inr (ha.symm h)
/-- Cyclic shift invariance **E** (`IsCyclicShift`) implies Postulate **F** (`IsFlipOrShift`). -/
theorem isFlipOrShift_of_isCyclicShift (he : IsCyclicShift r) : IsFlipOrShift r :=
  fun _ _ _ h ↦ Or.inl (he.cyclic_left h)
/-- Disjunction $\mathbf{A} \vee \mathbf{E}$ implies Postulate **F** (`IsFlipOrShift`). -/
theorem isFlipOrShift_of_or (h : IsSymmetricEnds r ∨ IsCyclicShift r) : IsFlipOrShift r :=
  h.elim isFlipOrShift_of_isSymmetricEnds isFlipOrShift_of_isCyclicShift

/-- Postulates **B** and **F** imply **B'** (`HasUniqueLine`). -/
theorem hasUniqueLine_of_isTripleTotal_of_isFlipOrShift (hb : IsTripleTotal r)
    (hf : IsFlipOrShift r) : HasUniqueLine r := by
  rw [hasUniqueLine_iff]; intro a b hab; ext x; simp only [Set.mem_univ, iff_true, mem_line_iff]
  rcases eq_or_ne x a with rfl | hxa; · tauto
  rcases eq_or_ne x b with rfl | hxb; · tauto
  have := hb.total hab hxb.symm hxa.symm
  have := @hf b a x; have := @hf b x a; have := @hf x b a; tauto

/-- Relation `{(0, 1, 2), (1, 0, 2), (2, 0, 1)}` on `Fin 3` refuting **F** under **C, D, B', B**. -/
def nonFlipOrShiftUniqueLineFin3 (a b c : Fin 3) : Prop :=
  (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 0 ∧ c = 1)
lemma nonFlipOrShiftUniqueLineFin3_def :
    nonFlipOrShiftUniqueLineFin3 = fun a b c : Fin 3 ↦
      (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 0 ∧ c = 1) := rfl
@[simp, grind =] lemma nonFlipOrShiftUniqueLineFin3_iff {a b c : Fin 3} :
    nonFlipOrShiftUniqueLineFin3 a b c ↔
      (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 0 ∧ c = 1) := Iff.rfl
/-- `nonFlipOrShiftUniqueLineFin3` satisfies **C**, **D**, **B'**, and **B**, yet violates **F**. -/
theorem isRightAsymm_hasUniqueLine_nonFlipOrShiftUniqueLineFin3 :
    IsRightAsymm nonFlipOrShiftUniqueLineFin3 ∧ IsStrictTriple nonFlipOrShiftUniqueLineFin3 ∧
      HasUniqueLine nonFlipOrShiftUniqueLineFin3 ∧ IsTripleTotal nonFlipOrShiftUniqueLineFin3 ∧
      ¬ IsFlipOrShift nonFlipOrShiftUniqueLineFin3 := by
  let _ (p q s : Fin 3) : Decidable (nonFlipOrShiftUniqueLineFin3 p q s) :=
    inferInstanceAs (Decidable (_ ∨ _ ∨ _))
  have hmem : ∀ ⦃a b : Fin 3⦄, a ≠ b → ∀ x : Fin 3, nonFlipOrShiftUniqueLineFin3 x a b ∨
      nonFlipOrShiftUniqueLineFin3 a x b ∨ nonFlipOrShiftUniqueLineFin3 a b x ∨ x = a ∨ x = b := by
    decide
  have hline : HasUniqueLine nonFlipOrShiftUniqueLineFin3 := hasUniqueLine_iff.mpr fun a b hab ↦
    Set.ext fun x ↦ by simp only [Set.mem_univ, iff_true, mem_line_iff]; exact hmem hab x
  exact ⟨by rw [isRightAsymm_iff]; decide, by rw [isStrictTriple_iff]; decide,
    hline, hline.isTripleTotal, by rw [isFlipOrShift_iff]; decide⟩

/-- Strictness **D**, left asymmetry **C'**, and unique line **B'** together imply **F**. -/
theorem isFlipOrShift_of_isStrictTriple_of_isLeftAsymm_of_hasUniqueLine (hd : IsStrictTriple r)
    (hc' : IsLeftAsymm r) (hb' : HasUniqueLine r) : IsFlipOrShift r := by
  intro a b c habc; obtain ⟨hab, hbc, hac⟩ := hd.pairwise_ne habc
  have := mem_line_iff.mp (hb'.mem_line hab.symm c)
  have := hc'.asymm habc; have := hbc.symm; have := hac.symm; tauto

/-- Relation `{(0, 1, 1)}` on `Fin 2`: **C'** and **B'** without **D** do not imply **F**. -/
def nonStrictLeftAsymmUniqueLineFin2 (a b c : Fin 2) : Prop := a = 0 ∧ b = 1 ∧ c = 1
lemma nonStrictLeftAsymmUniqueLineFin2_def :
    nonStrictLeftAsymmUniqueLineFin2 = fun a b c : Fin 2 ↦ a = 0 ∧ b = 1 ∧ c = 1 := rfl
@[simp, grind =] lemma nonStrictLeftAsymmUniqueLineFin2_iff {a b c : Fin 2} :
    nonStrictLeftAsymmUniqueLineFin2 a b c ↔ a = 0 ∧ b = 1 ∧ c = 1 := Iff.rfl
/-- `nonStrictLeftAsymmUniqueLineFin2` satisfies **C'** and **B'**, yet violates **D** and **F**. -/
theorem isLeftAsymm_hasUniqueLine_nonStrictLeftAsymmUniqueLineFin2 :
    IsLeftAsymm nonStrictLeftAsymmUniqueLineFin2 ∧ HasUniqueLine nonStrictLeftAsymmUniqueLineFin2 ∧
      ¬ IsStrictTriple nonStrictLeftAsymmUniqueLineFin2 ∧
      ¬ IsFlipOrShift nonStrictLeftAsymmUniqueLineFin2 := by
  let _ (p q s : Fin 2) : Decidable (nonStrictLeftAsymmUniqueLineFin2 p q s) :=
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  have hmem : ∀ ⦃a b : Fin 2⦄, a ≠ b → ∀ x : Fin 2, nonStrictLeftAsymmUniqueLineFin2 x a b ∨
      nonStrictLeftAsymmUniqueLineFin2 a x b ∨ nonStrictLeftAsymmUniqueLineFin2 a b x ∨
        x = a ∨ x = b := by decide
  refine ⟨by rw [isLeftAsymm_iff]; decide, hasUniqueLine_iff.mpr fun a b hab ↦ Set.ext fun x ↦ ?_,
    by rw [isStrictTriple_iff]; decide, by rw [isFlipOrShift_iff]; decide⟩
  simp only [Set.mem_univ, iff_true, mem_line_iff]; exact hmem hab x

/-- Restriction $U^3 \cap r$ of $r$ to ordered triples with entries in $U \subseteq V$. -/
def tripleRestriction {V : Type*} (r : V → V → V → Prop) (U : Set V) : Set (V × V × V) :=
  {t | t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U ∧ r t.1 t.2.1 t.2.2}
lemma tripleRestriction_def {V : Type*} (r : V → V → V → Prop) (U : Set V) :
    tripleRestriction r U = {t | t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U ∧ r t.1 t.2.1 t.2.2} := rfl
@[simp, grind =] lemma mem_tripleRestriction_iff {U : Set V} {t : V × V × V} :
    t ∈ tripleRestriction r U ↔ t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U ∧ r t.1 t.2.1 t.2.2 := Iff.rfl

private lemma symm_or_cyclic_of_cf (hc : IsRightAsymm r) (hf : IsFlipOrShift r) {a b c : V}
    (habc : r a b c) :
    (r c b a ∧ ¬ r a c b ∧ ¬ r b a c ∧ ¬ r b c a ∧ ¬ r c a b) ∨
      (r b c a ∧ r c a b ∧ ¬ r a c b ∧ ¬ r b a c ∧ ¬ r c b a) := by
  have hnacb : ¬ r a c b := hc.asymm habc
  rcases hf.flip_or_shift habc with hbca | hcba
  · have hcab : r c a b := (hf.flip_or_shift hbca).resolve_right hnacb
    exact Or.inr ⟨hbca, hcab, hnacb, hc.asymm hbca, hc.asymm hcab⟩
  · have hncab : ¬ r c a b := hc.asymm hcba
    exact Or.inl ⟨hcba, hnacb, fun h ↦ (hf.flip_or_shift h).elim hnacb hncab,
      fun h ↦ (hf.flip_or_shift h).elim hncab hnacb, hncab⟩

private lemma tripleRestriction_eq_pair_or_cycle_of_cdf (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) {a b c : V} (habc : r a b c) :
    tripleRestriction r {a, b, c} = {(a, b, c), (c, b, a)} ∨
      tripleRestriction r {a, b, c} = {(a, b, c), (b, c, a), (c, a, b)} := by
  rcases symm_or_cyclic_of_cf hc hf habc with ⟨hcba, h1, h2, h3, h4⟩ | ⟨hbca, hcab, h1, h2, h3⟩
  · refine Or.inl (Set.ext fun ⟨x, y, z⟩ ↦ ⟨fun ⟨hx, hy, hz, hr⟩ ↦ ?_, fun h ↦ ?_⟩)
    · obtain ⟨_, _, _⟩ := hd.pairwise_ne hr; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.mk.injEq] at hx hy hz ⊢; rcases hx with rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> tauto
    · simp only [mem_tripleRestriction_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.mk.injEq] at h ⊢; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> tauto
  · refine Or.inr (Set.ext fun ⟨x, y, z⟩ ↦ ⟨fun ⟨hx, hy, hz, hr⟩ ↦ ?_, fun h ↦ ?_⟩)
    · obtain ⟨_, _, _⟩ := hd.pairwise_ne hr; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.mk.injEq] at hx hy hz ⊢; rcases hx with rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> tauto
    · simp only [mem_tripleRestriction_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> tauto

/-- Propositional Property **L** under **C**, **D**, and **F** on `{a, b, c}`. -/
theorem symm_or_cyclic_of_cdf (hc : IsRightAsymm r) (hd : IsStrictTriple r) (hf : IsFlipOrShift r)
    {a b c : V} (habc : r a b c) :
    (r c b a ∧ ¬ r a c b ∧ ¬ r b a c ∧ ¬ r b c a ∧ ¬ r c a b) ∨
      (r b c a ∧ r c a b ∧ ¬ r a c b ∧ ¬ r b a c ∧ ¬ r c b a) := by
  obtain ⟨hab, hbc, hac⟩ := hd.pairwise_ne habc
  have hm (x y z : V) (hx : x ∈ ({a, b, c} : Set V)) (hy : y ∈ ({a, b, c} : Set V))
      (hz : z ∈ ({a, b, c} : Set V)) : r x y z ↔ (x, y, z) ∈ tripleRestriction r {a, b, c} := by
    simp [hx, hy, hz]
  rw [hm c b a (by simp) (by simp) (by simp), hm a c b (by simp) (by simp) (by simp),
    hm b a c (by simp) (by simp) (by simp), hm b c a (by simp) (by simp) (by simp),
    hm c a b (by simp) (by simp) (by simp)]
  rcases tripleRestriction_eq_pair_or_cycle_of_cdf hc hd hf habc with h | h <;>
    (rw [h]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; tauto)

/-- Property **G** under **B, C, D, F** for pairwise distinct $a, b, c \in V$. -/
theorem swap_left_or_swap_right_of_bcdf (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) {a b c : V} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hn : ¬ r a b c) : r b a c ∨ r a c b := by
  rcases hb.total hab hbc hac with habc | hacb | hbac | hbca | hcab | hcba
  · exact (hn habc).elim
  · exact Or.inr hacb
  · exact Or.inl hbac
  · exact (symm_or_cyclic_of_cdf hc hd hf hbca).elim (fun h ↦ Or.inr h.1) (fun h ↦ (hn h.2.1).elim)
  · exact (symm_or_cyclic_of_cdf hc hd hf hcab).elim (fun h ↦ Or.inl h.1) (fun h ↦ (hn h.1).elim)
  · exact (symm_or_cyclic_of_cdf hc hd hf hcba).elim (fun h ↦ (hn h.1).elim) (fun h ↦ Or.inl h.1)

/-- `zmodCycleOrder 3` satisfies **B, C, D, F, 2**, refuting unguarded **G** at $a = b = c = 0$. -/
theorem not_unrestricted_propG_zmodCycleOrder_three :
    IsTripleTotal (zmodCycleOrder 3) ∧ IsRightAsymm (zmodCycleOrder 3) ∧
      IsStrictTriple (zmodCycleOrder 3) ∧ IsFlipOrShift (zmodCycleOrder 3) ∧
      IsInnerRightTrans (zmodCycleOrder 3) ∧
      ¬ (∀ a b c : ZMod 3,
          ¬ zmodCycleOrder 3 a b c → zmodCycleOrder 3 b a c ∨ zmodCycleOrder 3 a c b) := by
  have hc3 := isStrictCycleOrder_zmodCycleOrder 3
  have h000 : ¬ zmodCycleOrder 3 0 0 0 := hc3.isStrictTriple.not_self_left
  exact ⟨hc3.isTripleTotal, hc3.isRightAsymm, hc3.isStrictTriple,
    isFlipOrShift_of_isCyclicShift hc3.isCyclicShift, hc3.isInnerRightTrans,
    fun hall ↦ (hall 0 0 0 h000).elim h000 h000⟩

/-- Dual Postulate **C'** (`IsLeftAsymm`) derived from **C**, **D**, and **F**. -/
theorem isLeftAsymm_of_cdf (hc : IsRightAsymm r) (hd : IsStrictTriple r) (hf : IsFlipOrShift r) :
    IsLeftAsymm r :=
  fun _ _ _ habc ↦
    (symm_or_cyclic_of_cdf hc hd hf habc).elim (fun h ↦ h.2.2.1) (fun h ↦ h.2.2.2.1)

/-- Postulate **3** (`IsInnerMidTrans`) derived from **B**, **C**, **D**, **F**, and **2**. -/
theorem isInnerMidTrans_of_bcdf2 (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r) :
    IsInnerMidTrans r := by
  intro a b c x habc hbxc
  obtain ⟨_, _, hac⟩ := hd.pairwise_ne habc; obtain ⟨_, hxc, -⟩ := hd.pairwise_ne hbxc
  have habx : r a b x := h2.inner_right_trans habc hbxc
  have hax : a ≠ x := hd.ne_ends habx
  rcases symm_or_cyclic_of_cdf hc hd hf hbxc with
    ⟨hcxb, hnbcx, hnxbc, hnxcb, hncbx⟩ | ⟨hxcb, hcbx, -⟩
  · have hnbxa : ¬ r b x a := fun hbxa ↦ by
      have hxab : r x a b :=
        (symm_or_cyclic_of_cdf hc hd hf habx).elim (fun h ↦ (h.2.2.2.1 hbxa).elim) (fun h ↦ h.2.1)
      exact (hf.flip_or_shift habc).elim
        (fun hbca ↦ hnbcx (h2.inner_right_trans hbca (h2.inner_right_trans hcxb hxab)))
        (fun hcba ↦ hncbx (h2.inner_right_trans hcba hbxa))
    have hxba : r x b a :=
      (symm_or_cyclic_of_cdf hc hd hf habx).elim (fun h ↦ h.1) (fun h ↦ (hnbxa h.1).elim)
    have hcba : r c b a := (hf.flip_or_shift habc).resolve_left
      (fun hbca ↦ hnxbc (h2.inner_right_trans hxba hbca))
    have hnxac : ¬ r x a c := fun hxac ↦ hnbxa (h2.inner_right_trans hbxc hxac)
    exact (swap_left_or_swap_right_of_bcdf hb hc hd hf hax.symm hac hxc hnxac).resolve_right
      (fun hxca ↦ hnxcb (h2.inner_right_trans hxca hcba))
  · have hnacx : ¬ r a c x := fun hacx ↦ hc.asymm habc (h2.inner_right_trans hacx hcbx)
    rcases swap_left_or_swap_right_of_bcdf hb hc hd hf hac hxc.symm hax hnacx with hcax | haxc
    · exact (symm_or_cyclic_of_cdf hc hd hf
        (h2.inner_right_trans hxcb (h2.inner_right_trans hcax habx))).elim
        (fun h ↦ (hnacx h.1).elim) (fun h ↦ h.2.1)
    · exact haxc

/-- Postulate **2'** (`IsInnerLeftTrans`) derived from **B**, **C**, **D**, **F**, and **2**. -/
theorem isInnerLeftTrans_of_bcdf2 (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r) :
    IsInnerLeftTrans r := by
  have hc' := isLeftAsymm_of_cdf hc hd hf; have h3 := isInnerMidTrans_of_bcdf2 hb hc hd hf h2
  intro a b c x habc haxb
  obtain ⟨_, _, hac⟩ := hd.pairwise_ne habc; obtain ⟨hax, _, _⟩ := hd.pairwise_ne haxb
  have hxc : x ≠ c := fun h ↦ hc.asymm habc (h ▸ haxb)
  have hnxac : ¬ r x a c := fun hxac ↦ hc'.asymm haxb (h2.inner_right_trans hxac habc)
  by_contra hnaxc
  have hacx : r a c x :=
    (swap_left_or_swap_right_of_bcdf hb hc hd hf hax hxc hac hnaxc).resolve_left hnxac
  have hxca : r x c a :=
    (symm_or_cyclic_of_cdf hc hd hf hacx).elim (fun h ↦ h.1) (fun h ↦ (hnxac h.2.1).elim)
  have hcba : r c b a := (symm_or_cyclic_of_cdf hc hd hf habc).elim (fun h ↦ h.1)
    (fun h ↦ (hc'.asymm hacx (h2.inner_right_trans h.2.1 haxb)).elim)
  have hbax : r b a x := (symm_or_cyclic_of_cdf hc hd hf haxb).elim
    (fun h ↦ (h.2.2.2.1 (h3.inner_mid_trans hxca hcba)).elim) (fun h ↦ h.2.1)
  exact hc'.asymm habc (h2.inner_right_trans hbax hacx)

/-- Postulate **3'** (`IsInnerShiftTrans`) derived from **B**, **C**, **D**, **F**, and **2**. -/
theorem isInnerShiftTrans_of_bcdf2 (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h2 : IsInnerRightTrans r) :
    IsInnerShiftTrans r := by
  have h3 := isInnerMidTrans_of_bcdf2 hb hc hd hf h2
  intro a b c x habc haxb
  obtain ⟨_, hbc, _⟩ := hd.pairwise_ne habc; obtain ⟨_, hxb, _⟩ := hd.pairwise_ne haxb
  have hxc : x ≠ c := fun h ↦ hc.asymm habc (h ▸ haxb)
  by_contra hnxbc
  exact (swap_left_or_swap_right_of_bcdf hb hc hd hf hxb hbc hxc hnxbc).elim
    (fun hbxc ↦ hc.asymm haxb (h2.inner_right_trans habc hbxc))
    (fun hxcb ↦ hc.asymm habc (h3.inner_mid_trans haxb hxcb))

/-- A 3-element subset $U \subseteq V$ is *symmetric* if $U = \{x, y, z\}$ for pairwise distinct
$x, y, z \in V$ with $U^3 \cap r = \{(x, y, z), (z, y, x)\}$. -/
def IsSymmetricThreeSet {V : Type*} (r : V → V → V → Prop) (U : Set V) : Prop :=
  ∃ x y z : V, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ U = {x, y, z} ∧
    tripleRestriction r U = {(x, y, z), (z, y, x)}
lemma isSymmetricThreeSet_def {V : Type*} (r : V → V → V → Prop) (U : Set V) :
    IsSymmetricThreeSet r U = (∃ x y z : V, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ U = {x, y, z} ∧
      tripleRestriction r U = {(x, y, z), (z, y, x)}) := rfl
@[simp, grind =] lemma isSymmetricThreeSet_iff {U : Set V} :
    IsSymmetricThreeSet r U ↔ ∃ x y z : V, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ U = {x, y, z} ∧
      tripleRestriction r U = {(x, y, z), (z, y, x)} := Iff.rfl

/-- A 3-element subset $U \subseteq V$ is *cyclic* if $U = \{x, y, z\}$ for pairwise distinct
$x, y, z \in V$ with $U^3 \cap r = \{(x, y, z), (y, z, x), (z, x, y)\}$. -/
def IsCyclicThreeSet {V : Type*} (r : V → V → V → Prop) (U : Set V) : Prop :=
  ∃ x y z : V, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ U = {x, y, z} ∧
    tripleRestriction r U = {(x, y, z), (y, z, x), (z, x, y)}
lemma isCyclicThreeSet_def {V : Type*} (r : V → V → V → Prop) (U : Set V) :
    IsCyclicThreeSet r U = (∃ x y z : V, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ U = {x, y, z} ∧
      tripleRestriction r U = {(x, y, z), (y, z, x), (z, x, y)}) := rfl
@[simp, grind =] lemma isCyclicThreeSet_iff {U : Set V} :
    IsCyclicThreeSet r U ↔ ∃ x y z : V, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ U = {x, y, z} ∧
      tripleRestriction r U = {(x, y, z), (y, z, x), (z, x, y)} := Iff.rfl

private lemma eq_perm_of_triple_eq {a b c x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hU : ({a, b, c} : Set V) = {x, y, z}) :
    (x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨ (x = b ∧ y = a ∧ z = c) ∨
      (x = b ∧ y = c ∧ z = a) ∨ (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a) := by
  have ⟨hx, hy, hz⟩ : x ∈ ({a, b, c} : Set V) ∧ y ∈ ({a, b, c} : Set V) ∧
      z ∈ ({a, b, c} : Set V) := by rw [hU]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> tauto

private lemma set3_eq {α : Type*} (p q s : α) : ({q, s, p} : Set α) = {p, q, s} := by
  ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
private lemma set3_rot2 {α : Type*} (p q s : α) : ({s, p, q} : Set α) = {p, q, s} := by
  ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Characterization of `IsSymmetricThreeSet` on $\{a, b, c\}$ for pairwise distinct $a, b, c$. -/
theorem isSymmetricThreeSet_insert_iff {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    IsSymmetricThreeSet r {a, b, c} ↔
      tripleRestriction r {a, b, c} = {(a, b, c), (c, b, a)} ∨
        tripleRestriction r {a, b, c} = {(a, c, b), (b, c, a)} ∨
        tripleRestriction r {a, b, c} = {(b, a, c), (c, a, b)} := by
  refine ⟨fun ⟨x, y, z, hxy, hyz, hxz, hU, htr⟩ ↦ ?_, fun h ↦
    h.elim (fun h ↦ ⟨a, b, c, hab, hbc, hac, rfl, h⟩) fun h ↦
      h.elim (fun h ↦ ⟨a, c, b, hac, hbc.symm, hab, by ext t; simp; tauto, h⟩)
        (fun h ↦ ⟨b, a, c, hab.symm, hac, hbc, by ext t; simp; tauto, h⟩)⟩
  rcases eq_perm_of_triple_eq hxy hyz hxz hU with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl htr
  · exact Or.inr (Or.inl htr)
  · exact Or.inr (Or.inr htr)
  · exact Or.inr (Or.inl (htr.trans (Set.pair_comm _ _)))
  · exact Or.inr (Or.inr (htr.trans (Set.pair_comm _ _)))
  · exact Or.inl (htr.trans (Set.pair_comm _ _))

/-- Characterization of `IsCyclicThreeSet` on $\{a, b, c\}$ for pairwise distinct $a, b, c$. -/
theorem isCyclicThreeSet_insert_iff {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    IsCyclicThreeSet r {a, b, c} ↔
      tripleRestriction r {a, b, c} = {(a, b, c), (b, c, a), (c, a, b)} ∨
        tripleRestriction r {a, b, c} = {(a, c, b), (c, b, a), (b, a, c)} := by
  refine ⟨fun ⟨x, y, z, hxy, hyz, hxz, hU, htr⟩ ↦ ?_, fun h ↦
    h.elim (fun h ↦ ⟨a, b, c, hab, hbc, hac, rfl, h⟩)
      (fun h ↦ ⟨a, c, b, hac, hbc.symm, hab, by ext t; simp; tauto, h⟩)⟩
  rcases eq_perm_of_triple_eq hxy hyz hxz hU with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl htr
  · exact Or.inr htr
  · exact Or.inr (htr.trans (set3_rot2 _ _ _))
  · exact Or.inl (htr.trans (set3_eq _ _ _))
  · exact Or.inl (htr.trans (set3_rot2 _ _ _))
  · exact Or.inr (htr.trans (set3_eq _ _ _))

/-- No subset $U \subseteq V$ is simultaneously a symmetric 3-set and a cyclic 3-set. -/
theorem not_isCyclicThreeSet_of_isSymmetricThreeSet {U : Set V} (hs : IsSymmetricThreeSet r U) :
    ¬ IsCyclicThreeSet r U := by
  rintro ⟨x, y, z, _, hyz, _, _, hcyc⟩; obtain ⟨u, v, w, _, _, _, _, hsym⟩ := hs
  have heq := hsym.symm.trans hcyc
  have h1 : (x, y, z) ∈ ({(u, v, w), (w, v, u)} : Set (V × V × V)) := heq ▸ Set.mem_insert _ _
  have h2 : (y, z, x) ∈ ({(u, v, w), (w, v, u)} : Set (V × V × V)) :=
    heq ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2
  exact hyz ((h1.elim (fun h ↦ h.2.1) (fun h ↦ h.2.1)).trans
    (h2.elim (fun h ↦ h.2.1) (fun h ↦ h.2.1)).symm)

/-- Under **B, C, D, F**, every 3-set `{a, b, c}` of distinct points is symmetric xor cyclic. -/
theorem isSymmetricThreeSet_xor_isCyclicThreeSet (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) {a b c : V} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) :
    Xor (IsSymmetricThreeSet r {a, b, c}) (IsCyclicThreeSet r {a, b, c}) := by
  suffices hdisj : IsSymmetricThreeSet r {a, b, c} ∨ IsCyclicThreeSet r {a, b, c} by
    exact hdisj.imp (fun hs ↦ ⟨hs, not_isCyclicThreeSet_of_isSymmetricThreeSet hs⟩)
      (fun hcyc ↦ ⟨hcyc, fun hs ↦ not_isCyclicThreeSet_of_isSymmetricThreeSet hs hcyc⟩)
  have hstep {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (huvw : r u v w)
      (hU : ({a, b, c} : Set V) = {u, v, w}) :
      IsSymmetricThreeSet r {a, b, c} ∨ IsCyclicThreeSet r {a, b, c} :=
    hU ▸ (tripleRestriction_eq_pair_or_cycle_of_cdf hc hd hf huvw).imp
      (fun hp ↦ ⟨_, _, _, huv, hvw, huw, rfl, hp⟩) (fun hcy ↦ ⟨_, _, _, huv, hvw, huw, rfl, hcy⟩)
  rcases hb.total hab hbc hac with h | h | h | h | h | h
  · exact hstep hab hbc hac h rfl
  · exact hstep hac hbc.symm hab h (by ext t; simp; tauto)
  · exact hstep hab.symm hac hbc h (by ext t; simp; tauto)
  · exact hstep hbc hac.symm hab.symm h (set3_eq a b c).symm
  · exact hstep hac.symm hab hbc.symm h (set3_rot2 a b c).symm
  · exact hstep hbc.symm hab.symm hac.symm h (by ext t; simp; tauto)

/-- Set-level Property **L** under **B**, **C**, **D**, and **F**. -/
theorem tripleRestriction_eq_pair_or_cycle_of_bcdf (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) {a b c : V} (habc : r a b c) :
    tripleRestriction r {a, b, c} = {(a, b, c), (c, b, a)} ∨
      tripleRestriction r {a, b, c} = {(a, b, c), (b, c, a), (c, a, b)} := by
  obtain ⟨hab, hbc, hac⟩ := hd.pairwise_ne habc
  have hm : (a, b, c) ∈ tripleRestriction r {a, b, c} := by simp [habc]
  rcases isSymmetricThreeSet_xor_isCyclicThreeSet hb hc hd hf hab hbc hac with ⟨hs, -⟩ | ⟨hcy, -⟩
  · rcases (isSymmetricThreeSet_insert_iff hab hbc hac).mp hs with h | h | h
    · exact Or.inl h
    all_goals rw [h] at hm; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq] at hm; tauto
  · rcases (isCyclicThreeSet_insert_iff hab hbc hac).mp hcy with h | h
    · exact Or.inr h
    · rw [h] at hm; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hm
      tauto

/-- Dual Postulate **C'** (`IsLeftAsymm`) under **B**, **C**, **D**, and **F**. -/
theorem isLeftAsymm_of_bcdf (hb : IsTripleTotal r) (hc : IsRightAsymm r) (hd : IsStrictTriple r)
    (hf : IsFlipOrShift r) : IsLeftAsymm r := by
  intro a b c habc hbac; obtain ⟨hab, hbc, hac⟩ := hd.pairwise_ne habc
  have hm : (b, a, c) ∈ tripleRestriction r {a, b, c} := by simp [hbac]
  rcases tripleRestriction_eq_pair_or_cycle_of_bcdf hb hc hd hf habc with h | h <;>
    (rw [h] at hm; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hm;
      tauto)

/-- Under **B**, **C**, **D**, and **F**, endpoint symmetry **A** holds iff no 3-set is cyclic. -/
theorem isSymmetricEnds_iff_not_exists_isCyclicThreeSet (hb : IsTripleTotal r)
    (hc : IsRightAsymm r) (hd : IsStrictTriple r) (hf : IsFlipOrShift r) :
    IsSymmetricEnds r ↔ ¬ ∃ U : Set V, IsCyclicThreeSet r U := by
  rw [isSymmetricEnds_iff]
  refine ⟨fun ha ⟨U, x, y, z, hxy, hyz, hxz, hU, htr⟩ ↦ ?_, fun hno a b c habc ↦ ?_⟩
  · subst hU
    have hxyz : r x y z := (mem_tripleRestriction_iff.mp (htr ▸ Set.mem_insert _ _)).2.2.2
    have hm : (z, y, x) ∈ tripleRestriction r {x, y, z} := by simp [ha hxyz]
    rw [htr] at hm; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hm
    tauto
  · obtain ⟨hab, hbc, hac⟩ := hd.pairwise_ne habc
    exact (tripleRestriction_eq_pair_or_cycle_of_bcdf hb hc hd hf habc).elim
      (fun hpair ↦ (mem_tripleRestriction_iff.mp
        (hpair ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))).2.2.2)
      (fun hcyc ↦ (hno ⟨{a, b, c}, a, b, c, hab, hbc, hac, rfl, hcyc⟩).elim)

/-- Postulate **2** (`IsInnerRightTrans`) derived from **C**, **D**, **F**, and **9**. -/
theorem isInnerRightTrans_of_cdf9 (hc : IsRightAsymm r) (hd : IsStrictTriple r)
    (hf : IsFlipOrShift r) (h9 : IsPointSplit r) : IsInnerRightTrans r := by
  have hc' := isLeftAsymm_of_cdf hc hd hf
  exact fun _ _ _ _ habc hbxc ↦
    (h9.point_split (hd.ne_left hbxc).symm habc).resolve_right (hc'.asymm hbxc)

private def HasCyclicOrbit (r : V → V → V → Prop) (a b c : V) : Prop :=
  (r a b c ∧ r b c a ∧ r c a b) ∨ (r a c b ∧ r c b a ∧ r b a c)
private lemma HasCyclicOrbit.swap12 {a b c : V} (h : HasCyclicOrbit r a b c) :
    HasCyclicOrbit r b a c :=
  h.elim (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h2, h3, h1⟩) (fun ⟨h1, h2, h3⟩ ↦ Or.inl ⟨h3, h1, h2⟩)
private lemma HasCyclicOrbit.swap23 {a b c : V} (h : HasCyclicOrbit r a b c) :
    HasCyclicOrbit r a c b := h.symm
private lemma HasCyclicOrbit.rot {a b c : V} (h : HasCyclicOrbit r a b c) :
    HasCyclicOrbit r b c a := h.swap12.swap23
private lemma mem_pair_iff_rel {u v w : V} {U : Set V}
    (h : tripleRestriction r U = {(u, v, w), (w, v, u)}) : r u v w ∧ r w v u :=
  ⟨(mem_tripleRestriction_iff.mp (h ▸ Set.mem_insert _ _)).2.2.2,
    (mem_tripleRestriction_iff.mp (h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))).2.2.2⟩
private lemma mem_cycle_iff_rel {u v w : V} {U : Set V}
    (h : tripleRestriction r U = {(u, v, w), (v, w, u), (w, u, v)}) :
    r u v w ∧ r v w u ∧ r w u v :=
  ⟨(mem_tripleRestriction_iff.mp (h ▸ Set.mem_insert _ _)).2.2.2,
    (mem_tripleRestriction_iff.mp (h ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))).2.2.2,
    (mem_tripleRestriction_iff.mp
      (h ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))).2.2.2⟩

private lemma hasCyclicOrbit_step_dir (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h9 : IsPointSplit r) {a b c x : V}
    (habc : r a b c) (hbca : r b c a) (hcab : r c a b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hxc : x ≠ c) : HasCyclicOrbit r a b x := by
  have hc' := isLeftAsymm_of_cdf hc hd hf; have h2 := isInnerRightTrans_of_cdf9 hc hd hf h9
  have h3 := isInnerMidTrans_of_bcdf2 hb hc hd hf h2
  have h2' := isInnerLeftTrans_of_bcdf2 hb hc hd hf h2
  have h3' := isInnerShiftTrans_of_bcdf2 hb hc hd hf h2
  obtain ⟨hab, hbc, hac⟩ := hd.pairwise_ne habc
  have heq1 := h9.point_split hxb habc; have heq3 := h9.point_split hxa hcab
  rcases isSymmetricThreeSet_xor_isCyclicThreeSet hb hc hd hf hab hxb.symm hxa.symm with
    ⟨hs, -⟩ | ⟨hcy, -⟩
  · exfalso
    rcases (isSymmetricThreeSet_insert_iff hab hxb.symm hxa.symm).mp hs with h | h | h
    · obtain ⟨habx, hxba⟩ := mem_pair_iff_rel h
      have hcax : r c a x := heq3.resolve_right (hc.asymm hxba)
      have hxbc : r x b c := (h9.point_split hbc.symm hxba).resolve_right (hc.asymm hcab)
      exact (symm_or_cyclic_of_cdf hc hd hf (h3.inner_mid_trans hxba hbca)).elim
        (fun h ↦ h.2.2.2.1 hcax) (fun h ↦ hc.asymm habx (h2.inner_right_trans h.2.1 hxbc))
    · obtain ⟨haxb, hbxa⟩ := mem_pair_iff_rel h
      exact (h9.point_split hxc.symm hbxa).elim
        (fun hbxc ↦ hc'.asymm hbxc (heq1.resolve_left (hc.asymm haxb)))
        (fun hcxa ↦ hc.asymm hcxa (heq3.resolve_right (hc'.asymm haxb)))
    · obtain ⟨hbax, hxab⟩ := mem_pair_iff_rel h
      have hxbc : r x b c := heq1.resolve_left (hc'.asymm hbax)
      have hcax : r c a x := (h9.point_split hac.symm hbax).resolve_left (hc.asymm hbca)
      exact (symm_or_cyclic_of_cdf hc hd hf hxbc).elim
        (fun h ↦ h.2.2.2.1 (h2'.inner_left_trans hbax hbca))
        (fun h ↦ hc'.asymm (h3'.inner_shift_trans h.2.1 hcax) hxab)
  · exact ((isCyclicThreeSet_insert_iff hab hxb.symm hxa.symm).mp hcy).imp
      mem_cycle_iff_rel mem_cycle_iff_rel

private lemma hasCyclicOrbit_step (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h9 : IsPointSplit r) {a b c x : V}
    (horb : HasCyclicOrbit r a b c) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    HasCyclicOrbit r a b x :=
  horb.elim (fun ⟨h1, h2, h3⟩ ↦ hasCyclicOrbit_step_dir hb hc hd hf h9 h1 h2 h3 hxa hxb hxc)
    (fun ⟨h1, h2, h3⟩ ↦ (hasCyclicOrbit_step_dir hb hc hd hf h9 h3 h1 h2 hxb hxa hxc).swap12)

/-- Global dichotomy under **B**, **C**, **D**, **F**, and **9**: $r$ satisfies **A** or **E**. -/
theorem isSymmetricEnds_or_isCyclicShift_of_bcdf9 (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h9 : IsPointSplit r) :
    IsSymmetricEnds r ∨ IsCyclicShift r := by
  classical
  by_cases hcyc : ∃ U : Set V, IsCyclicThreeSet r U
  · refine Or.inr (fun p q s hpqs ↦ ?_)
    obtain ⟨U, a, b, c, _, _, _, hU, htr⟩ := hcyc; subst hU
    have horb0 : HasCyclicOrbit r a b c := Or.inl (mem_cycle_iff_rel htr)
    obtain ⟨hpq, hqs, hps⟩ := hd.pairwise_ne hpqs
    obtain ⟨v₁, w₁, horb1⟩ : ∃ v₁ w₁ : V, HasCyclicOrbit r p v₁ w₁ := by
      rcases eq_or_ne p a with rfl | hpa; · exact ⟨b, c, horb0⟩
      rcases eq_or_ne p b with rfl | hpb; · exact ⟨a, c, horb0.swap12⟩
      rcases eq_or_ne p c with rfl | hpc; · exact ⟨a, b, horb0.rot.rot⟩
      exact ⟨a, b, (hasCyclicOrbit_step hb hc hd hf h9 horb0 hpa hpb hpc).rot.rot⟩
    obtain ⟨w₂, horb2⟩ : ∃ w₂ : V, HasCyclicOrbit r p q w₂ := by
      rcases eq_or_ne q v₁ with rfl | hqv; · exact ⟨w₁, horb1⟩
      rcases eq_or_ne q w₁ with rfl | hqw; · exact ⟨v₁, horb1.swap23⟩
      exact ⟨v₁, (hasCyclicOrbit_step hb hc hd hf h9 horb1 hpq.symm hqv hqw).swap23⟩
    have horb3 : HasCyclicOrbit r p q s := by
      rcases eq_or_ne s w₂ with rfl | hsw; · exact horb2
      exact hasCyclicOrbit_step hb hc hd hf h9 horb2 hps.symm hqs.symm hsw
    exact horb3.elim (fun h ↦ h.2.1) (fun h ↦ (hc.asymm hpqs h.1).elim)
  · exact Or.inl ((isSymmetricEnds_iff_not_exists_isCyclicThreeSet hb hc hd hf).mpr hcyc)

/-- Under **B**, **C**, **D**, **F**, and **9**, $r$ is a betweenness or strict cycle order. -/
theorem isBetweenness_or_isStrictCycleOrder_of_bcdf9 (hb : IsTripleTotal r) (hc : IsRightAsymm r)
    (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h9 : IsPointSplit r) :
    IsBetweenness r ∨ IsStrictCycleOrder r :=
  (isSymmetricEnds_or_isCyclicShift_of_bcdf9 hb hc hd hf h9).imp
    (fun ha ↦ isBetweenness_iff_isPointSplit.mpr ⟨ha, hb, hc, hd, h9⟩)
    (fun he ↦ isStrictCycleOrder_iff_isPointSplit.mpr ⟨hb, hc, hd, he, h9⟩)
/-- Under **B**, **C**, **D**, **F**, and **9**, $r$ is a pre-betweenness or strict cycle order. -/
theorem isPreBetweenness_or_isStrictCycleOrder_of_bcdf9 (hb : IsTripleTotal r)
    (hc : IsRightAsymm r) (hd : IsStrictTriple r) (hf : IsFlipOrShift r) (h9 : IsPointSplit r) :
    IsPreBetweenness r ∨ IsStrictCycleOrder r :=
  (isBetweenness_or_isStrictCycleOrder_of_bcdf9 hb hc hd hf h9).imp_left
    IsBetweenness.isPreBetweenness

/-- `zmodCycleOrder 3` satisfies **B, C, D, F, 9**, refuting unguarded **9** at $x = b = 1$. -/
theorem not_unrestricted_axiom9_zmodCycleOrder_three :
    IsTripleTotal (zmodCycleOrder 3) ∧ IsRightAsymm (zmodCycleOrder 3) ∧
      IsStrictTriple (zmodCycleOrder 3) ∧ IsFlipOrShift (zmodCycleOrder 3) ∧
      IsPointSplit (zmodCycleOrder 3) ∧
      ¬ (∀ a b c x : ZMod 3,
          zmodCycleOrder 3 a b c → zmodCycleOrder 3 a b x ∨ zmodCycleOrder 3 x b c) := by
  have hc3 := isStrictCycleOrder_zmodCycleOrder 3
  exact ⟨hc3.isTripleTotal, hc3.isRightAsymm, hc3.isStrictTriple,
    isFlipOrShift_of_isCyclicShift hc3.isCyclicShift, hc3.isPointSplit, fun hall ↦
      (hall 0 1 2 1 zmodCycleOrder_three_zero_one_two).elim
        hc3.isStrictTriple.not_self_right hc3.isStrictTriple.not_self_left⟩

private def listRel {n : ℕ} (L : List (Fin n × Fin n × Fin n)) (a b c : Fin n) : Prop :=
  (a, b, c) ∈ L
private instance instDecidableListRel {n : ℕ} (L : List (Fin n × Fin n × Fin n)) (a b c : Fin n) :
    Decidable (listRel L a b c) := by unfold listRel; infer_instance
private abbrev rNoC : Fin 3 → Fin 3 → Fin 3 → Prop := listRel [(0, 1, 2), (1, 2, 0), (0, 2, 1)]
private abbrev rNoD : Fin 3 → Fin 3 → Fin 3 → Prop := listRel [(0, 1, 0), (0, 1, 2), (2, 1, 0)]
private abbrev rNoF : Fin 3 → Fin 3 → Fin 3 → Prop := listRel [(0, 1, 2)]
private abbrev rNo2 : Fin 4 → Fin 4 → Fin 4 → Prop :=
  listRel [(1, 0, 2), (2, 0, 1), (1, 0, 3), (3, 0, 1), (2, 0, 3), (3, 0, 2), (2, 1, 3), (3, 1, 2)]
private abbrev rNo9 : Fin 4 → Fin 4 → Fin 4 → Prop :=
  listRel [(0, 1, 2), (2, 1, 0), (0, 3, 2), (2, 3, 0), (1, 0, 3), (3, 0, 1), (1, 2, 3), (3, 2, 1)]

private lemma not_isTripleTotal_bot_fin3 : ¬ IsTripleTotal (⊥ : Fin 3 → Fin 3 → Fin 3 → Prop) :=
  fun hb ↦ by
    have h := hb.total (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide) (by decide) (by decide)
    exact h.elim id fun h ↦ h.elim id fun h ↦ h.elim id fun h ↦ h.elim id fun h ↦ h.elim id id

private lemma rNoC_props : IsTripleTotal rNoC ∧ ¬ IsRightAsymm rNoC ∧ IsStrictTriple rNoC ∧
    IsFlipOrShift rNoC ∧ IsInnerRightTrans rNoC ∧ IsPointSplit rNoC := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [isTripleTotal_iff, isRightAsymm_iff,
    isStrictTriple_iff, isFlipOrShift_iff, isInnerRightTrans_iff, isPointSplit_iff] <;> decide
private lemma rNoD_props : IsTripleTotal rNoD ∧ IsRightAsymm rNoD ∧ ¬ IsStrictTriple rNoD ∧
    IsFlipOrShift rNoD ∧ IsInnerRightTrans rNoD ∧ IsPointSplit rNoD := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [isTripleTotal_iff, isRightAsymm_iff,
    isStrictTriple_iff, isFlipOrShift_iff, isInnerRightTrans_iff, isPointSplit_iff] <;> decide
private lemma rNoF_props : IsTripleTotal rNoF ∧ IsRightAsymm rNoF ∧ IsStrictTriple rNoF ∧
    ¬ IsFlipOrShift rNoF ∧ IsInnerRightTrans rNoF ∧ IsPointSplit rNoF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [isTripleTotal_iff, isRightAsymm_iff,
    isStrictTriple_iff, isFlipOrShift_iff, isInnerRightTrans_iff, isPointSplit_iff] <;> decide

/-- Complete axiom independence of `{B, C, D, F, 2}` via concrete models on `Fin 3` and `Fin 4`. -/
theorem independence_bcdf2 :
    (∃ r : Fin 3 → Fin 3 → Fin 3 → Prop, ¬ IsTripleTotal r ∧ IsRightAsymm r ∧
      IsStrictTriple r ∧ IsFlipOrShift r ∧ IsInnerRightTrans r) ∧
    (∃ r : Fin 3 → Fin 3 → Fin 3 → Prop, IsTripleTotal r ∧ ¬ IsRightAsymm r ∧
      IsStrictTriple r ∧ IsFlipOrShift r ∧ IsInnerRightTrans r) ∧
    (∃ r : Fin 3 → Fin 3 → Fin 3 → Prop, IsTripleTotal r ∧ IsRightAsymm r ∧
      ¬ IsStrictTriple r ∧ IsFlipOrShift r ∧ IsInnerRightTrans r) ∧
    (∃ r : Fin 3 → Fin 3 → Fin 3 → Prop, IsTripleTotal r ∧ IsRightAsymm r ∧
      IsStrictTriple r ∧ ¬ IsFlipOrShift r ∧ IsInnerRightTrans r) ∧
    (∃ r : Fin 4 → Fin 4 → Fin 4 → Prop, IsTripleTotal r ∧ IsRightAsymm r ∧
      IsStrictTriple r ∧ IsFlipOrShift r ∧ ¬ IsInnerRightTrans r) := by
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := rNoC_props; obtain ⟨d1, d2, d3, d4, d5, -⟩ := rNoD_props
  obtain ⟨f1, f2, f3, f4, f5, -⟩ := rNoF_props
  refine ⟨⟨⊥, not_isTripleTotal_bot_fin3, fun _ _ _ h _ ↦ h, fun _ _ _ h ↦ h.elim,
      fun _ _ _ h ↦ h.elim, fun _ _ _ _ h _ ↦ h⟩,
    ⟨rNoC, c1, c2, c3, c4, c5⟩, ⟨rNoD, d1, d2, d3, d4, d5⟩, ⟨rNoF, f1, f2, f3, f4, f5⟩,
    ⟨rNo2, ?_, ?_, ?_, ?_, fun h2 ↦ absurd
      (h2.inner_right_trans (a := 2) (b := 1) (c := 3) (x := 0) (by decide) (by decide))
      (by decide)⟩⟩
  all_goals simp only [isTripleTotal_iff, isRightAsymm_iff, isStrictTriple_iff, isFlipOrShift_iff]
  all_goals decide

/-- Complete axiom independence of `{B, C, D, F, 9}` (`Fin 4` witness also satisfying **2**). -/
theorem independence_bcdf9 :
    (∃ r : Fin 3 → Fin 3 → Fin 3 → Prop, ¬ IsTripleTotal r ∧ IsRightAsymm r ∧
      IsStrictTriple r ∧ IsFlipOrShift r ∧ IsPointSplit r) ∧
    (∃ r : Fin 3 → Fin 3 → Fin 3 → Prop, IsTripleTotal r ∧ ¬ IsRightAsymm r ∧
      IsStrictTriple r ∧ IsFlipOrShift r ∧ IsPointSplit r) ∧
    (∃ r : Fin 3 → Fin 3 → Fin 3 → Prop, IsTripleTotal r ∧ IsRightAsymm r ∧
      ¬ IsStrictTriple r ∧ IsFlipOrShift r ∧ IsPointSplit r) ∧
    (∃ r : Fin 3 → Fin 3 → Fin 3 → Prop, IsTripleTotal r ∧ IsRightAsymm r ∧
      IsStrictTriple r ∧ ¬ IsFlipOrShift r ∧ IsPointSplit r) ∧
    (∃ r : Fin 4 → Fin 4 → Fin 4 → Prop, IsTripleTotal r ∧ IsRightAsymm r ∧
      IsStrictTriple r ∧ IsFlipOrShift r ∧ IsInnerRightTrans r ∧ ¬ IsPointSplit r) := by
  obtain ⟨c1, c2, c3, c4, -, c6⟩ := rNoC_props; obtain ⟨d1, d2, d3, d4, -, d6⟩ := rNoD_props
  obtain ⟨f1, f2, f3, f4, -, f6⟩ := rNoF_props
  refine ⟨⟨⊥, not_isTripleTotal_bot_fin3, fun _ _ _ h _ ↦ h, fun _ _ _ h ↦ h.elim,
      fun _ _ _ h ↦ h.elim, fun _ _ _ _ _ h ↦ h.elim⟩,
    ⟨rNoC, c1, c2, c3, c4, c6⟩, ⟨rNoD, d1, d2, d3, d4, d6⟩, ⟨rNoF, f1, f2, f3, f4, f6⟩,
    ⟨rNo9, ?_, ?_, ?_, ?_, ?_, fun h9 ↦
      (h9.point_split (a := 0) (b := 1) (c := 2) (x := 3) (by decide) (by decide)).elim
        (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))⟩⟩
  · rw [isTripleTotal_iff]; decide
  · rw [isRightAsymm_iff]; decide
  · rw [isStrictTriple_iff]; decide
  · rw [isFlipOrShift_iff]; decide
  · rw [isInnerRightTrans_iff]; intro a
    match a with | 0 => decide | 1 => decide | 2 => decide | 3 => decide

end

end Papers.arxiv_2509_11956
