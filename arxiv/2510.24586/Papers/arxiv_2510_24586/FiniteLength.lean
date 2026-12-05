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

public import Papers.arxiv_2510_24586.ComplOperator
public import Mathlib.Order.WellFounded
public import Mathlib.Order.OrderIsoNat

/-!
# Finite-Length Complemented Posets, Theorem 3.7, and Generalized De Morgan Laws

Section 3 (Part 2) of Michal Botur, Ivan Chajda, and Helmut Länger, *Operators on complemented
posets* (`arXiv:2510.24586`): posets of finite length, extremal-cone properties of $\mathrm{Max}$
and $\mathrm{Min}$, Lemma 3.6, Theorem 3.7, the 18-element counterexample `Fig7Poset`, Lemma 3.9
on the failure of the generalized De Morgan laws, and the 10-element example `Fig8Poset`.

## Main declarations

- `IsFiniteLengthPoset`, `isFiniteLengthPoset_of_finite`,
  `isFiniteLengthPoset_iff_wellFoundedLT_and_wellFoundedGT`,
  `maxSet_nonempty`, `minSet_nonempty`, `setLe₁_self_maxSet`, `minSet_setLe₂_self`,
  `upperCone_maxSet`, `lowerCone_minSet`: finite-length posets and extremal-cone laws.
- `maxSet_setLe₁_maxSet`, `maxSet_lowerCone_setLe₁`, `minSet_setLe₂_minSet`,
  `minSet_upperCone_setLe₂`, `lemma3_6`: Lemma 3.6 (`\label{lem1}`).
- `ComplAntiStrong`, `ComplAntiLe₁`, `ComplAntiLe₂`, `SubDeMorganJoinLe₁`,
  `SubDeMorganMeetLe₂`, `theorem3_7`: Theorem 3.7 (`\label{th2}`).
- `Fig7Poset`, `fig7Poset_isComplemented`, `fig7Poset_complElem_f`, `fig7Poset_complElem_k`,
  `fig7Poset_not_setLe_complElem`, `fig7Poset_not_setLe₁_complElem`,
  `fig7Poset_not_setLe₂_complElem`: Example 3.8 (Fig. 7).
- `not_generalized_deMorgan_join`, `not_generalized_deMorgan_meet`, `lemma3_9`: Lemma 3.9.
- `Fig8Poset`, `fig8Poset_isComplemented`, `fig8Poset_complElem_a`,
  `fig8Poset_deMorgan_join_counterexample`, `fig8Poset_deMorgan_meet_counterexample`:
  Example 3.10 (Fig. 8).

## Source correspondence

`Bot_Cha_Lae_Operators_on_complemented_posets.tex`
(`arXiv:2510.24586`, Section 3, lines 532–728):
- Line 532: `IsFiniteLengthPoset` and extremal-cone laws (`maxSet_nonempty`, `minSet_nonempty`,
  `upperCone_maxSet`, `lowerCone_minSet`, `setLe₁_self_maxSet`, `minSet_setLe₂_self`).
- Lines 534–544 (`\label{lem1}`): `lemma3_6`.
- Lines 548–573 (`\label{th2}`): `theorem3_7`.
- Lines 577–648 (Fig. 7): `Fig7Poset` and failure of (i)–(iii) of Theorem 3.7.
- Lines 652–671: `lemma3_9` (failure of generalized De Morgan laws).
- Lines 673–728 (Fig. 8): `Fig8Poset` and explicit De Morgan counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2510_24586

/-! ### Finite-length posets and extremal-cone laws -/

section FiniteLengthBasics

/-- A partial order `P` is *of finite length* if every chain in `P` is finite (equivalently, `P`
has no infinite chains). -/
def IsFiniteLengthPoset (P : Type*) [PartialOrder P] : Prop :=
  ∀ C : Set P, IsChain (· ≤ ·) C → C.Finite

theorem isFiniteLengthPoset_def (P : Type*) [PartialOrder P] :
    IsFiniteLengthPoset P = ∀ C : Set P, IsChain (· ≤ ·) C → C.Finite := rfl

@[simp, grind =] lemma isFiniteLengthPoset_iff (P : Type*) [PartialOrder P] :
    IsFiniteLengthPoset P ↔ ∀ C : Set P, IsChain (· ≤ ·) C → C.Finite := Iff.rfl

/-- Every finite partial order has finite length. -/
theorem isFiniteLengthPoset_of_finite (P : Type*) [PartialOrder P] [Finite P] :
    IsFiniteLengthPoset P :=
  fun C _ ↦ Set.toFinite C

private lemma isChain_range_of_strictMono {P : Type*} [PartialOrder P] {f : ℕ → P}
    (hf : StrictMono f) : IsChain (· ≤ ·) (Set.range f) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
  rcases le_total m n with hmn | hnm
  · exact Or.inl (hf.monotone hmn)
  · exact Or.inr (hf.monotone hnm)

private lemma isChain_range_of_strictAnti {P : Type*} [PartialOrder P] {f : ℕ → P}
    (hf : StrictAnti f) : IsChain (· ≤ ·) (Set.range f) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
  rcases le_total m n with hmn | hnm
  · exact Or.inr (hf.antitone hmn)
  · exact Or.inl (hf.antitone hnm)

private noncomputable def shrinkChainAux {P : Type*} [PartialOrder P] {C : Set P}
    (hmin : ∀ S : Set P, S ⊆ C → S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, m ≤ x)
    (hinf : C.Infinite) : ℕ → {S : Set P // S ⊆ C ∧ S.Infinite}
  | 0 => ⟨C, Set.Subset.rfl, hinf⟩
  | n + 1 =>
    let prev := shrinkChainAux hmin hinf n
    let m := Classical.choose (hmin prev.1 prev.2.1 prev.2.2.nonempty)
    ⟨prev.1 \ {m}, Set.sdiff_subset.trans prev.2.1, prev.2.2.sdiff (Set.finite_singleton m)⟩

private lemma isFiniteLengthPoset_of_wf {P : Type*} [PartialOrder P]
    (hwfLT : WellFoundedLT P) (hwfGT : WellFoundedGT P) : IsFiniteLengthPoset P := by
  intro C hC
  by_contra hinf
  have hmin : ∀ S : Set P, S ⊆ C → S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, m ≤ x := by
    intro S hSC hSne
    obtain ⟨m, hmS, hmmin⟩ := WellFounded.wellFoundedLT_iff_exists_minimal.mp hwfLT S hSne
    refine ⟨m, hmS, fun x hxS ↦ ?_⟩
    rcases eq_or_ne m x with rfl | hne
    · exact le_rfl
    · rcases hC (hSC hmS) (hSC hxS) hne with hmx | hxm
      · exact hmx
      · exact hmmin hxS hxm
  let acc := shrinkChainAux hmin hinf
  let seq : ℕ → P := fun n ↦
    Classical.choose (hmin (acc n).1 (acc n).2.1 (acc n).2.2.nonempty)
  have hseq_mem : ∀ n : ℕ, seq n ∈ (acc n).1 := fun n ↦
    (Classical.choose_spec (hmin (acc n).1 (acc n).2.1 (acc n).2.2.nonempty)).1
  have hseq_least : ∀ n : ℕ, ∀ x ∈ (acc n).1, seq n ≤ x := fun n ↦
    (Classical.choose_spec (hmin (acc n).1 (acc n).2.1 (acc n).2.2.nonempty)).2
  have hseq_strict : StrictMono seq := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have hmem1 : seq (n + 1) ∈ (acc n).1 \ {seq n} := hseq_mem (n + 1)
    exact lt_of_le_of_ne (hseq_least n (seq (n + 1)) hmem1.1)
      (Ne.symm (Set.mem_singleton_iff.not.mp hmem1.2))
  obtain ⟨N, hN⟩ :=
    wellFoundedGT_iff_monotone_chain_condition.mp hwfGT ⟨seq, hseq_strict.monotone⟩
  exact (hseq_strict (Nat.lt_succ_self N)).ne (hN (N + 1) (Nat.le_succ N))

private noncomputable def descendSeqAux {P : Type*} [PartialOrder P] {s : Set P}
    (hs : s.Nonempty) (hstep : ∀ x ∈ s, ∃ y ∈ s, y < x) : ℕ → {x : P // x ∈ s}
  | 0 => ⟨Classical.choose hs, Classical.choose_spec hs⟩
  | n + 1 =>
    let prev := descendSeqAux hs hstep n
    ⟨Classical.choose (hstep prev.1 prev.2), (Classical.choose_spec (hstep prev.1 prev.2)).1⟩

private lemma wellFoundedLT_of_isFiniteLengthPoset_aux {P : Type*} [PartialOrder P]
    (hfl : IsFiniteLengthPoset P) : WellFoundedLT P := by
  refine WellFounded.wellFounded_iff_has_min.mpr fun s hs ↦ ?_
  by_contra hnomin
  push Not at hnomin
  have hstep : ∀ x ∈ s, ∃ y ∈ s, y < x := hnomin
  let seq : ℕ → P := fun n ↦ (descendSeqAux hs hstep n).1
  have hstrict : StrictAnti seq := strictAnti_nat_of_succ_lt fun n ↦
    (Classical.choose_spec (hstep (descendSeqAux hs hstep n).1 (descendSeqAux hs hstep n).2)).2
  exact (Set.infinite_range_of_injective hstrict.injective)
    (hfl _ (isChain_range_of_strictAnti hstrict))

/-- A partial order `P` has finite length if and only if both `<` and `>` are well-founded on `P`
(no infinite descending or ascending chains). -/
theorem isFiniteLengthPoset_iff_wellFoundedLT_and_wellFoundedGT {P : Type*} [PartialOrder P] :
    IsFiniteLengthPoset P ↔ WellFoundedLT P ∧ WellFoundedGT P := by
  refine ⟨fun hfl ↦ ⟨wellFoundedLT_of_isFiniteLengthPoset_aux hfl, ?_⟩,
    fun ⟨hlt, hgt⟩ ↦ isFiniteLengthPoset_of_wf hlt hgt⟩
  have hflDual : IsFiniteLengthPoset Pᵒᵈ := fun C hC ↦
    hfl (OrderDual.ofDual ⁻¹' C) fun _ hx _ hy hne ↦ hC hx hy hne |>.symm
  exact wellFoundedLT_of_isFiniteLengthPoset_aux hflDual

theorem wellFoundedLT_of_isFiniteLengthPoset {P : Type*} [PartialOrder P]
    (hfl : IsFiniteLengthPoset P) : WellFoundedLT P :=
  (isFiniteLengthPoset_iff_wellFoundedLT_and_wellFoundedGT.mp hfl).1

theorem wellFoundedGT_of_isFiniteLengthPoset {P : Type*} [PartialOrder P]
    (hfl : IsFiniteLengthPoset P) : WellFoundedGT P :=
  (isFiniteLengthPoset_iff_wellFoundedLT_and_wellFoundedGT.mp hfl).2

section ExtremalConeLaws

variable {P : Type*} [PartialOrder P]

/-- Every nonempty subset `A` of a finite-length poset has a maximal element:
$\mathrm{Max}\,A \ne \emptyset$. -/
theorem maxSet_nonempty (hfl : IsFiniteLengthPoset P) {A : Set P} (hA : A.Nonempty) :
    (maxSet A).Nonempty := by
  obtain ⟨m, hmA, hmmax⟩ := WellFounded.has_min (wellFoundedGT_of_isFiniteLengthPoset hfl) A hA
  refine ⟨m, mem_maxSet_iff.mpr ⟨hmA, fun y hyA hmy ↦ ?_⟩⟩
  by_contra hne
  exact hmmax y hyA (lt_of_le_of_ne hmy (Ne.symm hne))

/-- Every nonempty subset `A` of a finite-length poset has a minimal element:
$\mathrm{Min}\,A \ne \emptyset$. -/
theorem minSet_nonempty (hfl : IsFiniteLengthPoset P) {A : Set P} (hA : A.Nonempty) :
    (minSet A).Nonempty := by
  obtain ⟨m, hmA, hmmin⟩ := WellFounded.has_min (wellFoundedLT_of_isFiniteLengthPoset hfl) A hA
  refine ⟨m, mem_minSet_iff.mpr ⟨hmA, fun y hyA hym ↦ ?_⟩⟩
  by_contra hne
  exact hmmin y hyA (lt_of_le_of_ne hym hne)

/-- In a finite-length poset, $A \le_1 \mathrm{Max}\,A$ for every subset $A \subseteq P$. -/
theorem setLe₁_self_maxSet (hfl : IsFiniteLengthPoset P) (A : Set P) :
    setLe₁ A (maxSet A) := by
  intro x hxA
  obtain ⟨m, hm⟩ := maxSet_nonempty hfl (A := {y ∈ A | x ≤ y}) ⟨x, hxA, le_rfl⟩
  rw [mem_maxSet_iff] at hm
  refine ⟨m, mem_maxSet_iff.mpr ⟨hm.1.1, fun y hyA hmy ↦ hm.2 y ⟨hyA, hm.1.2.trans hmy⟩ hmy⟩,
    hm.1.2⟩

/-- In a finite-length poset, $\mathrm{Min}\,A \le_2 A$ for every subset $A \subseteq P$. -/
theorem minSet_setLe₂_self (hfl : IsFiniteLengthPoset P) (A : Set P) :
    setLe₂ (minSet A) A := by
  intro x hxA
  obtain ⟨m, hm⟩ := minSet_nonempty hfl (A := {y ∈ A | y ≤ x}) ⟨x, hxA, le_rfl⟩
  rw [mem_minSet_iff] at hm
  refine ⟨m, mem_minSet_iff.mpr ⟨hm.1.1, fun y hyA hym ↦ hm.2 y ⟨hyA, hym.trans hm.1.2⟩ hym⟩,
    hm.1.2⟩

/-- In a finite-length poset, $U(\mathrm{Max}\,A) = U(A)$ for every subset $A \subseteq P$. -/
theorem upperCone_maxSet (hfl : IsFiniteLengthPoset P) (A : Set P) :
    upperCone (maxSet A) = upperCone A := by
  ext u
  simp only [mem_upperCone_iff, mem_maxSet_iff]
  refine ⟨fun hu x hxA ↦ ?_, fun hu x hx ↦ hu x hx.1⟩
  obtain ⟨m, hm, hxm⟩ := setLe₁_self_maxSet hfl A hxA
  exact hxm.trans (hu m (mem_maxSet_iff.mp hm))

/-- In a finite-length poset, $L(\mathrm{Min}\,A) = L(A)$ for every subset $A \subseteq P$. -/
theorem lowerCone_minSet (hfl : IsFiniteLengthPoset P) (A : Set P) :
    lowerCone (minSet A) = lowerCone A := by
  ext u
  simp only [mem_lowerCone_iff, mem_minSet_iff]
  refine ⟨fun hu x hxA ↦ ?_, fun hu x hx ↦ hu x hx.1⟩
  obtain ⟨m, hm, hmx⟩ := minSet_setLe₂_self hfl A hxA
  exact (hu m (mem_minSet_iff.mp hm)).trans hmx

end ExtremalConeLaws

end FiniteLengthBasics

/-! ### Lemma 3.6 -/

section Lemma36

variable {P : Type*} [PartialOrder P]

/-- Lemma 3.6 (i), part 1: if $A \subseteq B$ in a finite-length poset, then
$\mathrm{Max}\,A \le_1 \mathrm{Max}\,B$. -/
theorem maxSet_setLe₁_maxSet (hfl : IsFiniteLengthPoset P) {A B : Set P} (hAB : A ⊆ B) :
    setLe₁ (maxSet A) (maxSet B) :=
  fun _ hx ↦ setLe₁_self_maxSet hfl B (hAB (mem_maxSet_iff.mp hx).1)

/-- Lemma 3.6 (i), part 2: if $A \subseteq B$ in a finite-length poset, then
$\mathrm{Max}\,L(B) \le_1 \mathrm{Max}\,L(A)$. -/
theorem maxSet_lowerCone_setLe₁ (hfl : IsFiniteLengthPoset P) {A B : Set P} (hAB : A ⊆ B) :
    setLe₁ (maxSet (lowerCone B)) (maxSet (lowerCone A)) :=
  maxSet_setLe₁_maxSet hfl fun _ hx _ ha ↦ hx (hAB ha)

/-- Lemma 3.6 (ii), part 1: if $A \subseteq B$ in a finite-length poset, then
$\mathrm{Min}\,B \le_2 \mathrm{Min}\,A$. -/
theorem minSet_setLe₂_minSet (hfl : IsFiniteLengthPoset P) {A B : Set P} (hAB : A ⊆ B) :
    setLe₂ (minSet B) (minSet A) :=
  fun _ hx ↦ minSet_setLe₂_self hfl B (hAB (mem_minSet_iff.mp hx).1)

/-- Lemma 3.6 (ii), part 2: if $A \subseteq B$ in a finite-length poset, then
$\mathrm{Min}\,U(A) \le_2 \mathrm{Min}\,U(B)$. -/
theorem minSet_upperCone_setLe₂ (hfl : IsFiniteLengthPoset P) {A B : Set P} (hAB : A ⊆ B) :
    setLe₂ (minSet (upperCone A)) (minSet (upperCone B)) :=
  minSet_setLe₂_minSet hfl fun _ hx _ ha ↦ hx (hAB ha)

/-- **Lemma 3.6** (`\label{lem1}`): monotonicity properties of $\mathrm{Max}$, $\mathrm{Max}\,L$,
$\mathrm{Min}$, and $\mathrm{Min}\,U$ for $A \subseteq B$ in a finite-length poset. -/
theorem lemma3_6 (hfl : IsFiniteLengthPoset P) {A B : Set P} (hAB : A ⊆ B) :
    (setLe₁ (maxSet A) (maxSet B) ∧ setLe₁ (maxSet (lowerCone B)) (maxSet (lowerCone A))) ∧
      (setLe₂ (minSet B) (minSet A) ∧ setLe₂ (minSet (upperCone A)) (minSet (upperCone B))) :=
  ⟨⟨maxSet_setLe₁_maxSet hfl hAB, maxSet_lowerCone_setLe₁ hfl hAB⟩,
    ⟨minSet_setLe₂_minSet hfl hAB, minSet_upperCone_setLe₂ hfl hAB⟩⟩

end Lemma36

/-! ### Theorem 3.7 -/

section Theorem37

/-- Condition (i) of Theorem 3.7: $x \le y \implies y^+ \le x^+$. -/
def ComplAntiStrong (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  ∀ x y : P, x ≤ y → setLe (complElem y) (complElem x)

/-- Condition (ii) of Theorem 3.7: $x \le y \implies y^+ \le_1 x^+$. -/
def ComplAntiLe₁ (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  ∀ x y : P, x ≤ y → setLe₁ (complElem y) (complElem x)

/-- Condition (iii) of Theorem 3.7: $x \le y \implies y^+ \le_2 x^+$. -/
def ComplAntiLe₂ (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  ∀ x y : P, x ≤ y → setLe₂ (complElem y) (complElem x)

/-- Condition (iv) of Theorem 3.7: $(\mathrm{Min}\,U(x, y))^+ \le_1 \mathrm{Max}\,L(x^+, y^+)$
for all $x, y \in P$. -/
def SubDeMorganJoinLe₁ (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  ∀ x y : P,
    setLe₁ (complSet (minSet (upperCone {x, y})))
      (maxSet (lowerCone (complElem x ∪ complElem y)))

/-- Condition (v) of Theorem 3.7: $\mathrm{Min}\,U(x^+, y^+) \le_2 (\mathrm{Max}\,L(x, y))^+$
for all $x, y \in P$. -/
def SubDeMorganMeetLe₂ (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  ∀ x y : P,
    setLe₂ (minSet (upperCone (complElem x ∪ complElem y)))
      (complSet (maxSet (lowerCone {x, y})))

private lemma minSet_upperCone_pair_of_le {P : Type*} [PartialOrder P] {a b : P} (hab : a ≤ b) :
    minSet (upperCone {a, b}) = {b} := by
  ext z
  simp only [mem_minSet_iff, mem_upperCone_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]
  refine ⟨fun ⟨⟨_, hbz⟩, hmin⟩ ↦ (hmin b ⟨hab, le_rfl⟩ hbz).symm, fun hzb ↦ ?_⟩
  subst hzb
  exact ⟨⟨hab, le_rfl⟩, fun y ⟨_, hby⟩ hyb ↦ le_antisymm hyb hby⟩

private lemma maxSet_lowerCone_pair_of_le {P : Type*} [PartialOrder P] {a b : P} (hab : a ≤ b) :
    maxSet (lowerCone {a, b}) = {a} := by
  ext z
  simp only [mem_maxSet_iff, mem_lowerCone_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]
  refine ⟨fun ⟨⟨hza, _⟩, hmax⟩ ↦ (hmax a ⟨le_rfl, hab⟩ hza).symm, fun hza ↦ ?_⟩
  subst hza
  exact ⟨⟨le_rfl, hab⟩, fun y ⟨hya, _⟩ hay ↦ le_antisymm hya hay⟩

section ComplementedImplications

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [IsComplementedPoset P]

private lemma complElem_nonempty (x : P) : (complElem x).Nonempty :=
  let ⟨y, hy⟩ := (isComplementedPoset_iff P).mp inferInstance x
  ⟨y, mem_complElem_iff.mpr hy⟩

/-- Theorem 3.7: (i) implies (ii). -/
theorem complAntiStrong_imp_complAntiLe₁ (h1 : ComplAntiStrong P) : ComplAntiLe₁ P := by
  intro x y hxy _ hu
  obtain ⟨v, hv⟩ := complElem_nonempty x
  exact ⟨v, hv, h1 x y hxy hu hv⟩

/-- Theorem 3.7: (i) implies (iii). -/
theorem complAntiStrong_imp_complAntiLe₂ (h1 : ComplAntiStrong P) : ComplAntiLe₂ P := by
  intro x y hxy _ hv
  obtain ⟨u, hu⟩ := complElem_nonempty y
  exact ⟨u, hu, h1 x y hxy hu hv⟩

/-- Theorem 3.7: (iv) implies (ii). -/
theorem subDeMorganJoinLe₁_imp_complAntiLe₁ (h4 : SubDeMorganJoinLe₁ P) : ComplAntiLe₁ P := by
  intro a b hab
  have hmin : complSet (minSet (upperCone {a, b})) = complElem b := by
    rw [minSet_upperCone_pair_of_le hab]; rfl
  have hstep1 : setLe₁ (complElem b) (maxSet (lowerCone (complElem a ∪ complElem b))) :=
    hmin ▸ h4 a b
  have hstep2 : setLe₁ (maxSet (lowerCone (complElem a ∪ complElem b))) (complElem a) := by
    intro _ hu
    obtain ⟨v, hv⟩ := complElem_nonempty a
    exact ⟨v, hv, (mem_maxSet_iff.mp hu).1 (Or.inl hv)⟩
  exact setLe₁_trans hstep1 hstep2

/-- Theorem 3.7: (v) implies (iii). -/
theorem subDeMorganMeetLe₂_imp_complAntiLe₂ (h5 : SubDeMorganMeetLe₂ P) : ComplAntiLe₂ P := by
  intro a b hab
  have hmax : complSet (maxSet (lowerCone {a, b})) = complElem a := by
    rw [maxSet_lowerCone_pair_of_le hab]; rfl
  have hstep2 : setLe₂ (minSet (upperCone (complElem a ∪ complElem b))) (complElem a) :=
    hmax ▸ h5 a b
  have hstep1 : setLe₂ (complElem b) (minSet (upperCone (complElem a ∪ complElem b))) := by
    intro _ hv
    obtain ⟨u, hu⟩ := complElem_nonempty b
    exact ⟨u, hu, (mem_minSet_iff.mp hv).1 (Or.inr hu)⟩
  exact setLe₂_trans hstep1 hstep2

end ComplementedImplications

section GreatestLeastImplications

variable {P : Type*} [PartialOrder P] [BoundedOrder P]

/-- Theorem 3.7: if every $x^+$ has a greatest element, then (i) implies (iv). -/
theorem complAntiStrong_imp_subDeMorganJoinLe₁ (hfl : IsFiniteLengthPoset P)
    (hmax : ∀ x : P, ∃ x₂ : P, IsGreatest (complElem x) x₂) (h1 : ComplAntiStrong P) :
    SubDeMorganJoinLe₁ P := by
  intro a b c hc
  obtain ⟨d, hd⟩ := minSet_nonempty hfl (A := upperCone {a, b}) ⟨⊤, fun _ _ ↦ le_top⟩
  have had : a ≤ d := (mem_minSet_iff.mp hd).1 (Set.mem_insert a {b})
  have hbd : b ≤ d := (mem_minSet_iff.mp hd).1 (Set.mem_insert_of_mem a rfl)
  obtain ⟨d₂, hd₂_mem, hd₂_top⟩ := hmax d
  have hc_low : c ∈ lowerCone (complElem a ∪ complElem b) := by
    intro u hu
    have hcd₂ : c ≤ d₂ := hd₂_top (mem_complElem_iff.mpr (hc d hd).symm)
    rcases hu with hua | hub
    · exact hcd₂.trans (h1 a d had hd₂_mem hua)
    · exact hcd₂.trans (h1 b d hbd hd₂_mem hub)
  exact setLe₁_self_maxSet hfl (lowerCone (complElem a ∪ complElem b)) hc_low

/-- Theorem 3.7: if every $x^+$ has a smallest element, then (i) implies (v). -/
theorem complAntiStrong_imp_subDeMorganMeetLe₂ (hfl : IsFiniteLengthPoset P)
    (hmin : ∀ x : P, ∃ x₁ : P, IsLeast (complElem x) x₁) (h1 : ComplAntiStrong P) :
    SubDeMorganMeetLe₂ P := by
  intro a b e he
  obtain ⟨f, hf⟩ := maxSet_nonempty hfl (A := lowerCone {a, b}) ⟨⊥, fun _ _ ↦ bot_le⟩
  have hfa : f ≤ a := (mem_maxSet_iff.mp hf).1 (Set.mem_insert a {b})
  have hfb : f ≤ b := (mem_maxSet_iff.mp hf).1 (Set.mem_insert_of_mem a rfl)
  obtain ⟨f₁, hf₁_mem, hf₁_bot⟩ := hmin f
  have he_up : e ∈ upperCone (complElem a ∪ complElem b) := by
    intro u hu
    have hf₁e : f₁ ≤ e := hf₁_bot (mem_complElem_iff.mpr (he f hf).symm)
    rcases hu with hua | hub
    · exact (h1 f a hfa hua hf₁_mem).trans hf₁e
    · exact (h1 f b hfb hub hf₁_mem).trans hf₁e
  exact minSet_setLe₂_self hfl (upperCone (complElem a ∪ complElem b)) he_up

/-- **Theorem 3.7** (`\label{th2}`): relationships among conditions (i)–(v) in a complemented
poset of finite length. -/
theorem theorem3_7 [IsComplementedPoset P] (hfl : IsFiniteLengthPoset P) :
    (ComplAntiStrong P → ComplAntiLe₁ P ∧ ComplAntiLe₂ P) ∧
      (SubDeMorganJoinLe₁ P → ComplAntiLe₁ P) ∧
      (SubDeMorganMeetLe₂ P → ComplAntiLe₂ P) ∧
      ((∀ x : P, ∃ x₂ : P, IsGreatest (complElem x) x₂) →
        ComplAntiStrong P → SubDeMorganJoinLe₁ P) ∧
      ((∀ x : P, ∃ x₁ : P, IsLeast (complElem x) x₁) →
        ComplAntiStrong P → SubDeMorganMeetLe₂ P) :=
  ⟨fun h1 ↦ ⟨complAntiStrong_imp_complAntiLe₁ h1, complAntiStrong_imp_complAntiLe₂ h1⟩,
    subDeMorganJoinLe₁_imp_complAntiLe₁, subDeMorganMeetLe₂_imp_complAntiLe₂,
    complAntiStrong_imp_subDeMorganJoinLe₁ hfl, complAntiStrong_imp_subDeMorganMeetLe₂ hfl⟩

end GreatestLeastImplications

end Theorem37

/-! ### Example 3.8 (Figure 7) -/

/-- The 18-element complemented poset depicted in Figure 7, which is not a lattice and violates
conditions (i)–(iii) of Theorem 3.7. -/
inductive Fig7Poset : Type
  | zero | a | b | c | d | e | f | g | h | i | j | k | l | m | n | o | p | one

namespace Fig7Poset

/-- Index encoding `Fig7Poset → ℕ` in `{0, ..., 17}`. -/
def toNat : Fig7Poset → ℕ
  | .zero => 0 | .a => 1 | .b => 2 | .c => 3 | .d => 4 | .e => 5
  | .f => 6 | .g => 7 | .h => 8 | .i => 9 | .j => 10 | .k => 11
  | .l => 12 | .m => 13 | .n => 14 | .o => 15 | .p => 16 | .one => 17

/-- Decoding map `ℕ → Fig7Poset` inverse to `toNat` on `{0, ..., 17}`. -/
def ofNat : ℕ → Fig7Poset
  | 0 => .zero | 1 => .a | 2 => .b | 3 => .c | 4 => .d | 5 => .e
  | 6 => .f | 7 => .g | 8 => .h | 9 => .i | 10 => .j | 11 => .k
  | 12 => .l | 13 => .m | 14 => .n | 15 => .o | 16 => .p | 17 => .one | _ => .zero

@[simp, grind =] theorem ofNat_toNat (x : Fig7Poset) : ofNat (toNat x) = x := by cases x <;> rfl
theorem toNat_lt (x : Fig7Poset) : toNat x < 18 := by cases x <;> decide
theorem toNat_ofNat {k : ℕ} (hk : k < 18) : toNat (ofNat k) = k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 => rfl
  | _ + 18 => exact absurd hk (by omega)
theorem toNat_injective : Function.Injective toNat :=
  fun _ _ h ↦ by simpa only [ofNat_toNat] using congrArg ofNat h

instance instDecidableEq : DecidableEq Fig7Poset := decidableEqOfToNat toNat toNat_injective
instance (priority := 1100) instDecidableForall (p : Fig7Poset → Prop) [DecidablePred p] :
    Decidable (∀ x : Fig7Poset, p x) := decidableForallOfFin toNat ofNat ofNat_toNat toNat_lt p
instance (priority := 1100) instDecidableExists (p : Fig7Poset → Prop) [DecidablePred p] :
    Decidable (∃ x : Fig7Poset, p x) := decidableExistsOfFin toNat ofNat ofNat_toNat toNat_lt p

/-- Upper-cone bitmasks for `Fig7Poset`. -/
def upperMask : Fig7Poset → ℕ
  | .zero => 262143 | .a => 151094 | .b => 149044 | .c => 242056 | .d => 149008 | .e => 149024
  | .f => 198720 | .g => 241792 | .h => 241920 | .i => 147968 | .j => 148480 | .k => 133120
  | .l => 233472 | .m => 237568 | .n => 147456 | .o => 229376 | .p => 196608 | .one => 131072

/-- Lower-cone bitmasks for `Fig7Poset`. -/
def lowerMask : Fig7Poset → ℕ
  | .zero => 1 | .a => 3 | .b => 7 | .c => 9 | .d => 23 | .e => 39
  | .f => 65 | .g => 137 | .h => 265 | .i => 567 | .j => 1079 | .k => 2115
  | .l => 4489 | .m => 8585 | .n => 17975 | .o => 45449 | .p => 111049 | .one => 262143

instance instFintype : Fintype Fig7Poset where
  elems := ⟨([.zero, .a, .b, .c, .d, .e, .f, .g, .h, .i, .j, .k, .l, .m, .n, .o, .p, .one] :
    List Fig7Poset), by decide⟩
  complete x := by cases x <;> decide

instance instPartialOrder : PartialOrder Fig7Poset :=
  partialOrderOfBitmask toNat upperMask toNat_injective (by decide) (by decide) (by decide)
instance instDecidableLE : DecidableLE Fig7Poset :=
  fun x y ↦ inferInstanceAs (Decidable ((upperMask x).testBit (toNat y) = true))
instance instDecidableLT : DecidableLT Fig7Poset :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))
instance instBoundedOrder : BoundedOrder Fig7Poset :=
  boundedOrderOfBitmask .zero .one (by decide) (by decide)
instance instNontrivial : Nontrivial Fig7Poset := ⟨⟨.zero, .one, by decide⟩⟩

theorem le_iff_upperMask {x y : Fig7Poset} :
    x ≤ y ↔ (upperMask x).testBit (toNat y) = true := Iff.rfl
theorem le_iff_lowerMask {x y : Fig7Poset} :
    x ≤ y ↔ (lowerMask y).testBit (toNat x) = true := by revert x y; decide
theorem isCompl_iff_masks_fig7 (x y : Fig7Poset) :
    IsCompl x y ↔
      lowerMask x &&& lowerMask y = lowerMask ⊥ ∧ upperMask x &&& upperMask y = upperMask ⊤ :=
  isCompl_iff_masks toNat lowerMask upperMask 18 (fun _ _ ↦ le_iff_lowerMask)
    (fun _ _ ↦ le_iff_upperMask) (by decide) (by decide) (fun k hk ↦ ⟨ofNat k, toNat_ofNat hk⟩)
    x y

end Fig7Poset

/-- `Fig7Poset` is a complemented poset. -/
theorem fig7Poset_isComplemented : IsComplementedPoset Fig7Poset :=
  isComplementedPoset_of_masks Fig7Poset.toNat Fig7Poset.lowerMask Fig7Poset.upperMask
    (fun _ _ ↦ Fig7Poset.le_iff_lowerMask) (fun _ _ ↦ Fig7Poset.le_iff_upperMask) (by decide)

/-- `Fig7Poset` is not a lattice: `Fig7Poset.d` and `Fig7Poset.e` admit no least upper bound. -/
theorem fig7Poset_not_isLattice :
    ¬ ∃ z : Fig7Poset, IsLUB {Fig7Poset.d, Fig7Poset.e} z := by
  rintro ⟨z, hz⟩
  have hd : Fig7Poset.d ≤ z := hz.1 (Set.mem_insert _ _)
  have he : Fig7Poset.e ≤ z := hz.1 (Set.mem_insert_of_mem _ rfl)
  have hi : z ≤ Fig7Poset.i := hz.2 fun w hw ↦ by
    rcases hw with rfl | rfl <;> decide
  have hj : z ≤ Fig7Poset.j := hz.2 fun w hw ↦ by
    rcases hw with rfl | rfl <;> decide
  clear hz; revert z hd he hi hj; decide

/-- On `Fig7Poset`, `f ≤ k`. -/
theorem fig7Poset_f_le_k : Fig7Poset.f ≤ Fig7Poset.k := by decide

/-- On `Fig7Poset`, $f^+ = [b, n] = \{b, d, e, i, j, n\}$. -/
theorem fig7Poset_complElem_f : complElem Fig7Poset.f = Set.Icc Fig7Poset.b Fig7Poset.n := by
  ext y; rw [mem_complElem_iff, Fig7Poset.isCompl_iff_masks_fig7, Set.mem_Icc]
  revert y; decide

/-- On `Fig7Poset`, $k^+ = [c, o] = \{c, g, h, l, m, o\}$. -/
theorem fig7Poset_complElem_k : complElem Fig7Poset.k = Set.Icc Fig7Poset.c Fig7Poset.o := by
  ext y; rw [mem_complElem_iff, Fig7Poset.isCompl_iff_masks_fig7, Set.mem_Icc]
  revert y; decide

/-- Example 3.8: on `Fig7Poset`, $k^+ \not\le f^+$. -/
theorem fig7Poset_not_setLe_complElem :
    ¬ setLe (complElem Fig7Poset.k) (complElem Fig7Poset.f) := by
  intro h
  have hc : Fig7Poset.c ∈ complElem Fig7Poset.k := by rw [fig7Poset_complElem_k]; decide
  have hb : Fig7Poset.b ∈ complElem Fig7Poset.f := by rw [fig7Poset_complElem_f]; decide
  exact absurd (h hc hb) (by decide)

/-- Example 3.8: on `Fig7Poset`, $k^+ \not\le_1 f^+$. -/
theorem fig7Poset_not_setLe₁_complElem :
    ¬ setLe₁ (complElem Fig7Poset.k) (complElem Fig7Poset.f) := by
  intro h
  have hc : Fig7Poset.c ∈ complElem Fig7Poset.k := by rw [fig7Poset_complElem_k]; decide
  obtain ⟨y, hy, hcy⟩ := h hc
  rw [fig7Poset_complElem_f, Set.mem_Icc] at hy
  revert y hy hcy; decide

/-- Example 3.8: on `Fig7Poset`, $k^+ \not\le_2 f^+$. -/
theorem fig7Poset_not_setLe₂_complElem :
    ¬ setLe₂ (complElem Fig7Poset.k) (complElem Fig7Poset.f) := by
  intro h
  have hb : Fig7Poset.b ∈ complElem Fig7Poset.f := by rw [fig7Poset_complElem_f]; decide
  obtain ⟨x, hx, hxb⟩ := h hb
  rw [fig7Poset_complElem_k, Set.mem_Icc] at hx
  revert x hx hxb; decide

/-- `Fig7Poset` violates conditions (i), (ii), and (iii) of Theorem 3.7. -/
theorem fig7Poset_not_complAnti :
    ¬ ComplAntiStrong Fig7Poset ∧ ¬ ComplAntiLe₁ Fig7Poset ∧ ¬ ComplAntiLe₂ Fig7Poset :=
  ⟨fun h ↦ fig7Poset_not_setLe_complElem (h _ _ fig7Poset_f_le_k),
    fun h ↦ fig7Poset_not_setLe₁_complElem (h _ _ fig7Poset_f_le_k),
    fun h ↦ fig7Poset_not_setLe₂_complElem (h _ _ fig7Poset_f_le_k)⟩

/-! ### Lemma 3.9 -/

section Lemma39

variable {P : Type*} [PartialOrder P] [BoundedOrder P]

/-- **Lemma 3.9**, part 1: in a bounded poset that is not uniquely complemented, the first
generalized De Morgan law $(\mathrm{Min}\,U(x, y))^+ = \mathrm{Max}\,L(x^+, y^+)$ fails. -/
theorem not_generalized_deMorgan_join (hnotuniq : ¬ IsUniqueComplemented P) :
    ¬ ∀ x y : P,
      complSet (minSet (upperCone {x, y})) = maxSet (lowerCone (complElem x ∪ complElem y)) := by
  intro hdm
  apply hnotuniq
  intro a b c hab hac
  have h1 : complSet (minSet (upperCone {a, ⊥})) = complElem a := by
    have hmin : minSet (upperCone {a, (⊥ : P)}) = {a} := by
      rw [Set.pair_comm]; exact minSet_upperCone_pair_of_le bot_le
    rw [hmin]; rfl
  have h2 : lowerCone (complElem a ∪ complElem (⊥ : P)) = lowerCone (complElem a) := by
    rw [complElem_bot]
    ext z
    simp only [mem_lowerCone_iff, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨fun h x hx ↦ h x (Or.inl hx), fun h x hx ↦ hx.elim (h x) fun hxt ↦ hxt ▸ le_top⟩
  have heq : complElem a = maxSet (lowerCone (complElem a)) := by
    calc complElem a
      _ = complSet (minSet (upperCone {a, (⊥ : P)})) := h1.symm
      _ = maxSet (lowerCone (complElem a ∪ complElem (⊥ : P))) := hdm a ⊥
      _ = maxSet (lowerCone (complElem a)) := by rw [h2]
  have hb_low : b ∈ lowerCone (complElem a) := by
    have hb : b ∈ maxSet (lowerCone (complElem a)) := heq ▸ mem_complElem_iff.mpr hab
    exact (mem_maxSet_iff.mp hb).1
  have hc_low : c ∈ lowerCone (complElem a) := by
    have hc : c ∈ maxSet (lowerCone (complElem a)) := heq ▸ mem_complElem_iff.mpr hac
    exact (mem_maxSet_iff.mp hc).1
  exact le_antisymm (hb_low (mem_complElem_iff.mpr hac)) (hc_low (mem_complElem_iff.mpr hab))

/-- **Lemma 3.9**, part 2: in a complemented poset that is not uniquely complemented, the second
generalized De Morgan law $(\mathrm{Max}\,L(x, y))^+ = \mathrm{Min}\,U(x^+, y^+)$ fails. -/
theorem not_generalized_deMorgan_meet (hnotuniq : ¬ IsUniqueComplemented P) :
    ¬ ∀ x y : P,
      complSet (maxSet (lowerCone {x, y})) = minSet (upperCone (complElem x ∪ complElem y)) := by
  intro hdm
  apply hnotuniq
  intro a b c hab hac
  have h1 : complSet (maxSet (lowerCone {a, ⊤})) = complElem a := by
    have hmax : maxSet (lowerCone {a, (⊤ : P)}) = {a} := maxSet_lowerCone_pair_of_le le_top
    rw [hmax]; rfl
  have h2 : upperCone (complElem a ∪ complElem (⊤ : P)) = upperCone (complElem a) := by
    rw [complElem_top]
    ext z
    simp only [mem_upperCone_iff, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨fun h x hx ↦ h x (Or.inl hx), fun h x hx ↦ hx.elim (h x) fun hxb ↦ hxb ▸ bot_le⟩
  have heq : complElem a = minSet (upperCone (complElem a)) := by
    calc complElem a
      _ = complSet (maxSet (lowerCone {a, (⊤ : P)})) := h1.symm
      _ = minSet (upperCone (complElem a ∪ complElem (⊤ : P))) := hdm a ⊤
      _ = minSet (upperCone (complElem a)) := by rw [h2]
  have hb_up : b ∈ upperCone (complElem a) := by
    have hb : b ∈ minSet (upperCone (complElem a)) := heq ▸ mem_complElem_iff.mpr hab
    exact (mem_minSet_iff.mp hb).1
  have hc_up : c ∈ upperCone (complElem a) := by
    have hc : c ∈ minSet (upperCone (complElem a)) := heq ▸ mem_complElem_iff.mpr hac
    exact (mem_minSet_iff.mp hc).1
  exact le_antisymm (hc_up (mem_complElem_iff.mpr hab)) (hb_up (mem_complElem_iff.mpr hac))

/-- **Lemma 3.9**: neither generalized De Morgan law holds in a complemented poset that is not
uniquely complemented. -/
theorem lemma3_9 (hnotuniq : ¬ IsUniqueComplemented P) :
    (¬ ∀ x y : P,
      complSet (minSet (upperCone {x, y})) = maxSet (lowerCone (complElem x ∪ complElem y))) ∧
    (¬ ∀ x y : P,
      complSet (maxSet (lowerCone {x, y})) = minSet (upperCone (complElem x ∪ complElem y))) :=
  ⟨not_generalized_deMorgan_join hnotuniq, not_generalized_deMorgan_meet hnotuniq⟩

end Lemma39

/-! ### Example 3.10 (Figure 8) -/

/-- The 10-element non-distributive complemented poset depicted in Figure 8 (the bounded
horizontal sum of two $2 \times 2$ crowns). -/
inductive Fig8Poset : Type | zero | a | b | c | d | e | f | g | h | one

namespace Fig8Poset

/-- Index encoding `Fig8Poset → ℕ` in `{0, ..., 9}`. -/
def toNat : Fig8Poset → ℕ
  | .zero => 0 | .a => 1 | .b => 2 | .c => 3 | .d => 4
  | .e => 5 | .f => 6 | .g => 7 | .h => 8 | .one => 9

/-- Decoding map `ℕ → Fig8Poset` inverse to `toNat` on `{0, ..., 9}`. -/
def ofNat : ℕ → Fig8Poset
  | 0 => .zero | 1 => .a | 2 => .b | 3 => .c | 4 => .d
  | 5 => .e | 6 => .f | 7 => .g | 8 => .h | 9 => .one | _ => .zero

@[simp, grind =] theorem ofNat_toNat (x : Fig8Poset) : ofNat (toNat x) = x := by cases x <;> rfl
theorem toNat_lt (x : Fig8Poset) : toNat x < 10 := by cases x <;> decide
theorem toNat_ofNat {k : ℕ} (hk : k < 10) : toNat (ofNat k) = k := by
  match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl | _ + 10 => exact absurd hk (by omega)
theorem toNat_injective : Function.Injective toNat :=
  fun _ _ h ↦ by simpa only [ofNat_toNat] using congrArg ofNat h

instance instDecidableEq : DecidableEq Fig8Poset := decidableEqOfToNat toNat toNat_injective
instance (priority := 1100) instDecidableForall (p : Fig8Poset → Prop) [DecidablePred p] :
    Decidable (∀ x : Fig8Poset, p x) := decidableForallOfFin toNat ofNat ofNat_toNat toNat_lt p
instance (priority := 1100) instDecidableExists (p : Fig8Poset → Prop) [DecidablePred p] :
    Decidable (∃ x : Fig8Poset, p x) := decidableExistsOfFin toNat ofNat ofNat_toNat toNat_lt p

/-- Upper-cone bitmasks for `Fig8Poset`. -/
def upperMask : Fig8Poset → ℕ
  | .zero => 1023 | .a => 610 | .b => 612 | .c => 904 | .d => 912
  | .e => 544 | .f => 576 | .g => 640 | .h => 768 | .one => 512

/-- Lower-cone bitmasks for `Fig8Poset`. -/
def lowerMask : Fig8Poset → ℕ
  | .zero => 1 | .a => 3 | .b => 5 | .c => 9 | .d => 17
  | .e => 39 | .f => 71 | .g => 153 | .h => 281 | .one => 1023

instance instFintype : Fintype Fig8Poset where
  elems := ⟨([.zero, .a, .b, .c, .d, .e, .f, .g, .h, .one] : List Fig8Poset), by decide⟩
  complete x := by cases x <;> decide

instance instPartialOrder : PartialOrder Fig8Poset :=
  partialOrderOfBitmask toNat upperMask toNat_injective (by decide) (by decide) (by decide)
instance instDecidableLE : DecidableLE Fig8Poset :=
  fun x y ↦ inferInstanceAs (Decidable ((upperMask x).testBit (toNat y) = true))
instance instDecidableLT : DecidableLT Fig8Poset :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))
instance instBoundedOrder : BoundedOrder Fig8Poset :=
  boundedOrderOfBitmask .zero .one (by decide) (by decide)
instance instNontrivial : Nontrivial Fig8Poset := ⟨⟨.zero, .one, by decide⟩⟩

theorem le_iff_upperMask {x y : Fig8Poset} :
    x ≤ y ↔ (upperMask x).testBit (toNat y) = true := Iff.rfl
theorem le_iff_lowerMask {x y : Fig8Poset} :
    x ≤ y ↔ (lowerMask y).testBit (toNat x) = true := by revert x y; decide
theorem isCompl_iff_masks_fig8 (x y : Fig8Poset) :
    IsCompl x y ↔
      lowerMask x &&& lowerMask y = lowerMask ⊥ ∧ upperMask x &&& upperMask y = upperMask ⊤ :=
  isCompl_iff_masks toNat lowerMask upperMask 10 (fun _ _ ↦ le_iff_lowerMask)
    (fun _ _ ↦ le_iff_upperMask) (by decide) (by decide) (fun k hk ↦ ⟨ofNat k, toNat_ofNat hk⟩)
    x y

end Fig8Poset

/-- `Fig8Poset` is a complemented poset. -/
theorem fig8Poset_isComplemented : IsComplementedPoset Fig8Poset :=
  isComplementedPoset_of_masks Fig8Poset.toNat Fig8Poset.lowerMask Fig8Poset.upperMask
    (fun _ _ ↦ Fig8Poset.le_iff_lowerMask) (fun _ _ ↦ Fig8Poset.le_iff_upperMask) (by decide)

/-- `Fig8Poset` is not a lattice: `Fig8Poset.a` and `Fig8Poset.b` have no least upper bound. -/
theorem fig8Poset_not_isLattice :
    ¬ ∃ z : Fig8Poset, IsLUB {Fig8Poset.a, Fig8Poset.b} z := by
  rintro ⟨z, hz⟩
  have ha : Fig8Poset.a ≤ z := hz.1 (Set.mem_insert _ _)
  have hb : Fig8Poset.b ≤ z := hz.1 (Set.mem_insert_of_mem _ rfl)
  have he : z ≤ Fig8Poset.e := hz.2 fun w hw ↦ by rcases hw with rfl | rfl <;> decide
  have hf : z ≤ Fig8Poset.f := hz.2 fun w hw ↦ by rcases hw with rfl | rfl <;> decide
  clear hz; revert z ha hb he hf; decide

/-- On `Fig8Poset`, $a^+ = \{c, d, g, h\}$. -/
theorem fig8Poset_complElem_a :
    complElem Fig8Poset.a = {Fig8Poset.c, Fig8Poset.d, Fig8Poset.g, Fig8Poset.h} := by
  ext y; rw [mem_complElem_iff, Fig8Poset.isCompl_iff_masks_fig8]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert y; decide

/-- Example 3.10: on `Fig8Poset`,
$(\mathrm{Min}\,U(a, 0))^+ = \{c, d, g, h\} \ne \{0\} = \mathrm{Max}\,L(a^+, 0^+)$. -/
theorem fig8Poset_deMorgan_join_counterexample :
    complSet (minSet (upperCone {Fig8Poset.a, Fig8Poset.zero})) =
      {Fig8Poset.c, Fig8Poset.d, Fig8Poset.g, Fig8Poset.h} ∧
    maxSet (lowerCone (complElem Fig8Poset.a ∪ complElem Fig8Poset.zero)) = {Fig8Poset.zero} ∧
    complSet (minSet (upperCone {Fig8Poset.a, Fig8Poset.zero})) ≠
      maxSet (lowerCone (complElem Fig8Poset.a ∪ complElem Fig8Poset.zero)) := by
  let _ := fig8Poset_isComplemented
  have hlhs : complSet (minSet (upperCone {Fig8Poset.a, Fig8Poset.zero})) =
      {Fig8Poset.c, Fig8Poset.d, Fig8Poset.g, Fig8Poset.h} := by
    have hmin : minSet (upperCone {Fig8Poset.a, (⊥ : Fig8Poset)}) = {Fig8Poset.a} := by
      rw [Set.pair_comm]; exact minSet_upperCone_pair_of_le bot_le
    change complSet (minSet (upperCone {Fig8Poset.a, (⊥ : Fig8Poset)})) = _
    rw [hmin]
    exact fig8Poset_complElem_a
  have hrhs : maxSet (lowerCone (complElem Fig8Poset.a ∪ complElem Fig8Poset.zero)) =
      {Fig8Poset.zero} := by
    change maxSet (lowerCone (complElem Fig8Poset.a ∪ complElem (⊥ : Fig8Poset))) = _
    rw [complElem_bot, fig8Poset_complElem_a]
    ext z
    simp only [mem_maxSet_iff, mem_lowerCone_iff, Set.mem_singleton_iff, Set.mem_union,
      Set.mem_insert_iff]
    revert z; decide
  refine ⟨hlhs, hrhs, fun heq ↦ ?_⟩
  rw [hlhs, hrhs] at heq
  have hc : Fig8Poset.c ∈ ({Fig8Poset.zero} : Set Fig8Poset) := heq ▸ Set.mem_insert _ _
  exact absurd (Set.mem_singleton_iff.mp hc) (by decide)

/-- Example 3.10: on `Fig8Poset`,
$(\mathrm{Max}\,L(a, 1))^+ = \{c, d, g, h\} \ne \{1\} = \mathrm{Min}\,U(a^+, 1^+)$. -/
theorem fig8Poset_deMorgan_meet_counterexample :
    complSet (maxSet (lowerCone {Fig8Poset.a, Fig8Poset.one})) =
      {Fig8Poset.c, Fig8Poset.d, Fig8Poset.g, Fig8Poset.h} ∧
    minSet (upperCone (complElem Fig8Poset.a ∪ complElem Fig8Poset.one)) = {Fig8Poset.one} ∧
    complSet (maxSet (lowerCone {Fig8Poset.a, Fig8Poset.one})) ≠
      minSet (upperCone (complElem Fig8Poset.a ∪ complElem Fig8Poset.one)) := by
  let _ := fig8Poset_isComplemented
  have hlhs : complSet (maxSet (lowerCone {Fig8Poset.a, Fig8Poset.one})) =
      {Fig8Poset.c, Fig8Poset.d, Fig8Poset.g, Fig8Poset.h} := by
    have hmax : maxSet (lowerCone {Fig8Poset.a, (⊤ : Fig8Poset)}) = {Fig8Poset.a} :=
      maxSet_lowerCone_pair_of_le le_top
    change complSet (maxSet (lowerCone {Fig8Poset.a, (⊤ : Fig8Poset)})) = _
    rw [hmax]
    exact fig8Poset_complElem_a
  have hrhs : minSet (upperCone (complElem Fig8Poset.a ∪ complElem Fig8Poset.one)) =
      {Fig8Poset.one} := by
    change minSet (upperCone (complElem Fig8Poset.a ∪ complElem (⊤ : Fig8Poset))) = _
    rw [complElem_top, fig8Poset_complElem_a]
    ext z
    simp only [mem_minSet_iff, mem_upperCone_iff, Set.mem_singleton_iff, Set.mem_union,
      Set.mem_insert_iff]
    revert z; decide
  refine ⟨hlhs, hrhs, fun heq ↦ ?_⟩
  rw [hlhs, hrhs] at heq
  have hc : Fig8Poset.c ∈ ({Fig8Poset.one} : Set Fig8Poset) := heq ▸ Set.mem_insert _ _
  exact absurd (Set.mem_singleton_iff.mp hc) (by decide)

end Papers.arxiv_2510_24586
