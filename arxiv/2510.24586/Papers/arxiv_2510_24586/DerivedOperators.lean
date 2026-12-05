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

public import Papers.arxiv_2510_24586.FiniteLength

/-!
# Derived Operators and Adjointness on Complemented Posets

Section 4 of Michal Botur, Ivan Chajda, and Helmut Länger, *Operators on complemented posets*
(`arXiv:2510.24586`): the four derived binary set-valued operators $\circ$, $\to$, $\odot$, and
$\hookrightarrow$, boundary/order evaluations, left/right monotonicity and weak antitonicity,
Lemmas 4.3–4.4, Theorem 4.5 (`\label{th1}`), Remark 4.6, Corollary 4.7, Example 4.8, Theorem 4.9
(`\label{th3}`), Example 4.10, Remark 4.11, Theorem 4.12 (`\label{th4}`), Remark 4.13, modularity,
and Corollary 4.14 (`\label{cor1}`).

## Main declarations

- `opCirc`, `opImp`, `opOdot`, `opHook`, `opHook_eq_minSet_upperCone_maxSet`,
  `opCirc_comm`, `opCirc_eq_singleton_left`, `opImp_top`, `opImp_eq_singleton_top`,
  `opOdot_top`, `opOdot_eq_singleton_right`, `opHook_top`, `opHook_eq_singleton_top`,
  `IsAdjointPair`: Definition 4.1 and basic identities.
- `IsLeftMonotoneOp`, `IsRightMonotoneOp`, `IsWeaklyLeftAntitoneOp`, `IsWeaklyRightMonotoneOp`,
  `lemma4_3`, `isUniqueComplemented_of_opOdot_weaklyRightMonotone`: Definition 4.2, Lemma 4.3,
  and Lemma 4.4.
- `theorem4_5`, `booleanPoset_opHook_isWeaklyLeftAntitoneOp`,
  `booleanPoset_opOdot_isWeaklyRightMonotoneOp`, `corollary4_7`,
  `booleanPoset_opCirc_opImp_isAdjointPair`: Theorem 4.5 (`\label{th1}`), Remark 4.6, and
  Corollary 4.7.
- `fig8Poset_not_isDistributivePoset`, `fig8Poset_upperCone_complElem`,
  `fig8Poset_opCirc_one`, `fig8Poset_opImp_eq`, `fig8Poset_opHook_eq`,
  `fig8Poset_opHook_isWeaklyLeftAntitoneOp`, `fig8Poset_opCirc_imp_opImp`: Example 4.8.
- `SatisfiesTh3Cond1`, `SatisfiesTh3Cond2`, `theorem4_9`, `fig8Poset_satisfiesTh3Cond1`,
  `booleanPoset_satisfiesTh3Cond1_and_Cond2`: Theorem 4.9 (`\label{th3}`), Example 4.10, and
  Remark 4.11.
- `SatisfiesTh4Cond3`, `SatisfiesTh4Cond4`, `theorem4_12`,
  `booleanPoset_satisfiesTh4Cond3_and_Cond4`, `fig8Poset_satisfiesTh4Cond3`,
  `IsModularPoset`, `isModularPoset_iff_dual_cone_identities`, `SatisfiesStrongModularity1`,
  `SatisfiesStrongModularity2`, `corollary4_14`: Theorem 4.12 (`\label{th4}`), Remark 4.13,
  modularity, and Corollary 4.14 (`\label{cor1}`).

## Source correspondence

`Bot_Cha_Lae_Operators_on_complemented_posets.tex`
(`arXiv:2510.24586`, Section 4, lines 730–1080):
- Lines 734–762: Definition 4.1 (`opCirc`, `opImp`, `opOdot`, `opHook`), line 746–748 identity,
  boundary/order identities, and `IsAdjointPair`.
- Lines 764–825: Definition 4.2, Lemma 4.3 (`lemma4_3`), and Lemma 4.4
  (`isUniqueComplemented_of_opOdot_weaklyRightMonotone`).
- Lines 829–913 (`\label{th1}`): Theorem 4.5 (`theorem4_5`), Remark 4.6, Corollary 4.7, and
  Example 4.8 on `Fig8Poset`.
- Lines 917–983 (`\label{th3}`): Theorem 4.9 (`theorem4_9`), Example 4.10, and Remark 4.11.
- Lines 987–1080 (`\label{th4}`, `\label{cor1}`): Theorem 4.12 (`theorem4_12`), Remark 4.13,
  `isModularPoset_iff_dual_cone_identities`, and Corollary 4.14 (`corollary4_14`).
-/

@[expose] public section

namespace Papers.arxiv_2510_24586

/-! ### Definition 4.1 and basic identities -/

section Definition41

/-- The derived binary operator $a \circ b := \mathrm{Max}\,L(a, b)$. -/
def opCirc {P : Type*} [PartialOrder P] (a b : P) : Set P :=
  maxSet (lowerCone {a, b})

theorem opCirc_def {P : Type*} [PartialOrder P] (a b : P) :
    opCirc a b = maxSet (lowerCone {a, b}) := rfl

/-- The derived binary operator $a \to b := \mathrm{Min}\,U(a^+, b)$. -/
def opImp {P : Type*} [PartialOrder P] [BoundedOrder P] (a b : P) : Set P :=
  minSet (upperCone (complElem a ∪ {b}))

theorem opImp_def {P : Type*} [PartialOrder P] [BoundedOrder P] (a b : P) :
    opImp a b = minSet (upperCone (complElem a ∪ {b})) := rfl

/-- The derived binary operator $a \odot b := \mathrm{Max}\,L(b, U(a, b^+))$. -/
def opOdot {P : Type*} [PartialOrder P] [BoundedOrder P] (a b : P) : Set P :=
  maxSet (lowerCone ({b} ∪ upperCone ({a} ∪ complElem b)))

theorem opOdot_def {P : Type*} [PartialOrder P] [BoundedOrder P] (a b : P) :
    opOdot a b = maxSet (lowerCone ({b} ∪ upperCone ({a} ∪ complElem b))) := rfl

/-- The derived binary operator $a \hookrightarrow b := \mathrm{Min}\,U(a^+, L(a, b))$. -/
def opHook {P : Type*} [PartialOrder P] [BoundedOrder P] (a b : P) : Set P :=
  minSet (upperCone (complElem a ∪ lowerCone {a, b}))

theorem opHook_def {P : Type*} [PartialOrder P] [BoundedOrder P] (a b : P) :
    opHook a b = minSet (upperCone (complElem a ∪ lowerCone {a, b})) := rfl

private lemma upperCone_union_eq_inter {P : Type*} [LE P] (A B : Set P) :
    upperCone (A ∪ B) = upperCone A ∩ upperCone B := by
  ext z; simp only [mem_upperCone_iff, Set.mem_union, Set.mem_inter_iff, or_imp, forall_and]

private lemma lowerCone_union_eq_inter {P : Type*} [LE P] (A B : Set P) :
    lowerCone (A ∪ B) = lowerCone A ∩ lowerCone B := by
  ext z; simp only [mem_lowerCone_iff, Set.mem_union, Set.mem_inter_iff, or_imp, forall_and]

/-- Identity (lines 746–748): in a finite-length bounded poset,
$a \hookrightarrow b = \mathrm{Min}\,U(a^+, \mathrm{Max}\,L(a, b))$. -/
theorem opHook_eq_minSet_upperCone_maxSet {P : Type*} [PartialOrder P] [BoundedOrder P]
    (hfl : IsFiniteLengthPoset P) (a b : P) :
    opHook a b = minSet (upperCone (complElem a ∪ maxSet (lowerCone {a, b}))) := by
  rw [opHook_def, upperCone_union_eq_inter, upperCone_union_eq_inter, upperCone_maxSet hfl]

/-- Commutativity of $\circ$: $a \circ b = b \circ a$. -/
theorem opCirc_comm {P : Type*} [PartialOrder P] (a b : P) : opCirc a b = opCirc b a := by
  rw [opCirc_def, opCirc_def, Set.pair_comm]

/-- If $x \le y$, then $x \circ y = \{x\}$. -/
theorem opCirc_eq_singleton_left {P : Type*} [PartialOrder P] {x y : P} (hxy : x ≤ y) :
    opCirc x y = {x} := by
  ext z
  rw [opCirc_def, mem_maxSet_iff, Set.mem_singleton_iff]
  simp only [mem_lowerCone_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  refine ⟨fun ⟨⟨hzx, _⟩, hmax⟩ ↦ (hmax x ⟨le_rfl, hxy⟩ hzx).symm, fun hzx ↦ ?_⟩
  subst hzx
  exact ⟨⟨le_rfl, hxy⟩, fun _ ⟨hwx, _⟩ hxw ↦ le_antisymm hwx hxw⟩

/-- Boundary evaluation $1 \to x = \{x\}$. -/
@[simp, grind =] theorem opImp_top {P : Type*} [PartialOrder P] [BoundedOrder P] (x : P) :
    opImp (⊤ : P) x = {x} := by
  rw [opImp_def, complElem_top]
  ext z
  rw [mem_minSet_iff, Set.mem_singleton_iff]
  simp only [mem_upperCone_iff, Set.mem_union, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    bot_le, true_and]
  refine ⟨fun ⟨hxz, hmin⟩ ↦ (hmin x le_rfl hxz).symm, fun hzx ↦ ?_⟩
  subst hzx
  exact ⟨le_rfl, fun _ hxw hwx ↦ le_antisymm hwx hxw⟩

/-- If $x \le y$ in a complemented poset, then $x \to y = \{1\}$. -/
theorem opImp_eq_singleton_top {P : Type*} [PartialOrder P] [BoundedOrder P]
    [IsComplementedPoset P] {x y : P} (hxy : x ≤ y) :
    opImp x y = {⊤} := by
  rw [opImp_def]
  have hup : upperCone (complElem x ∪ {y}) = {⊤} := by
    ext z
    simp only [mem_upperCone_iff, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun hzt ↦ hzt ▸ fun _ _ ↦ le_top⟩
    obtain ⟨c, hxc⟩ := (isComplementedPoset_iff P).mp inferInstance x
    have hxz : x ≤ z := hxy.trans (hz y (Or.inr rfl))
    have hcz : c ≤ z := hz c (Or.inl (mem_complElem_iff.mpr hxc))
    exact top_le_iff.mp (hxc.codisjoint hxz hcz)
  rw [hup]
  ext z
  simp only [mem_minSet_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ h ▸ ⟨rfl, fun _ hy _ ↦ hy⟩⟩

/-- Boundary evaluation $x \odot 1 = \{x\}$. -/
@[simp, grind =] theorem opOdot_top {P : Type*} [PartialOrder P] [BoundedOrder P] (x : P) :
    opOdot x (⊤ : P) = {x} := by
  rw [opOdot_def, complElem_top]
  have hup : upperCone ({x} ∪ ({⊥} : Set P)) = upperCone {x} := by
    ext z
    simp only [mem_upperCone_iff, Set.mem_union, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, bot_le, and_true]
  rw [hup]
  ext z
  rw [mem_maxSet_iff, Set.mem_singleton_iff]
  simp only [mem_lowerCone_iff, Set.mem_union, Set.mem_singleton_iff, mem_upperCone_iff,
    forall_eq_or_imp, forall_eq]
  refine ⟨fun ⟨⟨_, hzx⟩, hmax⟩ ↦
    (hmax x ⟨le_top, fun _ hxa ↦ hxa⟩ (hzx x le_rfl)).symm, fun hzx ↦ ?_⟩
  subst hzx
  exact ⟨⟨le_top, fun _ hxa ↦ hxa⟩, fun _ ⟨_, hwx⟩ hxw ↦ le_antisymm (hwx z le_rfl) hxw⟩

/-- If $x \le y$ in a complemented poset, then $y \odot x = \{x\}$. -/
theorem opOdot_eq_singleton_right {P : Type*} [PartialOrder P] [BoundedOrder P]
    [IsComplementedPoset P] {x y : P} (hxy : x ≤ y) :
    opOdot y x = {x} := by
  rw [opOdot_def]
  have hup : upperCone ({y} ∪ complElem x) = {⊤} := by
    ext z
    simp only [mem_upperCone_iff, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun hzt ↦ hzt ▸ fun _ _ ↦ le_top⟩
    obtain ⟨c, hxc⟩ := (isComplementedPoset_iff P).mp inferInstance x
    have hxz : x ≤ z := hxy.trans (hz y (Or.inl rfl))
    have hcz : c ≤ z := hz c (Or.inr (mem_complElem_iff.mpr hxc))
    exact top_le_iff.mp (hxc.codisjoint hxz hcz)
  rw [hup]
  ext z
  rw [mem_maxSet_iff, Set.mem_singleton_iff]
  simp only [mem_lowerCone_iff, Set.mem_union, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    le_top, and_true]
  refine ⟨fun ⟨hzx, hmax⟩ ↦ (hmax x le_rfl hzx).symm, fun hzx ↦ ?_⟩
  subst hzx
  exact ⟨le_rfl, fun _ hwx hxw ↦ le_antisymm hwx hxw⟩

/-- Boundary evaluation $1 \hookrightarrow x = \{x\}$. -/
@[simp, grind =] theorem opHook_top {P : Type*} [PartialOrder P] [BoundedOrder P] (x : P) :
    opHook (⊤ : P) x = {x} := by
  rw [opHook_def, complElem_top]
  have hlow : lowerCone {(⊤ : P), x} = lowerCone {x} := by
    ext z
    simp only [mem_lowerCone_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, le_top, true_and]
  rw [hlow]
  ext z
  rw [mem_minSet_iff, Set.mem_singleton_iff]
  simp only [mem_upperCone_iff, Set.mem_union, Set.mem_singleton_iff, mem_lowerCone_iff,
    forall_eq_or_imp, forall_eq, bot_le, true_and]
  refine ⟨fun ⟨hxz, hmin⟩ ↦ (hmin x (fun _ hax ↦ hax) (hxz x le_rfl)).symm, fun hzx ↦ ?_⟩
  subst hzx
  exact ⟨fun _ hax ↦ hax, fun _ hxw hwx ↦ le_antisymm hwx (hxw z le_rfl)⟩

/-- If $x \le y$ in a complemented poset, then $x \hookrightarrow y = \{1\}$. -/
theorem opHook_eq_singleton_top {P : Type*} [PartialOrder P] [BoundedOrder P]
    [IsComplementedPoset P] {x y : P} (hxy : x ≤ y) :
    opHook x y = {⊤} := by
  rw [opHook_def]
  have hup : upperCone (complElem x ∪ lowerCone {x, y}) = {⊤} := by
    ext z
    simp only [mem_upperCone_iff, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun hzt ↦ hzt ▸ fun _ _ ↦ le_top⟩
    obtain ⟨c, hxc⟩ := (isComplementedPoset_iff P).mp inferInstance x
    have hx_low : x ∈ lowerCone {x, y} := by
      simp only [mem_lowerCone_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      exact ⟨le_rfl, hxy⟩
    have hxz : x ≤ z := hz x (Or.inr hx_low)
    have hcz : c ≤ z := hz c (Or.inl (mem_complElem_iff.mpr hxc))
    exact top_le_iff.mp (hxc.codisjoint hxz hcz)
  rw [hup]
  ext z
  simp only [mem_minSet_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ h ▸ ⟨rfl, fun _ hy _ ↦ hy⟩⟩

/-- A pair `(opL, opR)` of set-valued binary operators on `P` forms an *adjoint pair* if
$x *_{\mathrm{L}} y \le z \iff x \le y *_{\mathrm{R}} z$ for all $x, y, z \in P$. -/
def IsAdjointPair {P : Type*} [PartialOrder P] (opL opR : P → P → Set P) : Prop :=
  ∀ x y z : P, setLe (opL x y) {z} ↔ setLe {x} (opR y z)

theorem isAdjointPair_def {P : Type*} [PartialOrder P] (opL opR : P → P → Set P) :
    IsAdjointPair opL opR = ∀ x y z : P, setLe (opL x y) {z} ↔ setLe {x} (opR y z) := rfl

@[simp, grind =] lemma isAdjointPair_iff {P : Type*} [PartialOrder P] (opL opR : P → P → Set P) :
    IsAdjointPair opL opR ↔ ∀ x y z : P, setLe (opL x y) {z} ↔ setLe {x} (opR y z) := Iff.rfl

end Definition41

/-! ### Definition 4.2, Lemma 4.3, and Lemma 4.4 -/

section MonotonicityAndLemmas

/-- A binary set-valued operator `op` is *monotone from the left* if
$x \le y \implies x * z \le_1 y * z$. -/
def IsLeftMonotoneOp {P : Type*} [PartialOrder P] (op : P → P → Set P) : Prop :=
  ∀ x y z : P, x ≤ y → setLe₁ (op x z) (op y z)

theorem isLeftMonotoneOp_def {P : Type*} [PartialOrder P] (op : P → P → Set P) :
    IsLeftMonotoneOp op = ∀ x y z : P, x ≤ y → setLe₁ (op x z) (op y z) := rfl

@[simp, grind =] lemma isLeftMonotoneOp_iff {P : Type*} [PartialOrder P] (op : P → P → Set P) :
    IsLeftMonotoneOp op ↔ ∀ x y z : P, x ≤ y → setLe₁ (op x z) (op y z) := Iff.rfl

/-- A binary set-valued operator `op` is *monotone from the right* if
$x \le y \implies z * x \le_2 z * y$. -/
def IsRightMonotoneOp {P : Type*} [PartialOrder P] (op : P → P → Set P) : Prop :=
  ∀ x y z : P, x ≤ y → setLe₂ (op z x) (op z y)

theorem isRightMonotoneOp_def {P : Type*} [PartialOrder P] (op : P → P → Set P) :
    IsRightMonotoneOp op = ∀ x y z : P, x ≤ y → setLe₂ (op z x) (op z y) := rfl

@[simp, grind =] lemma isRightMonotoneOp_iff {P : Type*} [PartialOrder P] (op : P → P → Set P) :
    IsRightMonotoneOp op ↔ ∀ x y z : P, x ≤ y → setLe₂ (op z x) (op z y) := Iff.rfl

/-- A binary set-valued operator `op` is *weakly antitone from the left* if $1 * y \le x * y$. -/
def IsWeaklyLeftAntitoneOp {P : Type*} [PartialOrder P] [BoundedOrder P]
    (op : P → P → Set P) : Prop :=
  ∀ x y : P, setLe (op ⊤ y) (op x y)

theorem isWeaklyLeftAntitoneOp_def {P : Type*} [PartialOrder P] [BoundedOrder P]
    (op : P → P → Set P) :
    IsWeaklyLeftAntitoneOp op = ∀ x y : P, setLe (op ⊤ y) (op x y) := rfl

@[simp, grind =] lemma isWeaklyLeftAntitoneOp_iff {P : Type*} [PartialOrder P] [BoundedOrder P]
    (op : P → P → Set P) :
    IsWeaklyLeftAntitoneOp op ↔ ∀ x y : P, setLe (op ⊤ y) (op x y) := Iff.rfl

/-- A binary set-valued operator `op` is *weakly monotone from the right* if $x * y \le x * 1$. -/
def IsWeaklyRightMonotoneOp {P : Type*} [PartialOrder P] [BoundedOrder P]
    (op : P → P → Set P) : Prop :=
  ∀ x y : P, setLe (op x y) (op x ⊤)

theorem isWeaklyRightMonotoneOp_def {P : Type*} [PartialOrder P] [BoundedOrder P]
    (op : P → P → Set P) :
    IsWeaklyRightMonotoneOp op = ∀ x y : P, setLe (op x y) (op x ⊤) := rfl

@[simp, grind =] lemma isWeaklyRightMonotoneOp_iff {P : Type*} [PartialOrder P] [BoundedOrder P]
    (op : P → P → Set P) :
    IsWeaklyRightMonotoneOp op ↔ ∀ x y : P, setLe (op x y) (op x ⊤) := Iff.rfl

/-- **Lemma 4.3** (i), part 1: $\circ$ is monotone from the left in any finite-length poset. -/
theorem opCirc_isLeftMonotoneOp {P : Type*} [PartialOrder P] (hfl : IsFiniteLengthPoset P) :
    IsLeftMonotoneOp (opCirc (P := P)) := by
  intro a b c hab
  refine maxSet_setLe₁_maxSet hfl fun z hz ↦ ?_
  rw [mem_lowerCone_iff] at hz ⊢
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at hz ⊢
  exact ⟨hz.1.trans hab, hz.2⟩

/-- **Lemma 4.3** (i), part 2: $\odot$ is monotone from the left in any finite-length bounded
poset. -/
theorem opOdot_isLeftMonotoneOp {P : Type*} [PartialOrder P] [BoundedOrder P]
    (hfl : IsFiniteLengthPoset P) :
    IsLeftMonotoneOp (opOdot (P := P)) := by
  intro a b c hab
  refine maxSet_setLe₁_maxSet hfl fun z hz ↦ ?_
  rw [mem_lowerCone_iff] at hz ⊢
  simp only [Set.mem_union, Set.mem_singleton_iff, forall_eq_or_imp] at hz ⊢
  refine ⟨hz.1, fun u hu ↦ hz.2 u ?_⟩
  rw [mem_upperCone_iff] at hu ⊢
  simp only [Set.mem_union, Set.mem_singleton_iff, forall_eq_or_imp] at hu ⊢
  exact ⟨hab.trans hu.1, hu.2⟩

/-- **Lemma 4.3** (ii), part 1: $\to$ is monotone from the right in any finite-length bounded
poset. -/
theorem opImp_isRightMonotoneOp {P : Type*} [PartialOrder P] [BoundedOrder P]
    (hfl : IsFiniteLengthPoset P) :
    IsRightMonotoneOp (opImp (P := P)) := by
  intro a b c hab
  refine minSet_setLe₂_minSet hfl fun z hz ↦ ?_
  rw [mem_upperCone_iff] at hz ⊢
  simp only [Set.mem_union, Set.mem_singleton_iff] at hz ⊢
  rintro w (hw | rfl)
  · exact hz w (Or.inl hw)
  · exact hab.trans (hz b (Or.inr rfl))

/-- **Lemma 4.3** (ii), part 2: $\hookrightarrow$ is monotone from the right in any finite-length
bounded poset. -/
theorem opHook_isRightMonotoneOp {P : Type*} [PartialOrder P] [BoundedOrder P]
    (hfl : IsFiniteLengthPoset P) :
    IsRightMonotoneOp (opHook (P := P)) := by
  intro a b c hab
  refine minSet_setLe₂_minSet hfl fun z hz ↦ ?_
  rw [mem_upperCone_iff] at hz ⊢
  simp only [Set.mem_union] at hz ⊢
  rintro w (hw | hw)
  · exact hz w (Or.inl hw)
  · apply hz w; right
    rw [mem_lowerCone_iff] at hw ⊢
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at hw ⊢
    exact ⟨hw.1, hw.2.trans hab⟩

/-- **Lemma 4.3**: left monotonicity of $\circ, \odot$ and right monotonicity of
$\to, \hookrightarrow$ in a complemented poset of finite length. -/
theorem lemma4_3 {P : Type*} [PartialOrder P] [BoundedOrder P] (hfl : IsFiniteLengthPoset P) :
    (IsLeftMonotoneOp (opCirc (P := P)) ∧ IsLeftMonotoneOp (opOdot (P := P))) ∧
      (IsRightMonotoneOp (opImp (P := P)) ∧ IsRightMonotoneOp (opHook (P := P))) :=
  ⟨⟨opCirc_isLeftMonotoneOp hfl, opOdot_isLeftMonotoneOp hfl⟩,
    ⟨opImp_isRightMonotoneOp hfl, opHook_isRightMonotoneOp hfl⟩⟩

private lemma opOdot_compl_eq_singleton {P : Type*} [PartialOrder P] [BoundedOrder P]
    {a b c : P} (hab : IsCompl a b) (hac : IsCompl a c) :
    opOdot c b = {b} := by
  rw [opOdot_def]
  have hup : upperCone ({c} ∪ complElem b) = {⊤} := by
    ext z
    simp only [mem_upperCone_iff, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun hzt ↦ hzt ▸ fun _ _ ↦ le_top⟩
    have hcz : c ≤ z := hz c (Or.inl rfl)
    have haz : a ≤ z := hz a (Or.inr (mem_complElem_iff.mpr hab.symm))
    exact top_le_iff.mp (hac.symm.codisjoint hcz haz)
  rw [hup]
  ext z
  rw [mem_maxSet_iff, Set.mem_singleton_iff]
  simp only [mem_lowerCone_iff, Set.mem_union, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    le_top, and_true]
  refine ⟨fun ⟨hzb, hmax⟩ ↦ (hmax b le_rfl hzb).symm, fun hzb ↦ ?_⟩
  subst hzb
  exact ⟨le_rfl, fun _ hwb hbw ↦ le_antisymm hwb hbw⟩

/-- **Lemma 4.4**: if $\odot$ is weakly monotone from the right in a complemented poset, then
complements are unique. -/
theorem isUniqueComplemented_of_opOdot_weaklyRightMonotone {P : Type*} [PartialOrder P]
    [BoundedOrder P] (hmono : IsWeaklyRightMonotoneOp (opOdot (P := P))) :
    IsUniqueComplemented P := by
  intro a b c hab hac
  have hbc : b ≤ c := by
    have hb_mem : b ∈ opOdot c b := by
      rw [opOdot_compl_eq_singleton hab hac]; exact Set.mem_singleton b
    have hc_mem : c ∈ opOdot c ⊤ := by
      rw [opOdot_top]; exact Set.mem_singleton c
    exact hmono c b hb_mem hc_mem
  have hcb : c ≤ b := by
    have hc_mem : c ∈ opOdot b c := by
      rw [opOdot_compl_eq_singleton hac hab]; exact Set.mem_singleton c
    have hb_mem : b ∈ opOdot b ⊤ := by
      rw [opOdot_top]; exact Set.mem_singleton b
    exact hmono b c hc_mem hb_mem
  exact le_antisymm hbc hcb

end MonotonicityAndLemmas

/-! ### Theorem 4.5, Remark 4.6, Corollary 4.7, and Example 4.8 -/

section Theorem45AndExample48

section ConeEquivalences

variable {P : Type*} [PartialOrder P]

/-- $a \circ b \le c \iff L(a, b) \subseteq L(c)$ in a finite-length poset. -/
theorem opCirc_setLe_iff (hfl : IsFiniteLengthPoset P) (a b c : P) :
    setLe (opCirc a b) {c} ↔ lowerCone {a, b} ⊆ lowerCone {c} := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx _ hc ↦ ?_⟩
  · obtain ⟨m, hm, hxm⟩ := setLe₁_self_maxSet hfl (lowerCone {a, b}) hx
    rw [mem_lowerCone_iff]
    intro _ hw
    rw [Set.mem_singleton_iff.mp hw]
    exact hxm.trans (h hm (Set.mem_singleton c))
  · rw [Set.mem_singleton_iff.mp hc]
    exact h (mem_maxSet_iff.mp hx).1 (Set.mem_singleton c)

/-- $a \circ b \le c \iff U(c) \subseteq UL(a, b)$ in a finite-length poset. -/
theorem opCirc_setLe_iff_upperCone (hfl : IsFiniteLengthPoset P) (a b c : P) :
    setLe (opCirc a b) {c} ↔ upperCone {c} ⊆ upperCone (lowerCone {a, b}) := by
  rw [opCirc_setLe_iff hfl]
  refine ⟨fun h u hu x hx ↦ ?_, fun h x hx _ hc ↦ ?_⟩
  · have hxc : x ≤ c := h hx (Set.mem_singleton c)
    exact hxc.trans (hu (Set.mem_singleton c))
  · rw [Set.mem_singleton_iff.mp hc]
    exact h (fun _ hw ↦ hw ▸ le_rfl) hx

/-- $a \le b \to c \iff U(b^+, c) \subseteq U(a)$ in a finite-length bounded poset. -/
theorem setLe_opImp_iff [BoundedOrder P] (hfl : IsFiniteLengthPoset P) (a b c : P) :
    setLe {a} (opImp b c) ↔ upperCone (complElem b ∪ {c}) ⊆ upperCone {a} := by
  refine ⟨fun h x hx ↦ ?_, fun h _ ha x hx ↦ ?_⟩
  · obtain ⟨m, hm, hmx⟩ := minSet_setLe₂_self hfl (upperCone (complElem b ∪ {c})) hx
    rw [mem_upperCone_iff]
    intro _ hw
    rw [Set.mem_singleton_iff.mp hw]
    exact (h (Set.mem_singleton a) hm).trans hmx
  · rw [Set.mem_singleton_iff.mp ha]
    exact h (mem_minSet_iff.mp hx).1 (Set.mem_singleton a)

/-- $a \le b \to c \iff L(a) \subseteq LU(b^+, c)$ in a finite-length bounded poset. -/
theorem setLe_opImp_iff_lowerCone [BoundedOrder P] (hfl : IsFiniteLengthPoset P) (a b c : P) :
    setLe {a} (opImp b c) ↔ lowerCone {a} ⊆ lowerCone (upperCone (complElem b ∪ {c})) := by
  rw [setLe_opImp_iff hfl]
  refine ⟨fun h x hx u hu ↦ ?_, fun h u hu _ ha ↦ ?_⟩
  · have hxa : x ≤ a := hx (Set.mem_singleton a)
    exact hxa.trans (h hu (Set.mem_singleton a))
  · rw [Set.mem_singleton_iff.mp ha]
    exact h (fun _ hw ↦ hw ▸ le_rfl) hu

end ConeEquivalences

section Theorem45

variable {P : Type*} [PartialOrder P] [BoundedOrder P]

/-- **Theorem 4.5** (`\label{th1}`), part (i): if $\hookrightarrow$ is weakly antitone from the
left, then $a \circ b \le c \implies a \le b \to c$. -/
theorem theorem4_5_i (hfl : IsFiniteLengthPoset P)
    (hanti : IsWeaklyLeftAntitoneOp (opHook (P := P))) (a b c : P)
    (h : setLe (opCirc a b) {c}) :
    setLe {a} (opImp b c) := by
  have habc : lowerCone {a, b} ⊆ lowerCone {c} := (opCirc_setLe_iff hfl a b c).mp h
  have hhook : setLe {a} (opHook b a) := by
    intro u hu v hv
    have h1a : u ∈ opHook ⊤ a := by rw [opHook_top]; exact hu
    exact hanti b a h1a hv
  have hhook_sub : upperCone (complElem b ∪ lowerCone {b, a}) ⊆ upperCone {a} := by
    intro x hx
    obtain ⟨m, hm, hmx⟩ := minSet_setLe₂_self hfl (upperCone (complElem b ∪ lowerCone {b, a})) hx
    rw [mem_upperCone_iff]
    intro _ hw
    rw [Set.mem_singleton_iff.mp hw]
    exact (hhook (Set.mem_singleton a) hm).trans hmx
  rw [setLe_opImp_iff hfl]
  intro x hx
  apply hhook_sub
  rw [upperCone_union_eq_inter] at hx ⊢
  refine ⟨hx.1, fun z hz ↦ ?_⟩
  rw [Set.pair_comm] at hz
  have hzc : z ≤ c := habc hz (Set.mem_singleton c)
  exact hzc.trans (hx.2 (Set.mem_singleton c))

/-- **Theorem 4.5** (`\label{th1}`), part (ii): if $\odot$ is weakly monotone from the right, then
$a \le b \to c \implies a \circ b \le c$. -/
theorem theorem4_5_ii (hfl : IsFiniteLengthPoset P)
    (hmono : IsWeaklyRightMonotoneOp (opOdot (P := P))) (a b c : P)
    (h : setLe {a} (opImp b c)) :
    setLe (opCirc a b) {c} := by
  have habc : upperCone (complElem b ∪ {c}) ⊆ upperCone {a} := (setLe_opImp_iff hfl a b c).mp h
  have hodot : setLe (opOdot c b) {c} := by
    intro u hu v hv
    have hc1 : v ∈ opOdot c ⊤ := by rw [opOdot_top]; exact hv
    exact hmono c b hu hc1
  have hodot_sub : lowerCone ({b} ∪ upperCone ({c} ∪ complElem b)) ⊆ lowerCone {c} := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ :=
      setLe₁_self_maxSet hfl (lowerCone ({b} ∪ upperCone ({c} ∪ complElem b))) hx
    rw [mem_lowerCone_iff]
    intro _ hw
    rw [Set.mem_singleton_iff.mp hw]
    exact hxm.trans (hodot hm (Set.mem_singleton c))
  rw [opCirc_setLe_iff hfl]
  intro x hx
  apply hodot_sub
  rw [lowerCone_union_eq_inter]
  refine ⟨fun _ hw ↦ hw ▸ hx (Set.mem_insert_of_mem a rfl), fun z hz ↦ ?_⟩
  have hza : a ≤ z := by
    apply habc
    · rw [Set.union_comm] at hz; exact hz
    · exact Set.mem_singleton a
  exact (hx (Set.mem_insert a {b})).trans hza

/-- **Theorem 4.5** (`\label{th1}`): residuation implications between $(\circ, \to)$ governed by
weak left antitonicity of $\hookrightarrow$ and weak right monotonicity of $\odot$. -/
theorem theorem4_5 (hfl : IsFiniteLengthPoset P) :
    (IsWeaklyLeftAntitoneOp (opHook (P := P)) →
        ∀ a b c : P, setLe (opCirc a b) {c} → setLe {a} (opImp b c)) ∧
      (IsWeaklyRightMonotoneOp (opOdot (P := P)) →
        ∀ a b c : P, setLe {a} (opImp b c) → setLe (opCirc a b) {c}) :=
  ⟨theorem4_5_i hfl, theorem4_5_ii hfl⟩

/-- **Corollary 4.7**: if $\hookrightarrow$ is weakly antitone from the left and $\odot$ is
weakly monotone from the right in a finite-length bounded poset, then $(\circ, \to)$ forms an
adjoint pair. -/
theorem corollary4_7 (hfl : IsFiniteLengthPoset P)
    (hanti : IsWeaklyLeftAntitoneOp (opHook (P := P)))
    (hmono : IsWeaklyRightMonotoneOp (opOdot (P := P))) :
    IsAdjointPair (opCirc (P := P)) (opImp (P := P)) :=
  fun a b c ↦ ⟨theorem4_5_i hfl hanti a b c, theorem4_5_ii hfl hmono a b c⟩

end Theorem45

section BooleanPosetProperties

variable {P : Type*} [PartialOrder P] [BoundedOrder P]

private lemma boolean_complElem_unique_spec (hbool : IsBooleanPoset P) :
    ∃ f : P → P, IsOrthocomplementation f ∧ ∀ x : P, complElem x = {f x} := by
  have _ : IsDistributivePoset P := hbool.1
  have _ : IsComplementedPoset P := hbool.2
  obtain ⟨f, hortho, hiff⟩ := booleanPoset_compl_isOrthocomplementation (P := P)
  refine ⟨f, hortho, fun x ↦ ?_⟩
  ext y
  rw [mem_complElem_iff, Set.mem_singleton_iff]
  exact hiff x y

private lemma boolean_upperCone_compl_lowerCone {f : P → P}
    (hortho : IsOrthocomplementation f) [IsDistributivePoset P] (x y : P) :
    upperCone ({f x} ∪ lowerCone {x, y}) = upperCone {f x, y} := by
  have hx_top : upperCone {f x, x} = {⊤} :=
    (isCompl_iff_lowerCone_and_upperCone (f x) x).mp (hortho.2.2 x).symm |>.2
  have h1 : upperCone (lowerCone {x, y} ∪ {f x}) =
      upperCone (lowerCone (upperCone {x, f x} ∪ upperCone {y, f x})) :=
    (isDistributivePoset_iff_d3 P).mp inferInstance x y (f x)
  rw [Set.union_comm] at h1
  rw [h1, Set.pair_comm x (f x), hx_top]
  have hunion : ({⊤} ∪ upperCone {y, f x}) = upperCone {y, f x} :=
    Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr (top_mem_upperBounds _))
  rw [hunion, upperCone_lowerCone_upperCone, Set.pair_comm]

private lemma boolean_lowerCone_upperCone_compl {f : P → P}
    (hortho : IsOrthocomplementation f) [IsDistributivePoset P] (x y : P) :
    lowerCone ({x} ∪ upperCone ({f x} ∪ {y})) = lowerCone {x, y} := by
  rw [Set.singleton_union (a := f x)]
  have hx_bot : lowerCone {x, f x} = {⊥} :=
    (isCompl_iff_lowerCone_and_upperCone x (f x)).mp (hortho.2.2 x) |>.1
  have h1 : lowerCone (upperCone {f x, y} ∪ {x}) =
      lowerCone (upperCone (lowerCone {f x, x} ∪ lowerCone {y, x})) :=
    (isDistributivePoset_iff_d1 P).mp inferInstance (f x) y x
  rw [Set.union_comm] at h1
  rw [h1, Set.pair_comm (f x) x, hx_bot]
  have hunion : ({⊥} ∪ lowerCone {y, x}) = lowerCone {y, x} :=
    Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr (bot_mem_lowerBounds _))
  rw [hunion, lowerCone_upperCone_lowerCone, Set.pair_comm]

/-- **Remark 4.6**, part 1: in any Boolean poset, $\hookrightarrow$ is weakly antitone from the
left. -/
theorem booleanPoset_opHook_isWeaklyLeftAntitoneOp (hbool : IsBooleanPoset P) :
    IsWeaklyLeftAntitoneOp (opHook (P := P)) := by
  have _ : IsDistributivePoset P := hbool.1
  obtain ⟨f, hortho, hf⟩ := boolean_complElem_unique_spec hbool
  intro x y u hu v hv
  rw [opHook_top, Set.mem_singleton_iff] at hu
  rw [hu]
  rw [opHook_def, hf x, boolean_upperCone_compl_lowerCone hortho x y] at hv
  exact (mem_minSet_iff.mp hv).1 (Set.mem_insert_of_mem (f x) rfl)

/-- **Remark 4.6**, part 2: in any Boolean poset, $\odot$ is weakly monotone from the right. -/
theorem booleanPoset_opOdot_isWeaklyRightMonotoneOp (hbool : IsBooleanPoset P) :
    IsWeaklyRightMonotoneOp (opOdot (P := P)) := by
  have _ : IsDistributivePoset P := hbool.1
  obtain ⟨f, hortho, hf⟩ := boolean_complElem_unique_spec hbool
  intro x y u hu v hv
  rw [opOdot_top, Set.mem_singleton_iff] at hv
  rw [hv]
  rw [opOdot_def, hf y, Set.union_comm {x} {f y},
    boolean_lowerCone_upperCone_compl hortho y x] at hu
  exact (mem_maxSet_iff.mp hu).1 (Set.mem_insert_of_mem y rfl)

/-- In a finite-length Boolean poset, $(\circ, \to)$ forms an adjoint pair. -/
theorem booleanPoset_opCirc_opImp_isAdjointPair (hfl : IsFiniteLengthPoset P)
    (hbool : IsBooleanPoset P) :
    IsAdjointPair (opCirc (P := P)) (opImp (P := P)) :=
  corollary4_7 hfl (booleanPoset_opHook_isWeaklyLeftAntitoneOp hbool)
    (booleanPoset_opOdot_isWeaklyRightMonotoneOp hbool)

end BooleanPosetProperties

/-! ### Example 4.8 (on `Fig8Poset`) -/

/-- `Fig8Poset` is not distributive, witnessed by
$L(U(e, f), c) = \{0, c\} \ne \{0\} = LU(L(e, c), L(f, c))$. -/
theorem fig8Poset_not_isDistributivePoset : ¬ IsDistributivePoset Fig8Poset := by
  have hU : upperCone {Fig8Poset.e, Fig8Poset.f} = {Fig8Poset.one} := by
    ext z
    simp only [mem_upperCone_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    revert z; decide
  have hlhs : lowerCone (upperCone {Fig8Poset.e, Fig8Poset.f} ∪ {Fig8Poset.c}) =
      {Fig8Poset.zero, Fig8Poset.c} := by
    rw [hU]
    ext z
    simp only [mem_lowerCone_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert z; decide
  have hL1 : lowerCone {Fig8Poset.e, Fig8Poset.c} = {Fig8Poset.zero} := by
    ext z
    simp only [mem_lowerCone_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    revert z; decide
  have hL2 : lowerCone {Fig8Poset.f, Fig8Poset.c} = {Fig8Poset.zero} := by
    ext z
    simp only [mem_lowerCone_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    revert z; decide
  have hrhs : lowerCone (upperCone (lowerCone {Fig8Poset.e, Fig8Poset.c} ∪
      lowerCone {Fig8Poset.f, Fig8Poset.c})) = {Fig8Poset.zero} := by
    rw [hL1, hL2, Set.union_self]
    ext z
    simp only [mem_lowerCone_iff, mem_upperCone_iff, Set.mem_singleton_iff, forall_eq]
    revert z; decide
  intro hdist
  have heq := (isDistributivePoset_iff_d1 Fig8Poset).mp hdist .e .f .c
  rw [hlhs, hrhs] at heq
  have hc : Fig8Poset.c ∈ ({Fig8Poset.zero} : Set Fig8Poset) := by rw [← heq]; simp
  exact absurd (Set.mem_singleton_iff.mp hc) (by decide)

/-- Example 4.8: on `Fig8Poset`, $U(x^+) = P$ if $x = 1$, and $U(x^+) = \{1\}$ otherwise. -/
theorem fig8Poset_upperCone_complElem (x : Fig8Poset) :
    upperCone (complElem x) = if x = .one then Set.univ else {.one} := by
  ext z
  rw [mem_upperCone_iff]
  simp only [mem_complElem_iff, Fig8Poset.isCompl_iff_masks_fig8]
  split_ifs with hx
  · subst hx; simp only [Set.mem_univ, iff_true]; revert z; decide
  · simp only [Set.mem_singleton_iff]; revert x hx z; decide

/-- Example 4.8: on `Fig8Poset`, $x \circ 1 = \{x\}$. -/
theorem fig8Poset_opCirc_one (x : Fig8Poset) : opCirc x .one = {x} :=
  opCirc_eq_singleton_left (le_top (a := x))

/-- Example 4.8: on `Fig8Poset`, $x \to y = \{y\}$ if $x = 1$, and $x \to y = \{1\}$ otherwise. -/
theorem fig8Poset_opImp_eq (x y : Fig8Poset) :
    opImp x y = if x = .one then {y} else {.one} := by
  split_ifs with hx
  · subst hx; exact opImp_top y
  · ext z
    rw [opImp_def, mem_minSet_iff, upperCone_union_eq_inter, fig8Poset_upperCone_complElem]
    simp only [hx, ↓reduceIte, Set.mem_inter_iff, Set.mem_singleton_iff, mem_upperCone_iff,
      forall_eq]
    revert x hx y z; decide

/-- Example 4.8: on `Fig8Poset`, $x \hookrightarrow y = \{y\}$ if $x = 1$, and
$x \hookrightarrow y = \{1\}$ otherwise. -/
theorem fig8Poset_opHook_eq (x y : Fig8Poset) :
    opHook x y = if x = .one then {y} else {.one} := by
  split_ifs with hx
  · subst hx; exact opHook_top y
  · ext z
    rw [opHook_def, mem_minSet_iff, upperCone_union_eq_inter, fig8Poset_upperCone_complElem]
    simp only [hx, ↓reduceIte, Set.mem_inter_iff, Set.mem_singleton_iff, mem_upperCone_iff,
      mem_lowerCone_iff, Set.mem_insert_iff, forall_eq_or_imp, forall_eq]
    revert x hx y z; decide

/-- Example 4.8: $\hookrightarrow$ is weakly antitone from the left on `Fig8Poset`. -/
theorem fig8Poset_opHook_isWeaklyLeftAntitoneOp :
    IsWeaklyLeftAntitoneOp (opHook (P := Fig8Poset)) := by
  intro x y u hu v hv
  rw [opHook_top, Set.mem_singleton_iff] at hu
  subst hu
  rw [fig8Poset_opHook_eq] at hv
  split_ifs at hv with hx
  · rw [Set.mem_singleton_iff.mp hv]
  · rw [Set.mem_singleton_iff.mp hv]; exact le_top

/-- Example 4.8: on `Fig8Poset`, $x \circ y \le z$ implies $x \le y \to z$. -/
theorem fig8Poset_opCirc_imp_opImp (x y z : Fig8Poset)
    (h : setLe (opCirc x y) {z}) : setLe {x} (opImp y z) :=
  theorem4_5_i (isFiniteLengthPoset_of_finite Fig8Poset)
    fig8Poset_opHook_isWeaklyLeftAntitoneOp x y z h

end Theorem45AndExample48

/-! ### Theorem 4.9, Example 4.10, and Remark 4.11 -/

section Theorem49

/-- Condition (1) of Theorem 4.9: $U(x^+, L(x, y)) \subseteq U(y)$ for all $x, y \in P$. -/
def SatisfiesTh3Cond1 (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  ∀ x y : P, upperCone (complElem x ∪ lowerCone {x, y}) ⊆ upperCone {y}

/-- Condition (2) of Theorem 4.9: $L(x, U(x^+, y)) \subseteq L(y)$ for all $x, y \in P$. -/
def SatisfiesTh3Cond2 (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  ∀ x y : P, lowerCone ({x} ∪ upperCone (complElem x ∪ {y})) ⊆ lowerCone {y}

/-- **Theorem 4.9** (`\label{th3}`), part (i): condition (1) implies
$x \circ y \le z \implies x \le y \to z$. -/
theorem theorem4_9_i {P : Type*} [PartialOrder P] [BoundedOrder P]
    (hfl : IsFiniteLengthPoset P) (h1 : SatisfiesTh3Cond1 P) (a b c : P)
    (h : setLe (opCirc a b) {c}) :
    setLe {a} (opImp b c) := by
  have huc : upperCone {c} ⊆ upperCone (lowerCone {a, b}) :=
    (opCirc_setLe_iff_upperCone hfl a b c).mp h
  rw [setLe_opImp_iff hfl]
  intro u hu
  rw [upperCone_union_eq_inter] at hu
  have hmem : u ∈ upperCone (complElem b ∪ lowerCone {b, a}) := by
    rw [upperCone_union_eq_inter, Set.pair_comm b a]
    exact ⟨hu.1, huc hu.2⟩
  exact h1 b a hmem

/-- **Theorem 4.9** (`\label{th3}`), part (ii): condition (2) implies
$x \le y \to z \implies x \circ y \le z$. -/
theorem theorem4_9_ii {P : Type*} [PartialOrder P] [BoundedOrder P]
    (hfl : IsFiniteLengthPoset P) (h2 : SatisfiesTh3Cond2 P) (a b c : P)
    (h : setLe {a} (opImp b c)) :
    setLe (opCirc a b) {c} := by
  have hla : lowerCone {a} ⊆ lowerCone (upperCone (complElem b ∪ {c})) :=
    (setLe_opImp_iff_lowerCone hfl a b c).mp h
  rw [opCirc_setLe_iff hfl]
  intro u hu
  apply h2 b c
  rw [lowerCone_union_eq_inter]
  refine ⟨fun _ hw ↦ (Set.mem_singleton_iff.mp hw) ▸ hu (Set.mem_insert_of_mem a rfl), ?_⟩
  exact hla (fun _ hw ↦ (Set.mem_singleton_iff.mp hw) ▸ hu (Set.mem_insert a {b}))

/-- **Theorem 4.9** (`\label{th3}`): residuation conditions (1) and (2) for $(\circ, \to)$. -/
theorem theorem4_9 {P : Type*} [PartialOrder P] [BoundedOrder P]
    (hfl : IsFiniteLengthPoset P) :
    (SatisfiesTh3Cond1 P → ∀ x y z : P, setLe (opCirc x y) {z} → setLe {x} (opImp y z)) ∧
      (SatisfiesTh3Cond2 P → ∀ x y z : P, setLe {x} (opImp y z) → setLe (opCirc x y) {z}) :=
  ⟨theorem4_9_i hfl, theorem4_9_ii hfl⟩

/-- **Example 4.10**: `Fig8Poset` satisfies condition (1) of Theorem 4.9. -/
theorem fig8Poset_satisfiesTh3Cond1 : SatisfiesTh3Cond1 Fig8Poset := by
  intro x y u hu
  by_cases hx : x = .one
  · subst hx
    rw [upperCone_union_eq_inter] at hu
    have hlow : y ∈ lowerCone {.one, y} := by
      simp only [mem_lowerCone_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      exact ⟨le_top, le_rfl⟩
    intro _ hw
    rw [Set.mem_singleton_iff.mp hw]
    exact hu.2 hlow
  · rw [upperCone_union_eq_inter, fig8Poset_upperCone_complElem] at hu
    simp only [hx, ↓reduceIte] at hu
    rw [Set.mem_singleton_iff.mp hu.1]
    exact top_mem_upperBounds _

/-- **Remark 4.11**: every Boolean poset satisfies conditions (1) and (2) of Theorem 4.9. -/
theorem booleanPoset_satisfiesTh3Cond1_and_Cond2 {P : Type*} [PartialOrder P] [BoundedOrder P]
    (hbool : IsBooleanPoset P) :
    SatisfiesTh3Cond1 P ∧ SatisfiesTh3Cond2 P := by
  have _ : IsDistributivePoset P := hbool.1
  obtain ⟨f, hortho, hf⟩ := boolean_complElem_unique_spec hbool
  refine ⟨fun x y u hu ↦ ?_, fun x y u hu ↦ ?_⟩
  · rw [hf x, boolean_upperCone_compl_lowerCone hortho x y] at hu
    intro _ hw
    rw [Set.mem_singleton_iff.mp hw]
    exact hu (Set.mem_insert_of_mem (f x) rfl)
  · rw [hf x, boolean_lowerCone_upperCone_compl hortho x y] at hu
    intro _ hw
    rw [Set.mem_singleton_iff.mp hw]
    exact hu (Set.mem_insert_of_mem x rfl)

end Theorem49

/-! ### Theorem 4.12, Remark 4.13, Modularity, and Corollary 4.14 -/

section Theorem412AndCorollary414

section OdotHookEquivalences

variable {P : Type*} [PartialOrder P] [BoundedOrder P]

/-- $a \odot b \le c \iff L(b, U(a, b^+)) \subseteq L(c)$ in a finite-length bounded poset. -/
theorem opOdot_setLe_iff (hfl : IsFiniteLengthPoset P) (a b c : P) :
    setLe (opOdot a b) {c} ↔ lowerCone ({b} ∪ upperCone ({a} ∪ complElem b)) ⊆ lowerCone {c} := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx _ hc ↦ ?_⟩
  · obtain ⟨m, hm, hxm⟩ :=
      setLe₁_self_maxSet hfl (lowerCone ({b} ∪ upperCone ({a} ∪ complElem b))) hx
    rw [mem_lowerCone_iff]
    intro _ hw
    rw [Set.mem_singleton_iff.mp hw]
    exact hxm.trans (h hm (Set.mem_singleton c))
  · rw [Set.mem_singleton_iff.mp hc]
    exact h (mem_maxSet_iff.mp hx).1 (Set.mem_singleton c)

/-- $a \le b \hookrightarrow c \iff U(b^+, L(b, c)) \subseteq U(a)$ in a finite-length bounded
poset. -/
theorem setLe_opHook_iff (hfl : IsFiniteLengthPoset P) (a b c : P) :
    setLe {a} (opHook b c) ↔ upperCone (complElem b ∪ lowerCone {b, c}) ⊆ upperCone {a} := by
  refine ⟨fun h x hx ↦ ?_, fun h _ ha x hx ↦ ?_⟩
  · obtain ⟨m, hm, hmx⟩ := minSet_setLe₂_self hfl (upperCone (complElem b ∪ lowerCone {b, c})) hx
    rw [mem_upperCone_iff]
    intro _ hw
    rw [Set.mem_singleton_iff.mp hw]
    exact (h (Set.mem_singleton a) hm).trans hmx
  · rw [Set.mem_singleton_iff.mp ha]
    exact h (mem_minSet_iff.mp hx).1 (Set.mem_singleton a)

end OdotHookEquivalences

/-- Condition (3) of Theorem 4.12: $U(x^+, L(x, U(x^+, y))) \subseteq U(y)$ for all $x, y \in P$.
-/
def SatisfiesTh4Cond3 (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  ∀ x y : P, upperCone (complElem x ∪ lowerCone ({x} ∪ upperCone (complElem x ∪ {y}))) ⊆
    upperCone {y}

/-- Condition (4) of Theorem 4.12: $L(x, U(x^+, L(x, y))) \subseteq L(y)$ for all $x, y \in P$. -/
def SatisfiesTh4Cond4 (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  ∀ x y : P, lowerCone ({x} ∪ upperCone (complElem x ∪ lowerCone {x, y})) ⊆ lowerCone {y}

/-- **Theorem 4.12** (`\label{th4}`), part (i): condition (3) implies
$x \odot y \le z \implies x \le y \hookrightarrow z$. -/
theorem theorem4_12_i {P : Type*} [PartialOrder P] [BoundedOrder P]
    (hfl : IsFiniteLengthPoset P) (h3 : SatisfiesTh4Cond3 P) (a b c : P)
    (h : setLe (opOdot a b) {c}) :
    setLe {a} (opHook b c) := by
  have hsub : lowerCone ({b} ∪ upperCone ({a} ∪ complElem b)) ⊆ lowerCone {c} :=
    (opOdot_setLe_iff hfl a b c).mp h
  rw [setLe_opHook_iff hfl]
  intro u hu
  rw [upperCone_union_eq_inter] at hu
  apply h3 b a
  rw [upperCone_union_eq_inter]
  refine ⟨hu.1, fun z hz ↦ ?_⟩
  rw [lowerCone_union_eq_inter] at hz
  apply hu.2
  intro w hw
  rcases Set.mem_insert_iff.mp hw with rfl | hw'
  · exact hz.1 (Set.mem_singleton w)
  · rw [Set.mem_singleton_iff.mp hw']
    refine hsub ?_ (Set.mem_singleton c)
    rw [lowerCone_union_eq_inter, Set.union_comm {a} (complElem b)]
    exact hz

/-- **Theorem 4.12** (`\label{th4}`), part (ii): condition (4) implies
$x \le y \hookrightarrow z \implies x \odot y \le z$. -/
theorem theorem4_12_ii {P : Type*} [PartialOrder P] [BoundedOrder P]
    (hfl : IsFiniteLengthPoset P) (h4 : SatisfiesTh4Cond4 P) (a b c : P)
    (h : setLe {a} (opHook b c)) :
    setLe (opOdot a b) {c} := by
  have hsub : upperCone (complElem b ∪ lowerCone {b, c}) ⊆ upperCone {a} :=
    (setLe_opHook_iff hfl a b c).mp h
  rw [opOdot_setLe_iff hfl]
  intro u hu
  rw [lowerCone_union_eq_inter] at hu
  apply h4 b c
  rw [lowerCone_union_eq_inter]
  refine ⟨hu.1, fun z hz ↦ ?_⟩
  rw [upperCone_union_eq_inter] at hz
  apply hu.2
  rw [upperCone_union_eq_inter]
  refine ⟨fun _ ha ↦ ?_, hz.1⟩
  rw [Set.mem_singleton_iff.mp ha]
  refine hsub ?_ (Set.mem_singleton a)
  rw [upperCone_union_eq_inter]
  exact hz

/-- **Theorem 4.12** (`\label{th4}`): residuation conditions (3) and (4) for
$(\odot, \hookrightarrow)$. -/
theorem theorem4_12 {P : Type*} [PartialOrder P] [BoundedOrder P]
    (hfl : IsFiniteLengthPoset P) :
    (SatisfiesTh4Cond3 P → ∀ x y z : P, setLe (opOdot x y) {z} → setLe {x} (opHook y z)) ∧
      (SatisfiesTh4Cond4 P → ∀ x y z : P, setLe {x} (opHook y z) → setLe (opOdot x y) {z}) :=
  ⟨theorem4_12_i hfl, theorem4_12_ii hfl⟩

/-- **Remark 4.13**: every Boolean poset satisfies conditions (3) and (4) of Theorem 4.12. -/
theorem booleanPoset_satisfiesTh4Cond3_and_Cond4 {P : Type*} [PartialOrder P] [BoundedOrder P]
    (hbool : IsBooleanPoset P) :
    SatisfiesTh4Cond3 P ∧ SatisfiesTh4Cond4 P := by
  have _ : IsDistributivePoset P := hbool.1
  obtain ⟨f, hortho, hf⟩ := boolean_complElem_unique_spec hbool
  refine ⟨fun x y u hu ↦ ?_, fun x y u hu ↦ ?_⟩
  · rw [hf x, boolean_lowerCone_upperCone_compl hortho x y,
      boolean_upperCone_compl_lowerCone hortho x y] at hu
    intro _ hw
    rw [Set.mem_singleton_iff.mp hw]
    exact hu (Set.mem_insert_of_mem (f x) rfl)
  · rw [hf x, boolean_upperCone_compl_lowerCone hortho x y,
      ← Set.singleton_union (a := f x), boolean_lowerCone_upperCone_compl hortho x y] at hu
    intro _ hw
    rw [Set.mem_singleton_iff.mp hw]
    exact hu (Set.mem_insert_of_mem x rfl)

/-- `Fig8Poset` satisfies condition (3) of Theorem 4.12 (lines 1032–1040). -/
theorem fig8Poset_satisfiesTh4Cond3 : SatisfiesTh4Cond3 Fig8Poset := by
  intro x y u hu
  by_cases hx : x = .one
  · subst hx
    rw [upperCone_union_eq_inter] at hu
    have hlow : y ∈ lowerCone ({.one} ∪ upperCone (complElem .one ∪ {y})) := by
      rw [lowerCone_union_eq_inter]
      refine ⟨fun _ hw ↦ hw ▸ le_top, fun v hv ↦ hv (Or.inr (Set.mem_singleton y))⟩
    intro _ hw
    rw [Set.mem_singleton_iff.mp hw]
    exact hu.2 hlow
  · rw [upperCone_union_eq_inter, fig8Poset_upperCone_complElem] at hu
    simp only [hx, ↓reduceIte] at hu
    rw [Set.mem_singleton_iff.mp hu.1]
    exact top_mem_upperBounds _

/-- A partial order `P` is *modular* if $x \le z$ implies
$L(U(x, y) \cup \{z\}) = L(U(\{x\} \cup L(y, z)))$ for all $x, y, z \in P$. -/
class IsModularPoset (P : Type*) [PartialOrder P] : Prop where
  /-- Lower-cone modular identity. -/
  lowerCone_upperCone_eq :
    ∀ x y z : P, x ≤ z →
      lowerCone (upperCone {x, y} ∪ {z}) = lowerCone (upperCone ({x} ∪ lowerCone {y, z}))

/-- Characterization of `IsModularPoset` via the lower-cone modular law (line 1044):
$x \le z \implies L(U(x, y), z) = L(U(x, L(y, z)))$. -/
theorem isModularPoset_iff_lowerCone_upperCone {P : Type*} [PartialOrder P] :
    IsModularPoset P ↔
      ∀ x y z : P, x ≤ z →
        lowerCone (upperCone {x, y} ∪ {z}) = lowerCone (upperCone ({x} ∪ lowerCone {y, z})) :=
  ⟨fun h ↦ h.lowerCone_upperCone_eq, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsModularPoset` via the upper-cone modular law (line 1043):
$z \le x \implies U(L(x, y), z) = U(L(x, U(y, z)))$. -/
theorem isModularPoset_iff_upperCone_lowerCone {P : Type*} [PartialOrder P] :
    IsModularPoset P ↔
      ∀ x y z : P, z ≤ x →
        upperCone (lowerCone {x, y} ∪ {z}) = upperCone (lowerCone ({x} ∪ upperCone {y, z})) := by
  rw [isModularPoset_iff_lowerCone_upperCone]
  refine ⟨fun h x y z hzx ↦ Set.Subset.antisymm ?_ ?_,
    fun h x y z hxz ↦ Set.Subset.antisymm ?_ ?_⟩
  · intro u hu t ht
    have ht' : t ∈ lowerCone (upperCone {z, y} ∪ {x}) := by
      rintro v (hv | hv)
      · exact ht (Or.inr (by rwa [Set.pair_comm]))
      · exact ht (Or.inl hv)
    rw [h z y x hzx] at ht'
    refine ht' ?_
    rintro w (hw | hw)
    · exact hu (Or.inr hw)
    · exact hu (Or.inl (by rwa [Set.pair_comm]))
  · intro u hu w hw
    refine hu ?_
    rcases hw with hw | hw
    · rintro v (hv | hv)
      · rw [Set.mem_singleton_iff.mp hv]
        exact hw (Set.mem_insert x {y})
      · exact (hw (Set.mem_insert_of_mem x rfl)).trans (hv (Set.mem_insert y {z}))
    · rw [Set.mem_singleton_iff.mp hw]
      rintro v (hv | hv)
      · rw [Set.mem_singleton_iff.mp hv]
        exact hzx
      · exact hv (Set.mem_insert_of_mem y rfl)
  · intro t ht u hu
    have hu' : u ∈ upperCone (lowerCone {z, y} ∪ {x}) := by
      rintro w (hw | hw)
      · exact hu (Or.inr (by rwa [Set.pair_comm]))
      · exact hu (Or.inl hw)
    rw [h z y x hxz] at hu'
    refine hu' ?_
    rintro v (hv | hv)
    · exact ht (Or.inr hv)
    · exact ht (Or.inl (by rwa [Set.pair_comm]))
  · intro t ht v hv
    refine ht ?_
    rcases hv with hv | hv
    · rintro w (hw | hw)
      · rw [Set.mem_singleton_iff.mp hw]
        exact hv (Set.mem_insert x {y})
      · exact (hw (Set.mem_insert y {z})).trans (hv (Set.mem_insert_of_mem x rfl))
    · rw [Set.mem_singleton_iff.mp hv]
      rintro w (hw | hw)
      · rw [Set.mem_singleton_iff.mp hw]
        exact hxz
      · exact hw (Set.mem_insert_of_mem y rfl)

/-- Modularity of a poset `P` (lines 1041–1045): `IsModularPoset P` is equivalent to the
conjunction of both dual cone-modularity identities. -/
theorem isModularPoset_iff_dual_cone_identities {P : Type*} [PartialOrder P] :
    IsModularPoset P ↔
      (∀ x y z : P, z ≤ x →
        upperCone (lowerCone {x, y} ∪ {z}) = upperCone (lowerCone ({x} ∪ upperCone {y, z}))) ∧
      (∀ x y z : P, x ≤ z →
        lowerCone (upperCone {x, y} ∪ {z}) = lowerCone (upperCone ({x} ∪ lowerCone {y, z}))) :=
  ⟨fun h ↦ ⟨isModularPoset_iff_upperCone_lowerCone.mp h,
    isModularPoset_iff_lowerCone_upperCone.mp h⟩,
   fun ⟨_, h2⟩ ↦ isModularPoset_iff_lowerCone_upperCone.mpr h2⟩

/-- Set-lifted modularity hypothesis (5) of Corollary 4.14. -/
def SatisfiesStrongModularity1 (P : Type*) [PartialOrder P] : Prop :=
  ∀ (y : P) (A C : Set P), A.Nonempty → C.Nonempty → setLe C A →
    upperCone (lowerCone (A ∪ {y}) ∪ C) = upperCone (lowerCone (A ∪ upperCone ({y} ∪ C)))

/-- Set-lifted modularity hypothesis (6) of Corollary 4.14. -/
def SatisfiesStrongModularity2 (P : Type*) [PartialOrder P] : Prop :=
  ∀ (z : P) (A B : Set P), A.Nonempty → B.Nonempty → setLe A {z} →
    lowerCone (upperCone (A ∪ B) ∪ {z}) = lowerCone (upperCone (A ∪ lowerCone (B ∪ {z})))

/-- **Corollary 4.14** (`\label{cor1}`), part (i): strong modularity condition (5) implies
condition (3) and hence $x \odot y \le z \implies x \le y \hookrightarrow z$. -/
theorem corollary4_14_i {P : Type*} [PartialOrder P] [BoundedOrder P] [IsComplementedPoset P]
    (hfl : IsFiniteLengthPoset P) (h5 : SatisfiesStrongModularity1 P) (x y z : P)
    (h : setLe (opOdot x y) {z}) :
    setLe {x} (opHook y z) := by
  apply theorem4_12_i hfl _ x y z h
  intro a b
  have hA : (upperCone (complElem a ∪ {b})).Nonempty := ⟨⊤, fun _ _ ↦ le_top⟩
  have hC : (complElem a).Nonempty :=
    let ⟨c, hc⟩ := (isComplementedPoset_iff P).mp inferInstance a
    ⟨c, mem_complElem_iff.mpr hc⟩
  have hCA : setLe (complElem a) (upperCone (complElem a ∪ {b})) :=
    fun _ hc _ hu ↦ hu (Or.inl hc)
  have hmod := h5 a (upperCone (complElem a ∪ {b})) (complElem a) hA hC hCA
  rw [Set.union_comm _ (complElem a), Set.union_comm (upperCone (complElem a ∪ {b})) {a}] at hmod
  rw [hmod]
  have htop : upperCone ({a} ∪ complElem a) = {⊤} := by
    ext w
    simp only [mem_upperCone_iff, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun hwt ↦ hwt ▸ fun _ _ ↦ le_top⟩
    obtain ⟨c, hc⟩ := (isComplementedPoset_iff P).mp inferInstance a
    exact top_le_iff.mp
      (hc.codisjoint (hw a (Or.inl rfl)) (hw c (Or.inr (mem_complElem_iff.mpr hc))))
  rw [htop]
  have hunion : upperCone (complElem a ∪ {b}) ∪ {⊤} = upperCone (complElem a ∪ {b}) :=
    Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr fun _ _ ↦ le_top)
  rw [hunion]
  have hulu : upperCone (lowerCone (upperCone (complElem a ∪ {b}))) =
      upperCone (complElem a ∪ {b}) :=
    upperCone_lowerCone_upperCone (complElem a ∪ {b})
  rw [hulu]
  intro w hw _ hb'
  rw [Set.mem_singleton_iff.mp hb']
  exact hw (Or.inr (Set.mem_singleton b))

/-- **Corollary 4.14** (`\label{cor1}`), part (ii): strong modularity condition (6) implies
condition (4) and hence $x \le y \hookrightarrow z \implies x \odot y \le z$.
Note: in the arXiv `v1` source statement, the second clause repeats $x \odot y \le z \implies
x \le y \hookrightarrow z$ by a typographical duplication, whereas the source proof derives
condition (4) and applies Theorem 4.12 to obtain the converse implication formalized here. -/
theorem corollary4_14_ii {P : Type*} [PartialOrder P] [BoundedOrder P] [IsComplementedPoset P]
    (hfl : IsFiniteLengthPoset P) (h6 : SatisfiesStrongModularity2 P) (x y z : P)
    (h : setLe {x} (opHook y z)) :
    setLe (opOdot x y) {z} := by
  apply theorem4_12_ii hfl _ x y z h
  intro a b
  have hA : (lowerCone {a, b}).Nonempty := ⟨⊥, fun _ _ ↦ bot_le⟩
  have hB : (complElem a).Nonempty :=
    let ⟨c, hc⟩ := (isComplementedPoset_iff P).mp inferInstance a
    ⟨c, mem_complElem_iff.mpr hc⟩
  have hAz : setLe (lowerCone {a, b}) {a} :=
    fun _ hu _ ha ↦ (Set.mem_singleton_iff.mp ha) ▸ hu (Set.mem_insert a {b})
  have hmod := h6 a (lowerCone {a, b}) (complElem a) hA hB hAz
  rw [Set.union_comm _ {a}, Set.union_comm (lowerCone {a, b}) (complElem a)] at hmod
  rw [hmod]
  have hbot : lowerCone (complElem a ∪ {a}) = {⊥} := by
    ext w
    simp only [mem_lowerCone_iff, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun hwb ↦ hwb ▸ fun _ _ ↦ bot_le⟩
    obtain ⟨c, hc⟩ := (isComplementedPoset_iff P).mp inferInstance a
    exact le_bot_iff.mp
      (hc.symm.disjoint (hw c (Or.inl (mem_complElem_iff.mpr hc))) (hw a (Or.inr rfl)))
  rw [hbot]
  have hunion : lowerCone {a, b} ∪ {⊥} = lowerCone {a, b} :=
    Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr fun _ _ ↦ bot_le)
  rw [hunion]
  have hlul : lowerCone (upperCone (lowerCone {a, b})) = lowerCone {a, b} :=
    lowerCone_upperCone_lowerCone {a, b}
  rw [hlul]
  intro w hw _ hb'
  rw [Set.mem_singleton_iff.mp hb']
  exact hw (Set.mem_insert_of_mem a rfl)

/-- **Corollary 4.14** (`\label{cor1}`): strong modularity conditions (5) and (6) imply the
residuation implications for $(\odot, \hookrightarrow)$ (see `corollary4_14_ii` and
`README.md` regarding the typographical duplication in the arXiv `v1` statement of part (ii)). -/
theorem corollary4_14 {P : Type*} [PartialOrder P] [BoundedOrder P] [IsComplementedPoset P]
    (hfl : IsFiniteLengthPoset P) :
    (SatisfiesStrongModularity1 P →
        ∀ x y z : P, setLe (opOdot x y) {z} → setLe {x} (opHook y z)) ∧
      (SatisfiesStrongModularity2 P →
        ∀ x y z : P, setLe {x} (opHook y z) → setLe (opOdot x y) {z}) :=
  ⟨corollary4_14_i hfl, corollary4_14_ii hfl⟩

end Theorem412AndCorollary414

end Papers.arxiv_2510_24586
