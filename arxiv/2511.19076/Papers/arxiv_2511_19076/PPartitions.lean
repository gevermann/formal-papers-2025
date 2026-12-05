module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matjaž Konvalinka, T. Kyle Petersen, "The
   Eulerian numbers can D.I.E", arXiv:2511.19076, https://arxiv.org/abs/2511.19076. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19076.BarredPermutations
public import PaperLib.Order.Extension.LinearExtension

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# P-Partitions, P-Eulerian Numbers, and the D.I.E. Alternating Sum Formula

Formalizes Section 1.2 of Konvalinka and Petersen, *The Eulerian numbers can D.I.E.*
(`arXiv:2511.19076`, `sec:p-partitions`):
- Linear extensions `IsPosetLinearExtension`, the set `posetLinearExtensions P`, and the
  $P$-Eulerian numbers `posetEulerianNumber P k` ($\langle \begin{smallmatrix} P \\ k
  \end{smallmatrix} \rangle$), specializing to classical Eulerian numbers on the discrete poset
  (`posetEulerianNumber_discrete`, `posetEulerianNumber_bot`).
- $P$-partitions (`IsPPartition`) and $\pi$-partitions (`IsPiPartition`), together with the
  canonical lexicographic decomposition `\eqref{eq:Ap}`
  (`isPPartition_iff_exists_unique_linearExtension`).
- The order polynomial evaluation $\Omega_P(k)$ (`orderPolyCount`), its discrete-poset value
  `(k + 1) ^ n` (`orderPolyCount_discrete`, `orderPolyCount_bot`), and the bijection between
  $P$-compatible barred permutations and bounded $P$-partitions
  (`pCompatibleBarredPermEquivPPartition`, `card_pCompatibleBarredPerm`).
- $P$-compatible anchored barred permutations `AnchoredBarredPermOfPoset P k`, float-count slices
  `AnchoredBarredPermOfPosetWithFloats P k i` (`card_anchoredBarredPermOfPosetWithFloats`), the
  permutation-fiber decomposition `\eqref{eq:Bp}`
  (`sum_sign_anchoredBarredPermOfPoset_eq_sum_perm`), and the alternating sum formula
  `\eqref{eq:Peul}` (`posetEulerianNumber_eq_alternating_sum`) under standard Lean axioms.
- Concrete worked poset examples from Figures `fig:LP` (`vPoset3`) and `fig:example`
  (`examplePoset5`).

## Main declarations

- `Papers.«arxiv-2511.19076».IsPosetLinearExtension`,
  `Papers.«arxiv-2511.19076».posetLinearExtensions`,
  `Papers.«arxiv-2511.19076».posetEulerianNumber`,
  `Papers.«arxiv-2511.19076».posetEulerianNumber_bot`: poset linear extensions and
  $P$-Eulerian numbers.
- `Papers.«arxiv-2511.19076».IsPPartition`,
  `Papers.«arxiv-2511.19076».IsPiPartition`,
  `Papers.«arxiv-2511.19076».isPPartition_iff_exists_unique_linearExtension`: $P$-partitions,
  $\pi$-partitions, and Equation `\eqref{eq:Ap}`.
- `Papers.«arxiv-2511.19076».orderPolyCount`,
  `Papers.«arxiv-2511.19076».orderPolyCount_bot`,
  `Papers.«arxiv-2511.19076».pCompatibleBarredPermEquivPPartition`,
  `Papers.«arxiv-2511.19076».card_pCompatibleBarredPerm`: order polynomial count $\Omega_P(k)$ and
  bijection with $P$-compatible barred permutations.
- `Papers.«arxiv-2511.19076».AnchoredBarredPermOfPoset`,
  `Papers.«arxiv-2511.19076».AnchoredBarredPermOfPosetWithFloats`,
  `Papers.«arxiv-2511.19076».card_anchoredBarredPermOfPosetWithFloats`,
  `Papers.«arxiv-2511.19076».sum_sign_anchoredBarredPermOfPoset_eq_sum_perm`,
  `Papers.«arxiv-2511.19076».posetEulerianNumber_eq_alternating_sum`: Equation `\eqref{eq:Bp}` and
  Equation `\eqref{eq:Peul}`.
- `Papers.«arxiv-2511.19076».vPoset3`, `Papers.«arxiv-2511.19076».examplePoset5`: worked poset
  examples from Figures `fig:LP` and `fig:example`.

## Source correspondence

Compiled source `EulerianDIE_arxiv.tex` (`arXiv:2511.19076`,
Section 1.2):
- Lines 281–310, Figure `fig:LP`: `IsPosetLinearExtension`, `posetLinearExtensions`,
  `posetEulerianNumber`, `posetEulerianNumber_bot`, `vPoset3`.
- Lines 314–341, Equation `\eqref{eq:Ap}`: `IsPPartition`, `IsPiPartition`,
  `isPPartition_iff_exists_unique_linearExtension`.
- Lines 343–354, Equation `\eqref{eq:Peul}`: `orderPolyCount`, `orderPolyCount_bot`,
  `pCompatibleBarredPermEquivPPartition`, `card_pCompatibleBarredPerm`,
  `posetEulerianNumber_eq_alternating_sum`.
- Lines 356–371, Figure `fig:example`: `examplePoset5`.
- Lines 373–388, Equation `\eqref{eq:Bp}`: `AnchoredBarredPermOfPoset`,
  `AnchoredBarredPermOfPosetWithFloats`, `card_anchoredBarredPermOfPosetWithFloats`,
  `sum_sign_anchoredBarredPermOfPoset_eq_sum_perm`.
-/

@[expose] public section

namespace Papers.arxiv_2511_19076

open scoped Finset

/-! ### 1. Linear Extensions of Finite Posets and $P$-Eulerian Numbers -/

/-- A permutation `π : Equiv.Perm (Fin n)` is a linear extension of a partial order
`P : PartialOrder (Fin n)` when `P.le (π a) (π b)` implies `a ≤ b` (so `π` lists `P` from
bottom to top in one-line notation). -/
def IsPosetLinearExtension {n : ℕ} (P : PartialOrder (Fin n)) (π : Equiv.Perm (Fin n)) : Prop :=
  @Equiv.IsLinearExtension (Fin n) (Fin n) _ P.toLE π

/-- Classical decidability instance for `IsPosetLinearExtension`. -/
noncomputable local instance instDecidableIsPosetLinearExtension {n : ℕ}
    (P : PartialOrder (Fin n)) (π : Equiv.Perm (Fin n)) :
    Decidable (IsPosetLinearExtension P π) := by
  classical
  exact inferInstance

/-- The discrete partial order (antichain) on `Fin n`, in which `a ≤ b` if and only if `a = b`. -/
@[instance_reducible]
def discretePartialOrder (n : ℕ) : PartialOrder (Fin n) where
  le a b := a = b
  lt _ _ := False
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun ⟨hab, hba⟩ ↦ hba hab.symm⟩
  le_refl _ := rfl
  le_trans _ _ _ hab hbc := hab.trans hbc
  le_antisymm _ _ hab _ := hab

/-- Bottom `PartialOrder (Fin n)` instance given by the discrete antichain order. -/
local instance instBotPartialOrderFin {n : ℕ} : Bot (PartialOrder (Fin n)) :=
  ⟨discretePartialOrder n⟩

section PosetLinearExtensions

/-- Definitional characterization of `IsPosetLinearExtension`. -/
theorem isPosetLinearExtension_def {n : ℕ} {P : PartialOrder (Fin n)} {π : Equiv.Perm (Fin n)} :
    IsPosetLinearExtension P π ↔ ∀ ⦃a b : Fin n⦄, P.le (π a) (π b) → a ≤ b :=
  Iff.rfl

/-- Strict-order characterization of `IsPosetLinearExtension`: `π` is a linear extension of `P`
if and only if `P.lt (π a) (π b)` implies `a < b`. -/
theorem isPosetLinearExtension_iff_lt {n : ℕ} {P : PartialOrder (Fin n)}
    {π : Equiv.Perm (Fin n)} :
    IsPosetLinearExtension P π ↔ ∀ ⦃a b : Fin n⦄, P.lt (π a) (π b) → a < b := by
  refine ⟨fun h a b hlt ↦ ?_, fun h a b hle ↦ ?_⟩
  · obtain ⟨hp_le, hp_nge⟩ := (P.lt_iff_le_not_ge (π a) (π b)).mp hlt
    have hab : (a : ℕ) ≤ (b : ℕ) := h hp_le
    have hne : (a : ℕ) ≠ (b : ℕ) := fun heq ↦ by
      have hab_eq : a = b := Fin.ext heq
      subst hab_eq
      exact hp_nge (P.le_refl _)
    exact Fin.lt_def.mpr (by omega)
  · by_cases hab : a = b
    · subst hab
      exact Fin.le_def.mpr (Nat.le_refl _)
    · have hp_lt : P.lt (π a) (π b) :=
        (P.lt_iff_le_not_ge (π a) (π b)).mpr
          ⟨hle, fun hge ↦ hab (π.injective (P.le_antisymm _ _ hle hge))⟩
      exact Fin.le_def.mpr (Nat.le_of_lt (Fin.lt_def.mp (h hp_lt)))

/-- A linear extension `π` of `P` reflects strict `P`-inequality: `P.lt (π a) (π b)` implies
`a < b`. -/
theorem IsPosetLinearExtension.lt_of_lt {n : ℕ} {P : PartialOrder (Fin n)}
    {π : Equiv.Perm (Fin n)} (hπ : IsPosetLinearExtension P π) {a b : Fin n}
    (hab : P.lt (π a) (π b)) : a < b :=
  isPosetLinearExtension_iff_lt.mp hπ hab

/-- The inverse of a linear extension `π` of `P` preserves weak `P`-inequality: `P.le x y`
implies `π.symm x ≤ π.symm y`. -/
theorem IsPosetLinearExtension.symm_le_of_le {n : ℕ} {P : PartialOrder (Fin n)}
    {π : Equiv.Perm (Fin n)} (hπ : IsPosetLinearExtension P π) {x y : Fin n}
    (hxy : P.le x y) : π.symm x ≤ π.symm y := by
  apply hπ
  simpa only [Equiv.apply_symm_apply] using hxy

/-- The inverse of a linear extension `π` of `P` preserves strict `P`-inequality: `P.lt x y`
implies `π.symm x < π.symm y`. -/
theorem IsPosetLinearExtension.symm_lt_of_lt {n : ℕ} {P : PartialOrder (Fin n)}
    {π : Equiv.Perm (Fin n)} (hπ : IsPosetLinearExtension P π) {x y : Fin n}
    (hxy : P.lt x y) : π.symm x < π.symm y := by
  apply hπ.lt_of_lt
  simpa only [Equiv.apply_symm_apply] using hxy

/-- The finite set `\mathcal{L}(P)` of all linear extensions of `P : PartialOrder (Fin n)`. -/
noncomputable def posetLinearExtensions {n : ℕ} (P : PartialOrder (Fin n)) :
    Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ IsPosetLinearExtension P π

/-- Membership characterization for `posetLinearExtensions P`. -/
@[simp, grind =]
theorem mem_posetLinearExtensions_iff {n : ℕ} {P : PartialOrder (Fin n)}
    {π : Equiv.Perm (Fin n)} :
    π ∈ posetLinearExtensions P ↔ IsPosetLinearExtension P π := by
  classical
  simp [posetLinearExtensions]

/-- Computable filter representation of `posetLinearExtensions P` when `P.le` is decidable. -/
theorem posetLinearExtensions_eq_filter {n : ℕ} (P : PartialOrder (Fin n))
    [DecidableRel P.le] :
    posetLinearExtensions P =
      Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        ∀ a b : Fin n, P.le (π a) (π b) → a ≤ b := by
  ext π
  simp only [mem_posetLinearExtensions_iff, isPosetLinearExtension_def, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- The $P$-Eulerian number $\langle \begin{smallmatrix} P \\ k \end{smallmatrix} \rangle$,
counting linear extensions of `P` with exactly `k` descents. -/
noncomputable def posetEulerianNumber {n : ℕ} (P : PartialOrder (Fin n)) (k : ℕ) : ℕ :=
  #(posetLinearExtensions P |>.filter fun π : Equiv.Perm (Fin n) ↦ des π = k)

/-- Definitional equation for `posetEulerianNumber`. -/
theorem posetEulerianNumber_def {n : ℕ} (P : PartialOrder (Fin n)) (k : ℕ) :
    posetEulerianNumber P k =
      #(posetLinearExtensions P |>.filter fun π : Equiv.Perm (Fin n) ↦ des π = k) :=
  rfl

/-- Computable filter formula for `posetEulerianNumber P k` when `P.le` is decidable. -/
theorem posetEulerianNumber_eq_filter {n : ℕ} (P : PartialOrder (Fin n)) (k : ℕ)
    [DecidableRel P.le] :
    posetEulerianNumber P k =
      #((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          ∀ a b : Fin n, P.le (π a) (π b) → a ≤ b).filter fun π ↦ des π = k) := by
  rw [posetEulerianNumber_def, posetLinearExtensions_eq_filter]

/-- Every permutation is a linear extension of `discretePartialOrder n` (the antichain on
`Fin n`). -/
@[simp]
theorem isPosetLinearExtension_discrete {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsPosetLinearExtension (discretePartialOrder n) π := by
  intro a b hab
  exact (π.injective hab).le

/-- Every permutation is a linear extension of the discrete partial order `⊥` (the antichain on
`Fin n`). -/
@[simp]
theorem isPosetLinearExtension_bot {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsPosetLinearExtension (⊥ : PartialOrder (Fin n)) π :=
  isPosetLinearExtension_discrete π

/-- On `discretePartialOrder n`, every permutation is a linear extension. -/
@[simp, grind =]
theorem posetLinearExtensions_discrete (n : ℕ) :
    posetLinearExtensions (discretePartialOrder n) = Finset.univ := by
  ext π
  simp

/-- On the discrete partial order `⊥`, every permutation is a linear extension. -/
@[simp, grind =]
theorem posetLinearExtensions_bot (n : ℕ) :
    posetLinearExtensions (⊥ : PartialOrder (Fin n)) = Finset.univ :=
  posetLinearExtensions_discrete n

/-- For `discretePartialOrder n`, the $P$-Eulerian number
$\langle \begin{smallmatrix} P \\ k \end{smallmatrix} \rangle$ reduces to the ordinary
Eulerian number $\langle \begin{smallmatrix} n \\ k \end{smallmatrix} \rangle$. -/
@[simp, grind =]
theorem posetEulerianNumber_discrete (n k : ℕ) :
    posetEulerianNumber (discretePartialOrder n) k = eulerianNumber n k := by
  rw [posetEulerianNumber_def, posetLinearExtensions_discrete, eulerianNumber_def]

/-- For the discrete poset (antichain) `⊥` on `Fin n`, the $P$-Eulerian number
$\langle \begin{smallmatrix} P \\ k \end{smallmatrix} \rangle$ reduces to the ordinary
Eulerian number $\langle \begin{smallmatrix} n \\ k \end{smallmatrix} \rangle$. -/
@[simp, grind =]
theorem posetEulerianNumber_bot (n k : ℕ) :
    posetEulerianNumber (⊥ : PartialOrder (Fin n)) k = eulerianNumber n k :=
  posetEulerianNumber_discrete n k

end PosetLinearExtensions

/-! ### 2. $P$-Partitions, $\pi$-Partitions, and Lexicographic Decomposition `\eqref{eq:Ap}` -/

/-- A $P$-partition for `P : PartialOrder (Fin n)` is a function `f : Fin n → ℕ` such that for
every strict relation `P.lt i j`, `f i ≤ f j` if `i < j` and `f i < f j` if `j < i`. -/
def IsPPartition {n : ℕ} (P : PartialOrder (Fin n)) (f : Fin n → ℕ) : Prop :=
  ∀ ⦃i j : Fin n⦄, P.lt i j → (i < j → f i ≤ f j) ∧ (j < i → f i < f j)

/-- Classical decidability instance for `IsPPartition`. -/
noncomputable local instance instDecidableIsPPartition {n : ℕ} (P : PartialOrder (Fin n))
    (f : Fin n → ℕ) : Decidable (IsPPartition P f) := by
  classical
  exact inferInstance

section PPartitions

/-- Definitional characterization of `IsPPartition`. -/
theorem isPPartition_def {n : ℕ} {P : PartialOrder (Fin n)} {f : Fin n → ℕ} :
    IsPPartition P f ↔
      ∀ ⦃i j : Fin n⦄, P.lt i j → (i < j → f i ≤ f j) ∧ (j < i → f i < f j) :=
  Iff.rfl

/-- Along a natural ascent `i < j` with `P.lt i j`, a $P$-partition satisfies `f i ≤ f j`. -/
theorem IsPPartition.le_of_lt_of_lt {n : ℕ} {P : PartialOrder (Fin n)} {f : Fin n → ℕ}
    (hf : IsPPartition P f) {i j : Fin n} (hp : P.lt i j) (hij : i < j) : f i ≤ f j :=
  (hf hp).1 hij

/-- Along a natural descent `j < i` with `P.lt i j`, a $P$-partition satisfies `f i < f j`. -/
theorem IsPPartition.lt_of_lt_of_gt {n : ℕ} {P : PartialOrder (Fin n)} {f : Fin n → ℕ}
    (hf : IsPPartition P f) {i j : Fin n} (hp : P.lt i j) (hji : j < i) : f i < f j :=
  (hf hp).2 hji

/-- Every $P$-partition is weakly order-preserving with respect to `P.lt`. -/
theorem IsPPartition.le_of_lt {n : ℕ} {P : PartialOrder (Fin n)} {f : Fin n → ℕ}
    (hf : IsPPartition P f) {i j : Fin n} (hp : P.lt i j) : f i ≤ f j := by
  by_cases hij : (i : ℕ) < (j : ℕ)
  · exact hf.le_of_lt_of_lt hp (Fin.lt_def.mpr hij)
  · by_cases hji : (j : ℕ) < (i : ℕ)
    · exact (hf.lt_of_lt_of_gt hp (Fin.lt_def.mpr hji)).le
    · have heq : i = j := Fin.ext (Nat.le_antisymm (Nat.not_lt.mp hji) (Nat.not_lt.mp hij))
      subst heq
      exact Nat.le_refl _

/-- Every $P$-partition is order-preserving (`P.le i j → f i ≤ f j`). -/
theorem IsPPartition.le_of_le {n : ℕ} {P : PartialOrder (Fin n)} {f : Fin n → ℕ}
    (hf : IsPPartition P f) {i j : Fin n} (hp : P.le i j) : f i ≤ f j := by
  by_cases hij : i = j
  · subst hij
    exact Nat.le_refl _
  · exact hf.le_of_lt ((P.lt_iff_le_not_ge i j).mpr
      ⟨hp, fun hge ↦ hij (P.le_antisymm i j hp hge)⟩)

/-- A $\pi$-partition for `π : Equiv.Perm (Fin n)` is a function `f : Fin n → ℕ` satisfying
`f (π (posLeft r)) ≤ f (π (posRight r))` at every adjacent gap `r : Fin (n - 1)`, with strict
inequality whenever `r ∈ descents π`. -/
def IsPiPartition {n : ℕ} (π : Equiv.Perm (Fin n)) (f : Fin n → ℕ) : Prop :=
  ∀ r : Fin (n - 1),
    f (π (posLeft r)) ≤ f (π (posRight r)) ∧
      (r ∈ descents π → f (π (posLeft r)) < f (π (posRight r)))

/-- Definitional characterization of `IsPiPartition`. -/
theorem isPiPartition_def {n : ℕ} {π : Equiv.Perm (Fin n)} {f : Fin n → ℕ} :
    IsPiPartition π f ↔
      ∀ r : Fin (n - 1),
        f (π (posLeft r)) ≤ f (π (posRight r)) ∧
          (r ∈ descents π → f (π (posLeft r)) < f (π (posRight r))) :=
  Iff.rfl

/-- Lexicographic sorting key `(f x, x)` in `ℕ ×ₗ Fin n` ordering elements by weakly increasing
`f`-value with ties broken by increasing label. -/
def pPartSortKey {n : ℕ} (f : Fin n → ℕ) (x : Fin n) : ℕ ×ₗ Fin n :=
  toLex (f x, x)

private lemma pPartSortKey_injective {n : ℕ} (f : Fin n → ℕ) :
    Function.Injective (pPartSortKey f) := by
  intro x y h
  exact (Prod.mk.inj (toLex.injective h)).2

private lemma pPartSortKey_lt_iff {n : ℕ} (f : Fin n → ℕ) (x y : Fin n) :
    pPartSortKey f x < pPartSortKey f y ↔ f x < f y ∨ (f x = f y ∧ x < y) :=
  Prod.Lex.lt_iff

lemma sortPermOfPPart_card {n : ℕ} (f : Fin n → ℕ) :
    (Finset.univ.image (pPartSortKey f)).card = n := by
  rw [Finset.card_image_of_injective _ (pPartSortKey_injective f),
    Finset.card_univ, Fintype.card_fin]

lemma sortPermOfPPart_hmem {n : ℕ} (f : Fin n → ℕ) (a : Fin n) :
    ∃ x : Fin n,
      pPartSortKey f x =
        (((Finset.univ.image (pPartSortKey f)).orderIsoOfFin (sortPermOfPPart_card f)) a).1 := by
  rcases Finset.mem_image.mp
      (((Finset.univ.image (pPartSortKey f)).orderIsoOfFin (sortPermOfPPart_card f)) a).2 with
    ⟨x, _, hx⟩
  exact ⟨x, hx⟩

/-- The unique permutation `sortPermOfPPart f : Equiv.Perm (Fin n)` sorting `x ↦ (f x, x)`
strictly in lexicographic order `ℕ ×ₗ Fin n`. -/
noncomputable def sortPermOfPPart {n : ℕ} (f : Fin n → ℕ) : Equiv.Perm (Fin n) :=
  let iso : Fin n ≃o (Finset.univ.image (pPartSortKey f)) :=
    (Finset.univ.image (pPartSortKey f)).orderIsoOfFin (sortPermOfPPart_card f)
  let toF : Fin n → Fin n := fun a ↦ Classical.choose (sortPermOfPPart_hmem f a)
  have hspec : ∀ a : Fin n, pPartSortKey f (toF a) = (iso a).1 :=
    fun a ↦ Classical.choose_spec (sortPermOfPPart_hmem f a)
  have hinj : Function.Injective toF := fun a b h ↦ by
    apply iso.injective
    apply Subtype.ext
    rw [← hspec a, ← hspec b, h]
  Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, rfl⟩)

private lemma sortPermOfPPart_apply_key {n : ℕ} (f : Fin n → ℕ) (a : Fin n)
    (hs : (Finset.univ.image (pPartSortKey f)).card = n := sortPermOfPPart_card f) :
    pPartSortKey f (sortPermOfPPart f a) =
      (((Finset.univ.image (pPartSortKey f)).orderIsoOfFin hs) a).1 := by
  dsimp only [sortPermOfPPart, Equiv.ofBijective_apply]
  exact (Classical.choose_spec (sortPermOfPPart_hmem f a)).trans (by congr)

private lemma pPartSortKey_sortPermOfPPart_strictMono {n : ℕ} (f : Fin n → ℕ) :
    StrictMono (fun a : Fin n ↦ pPartSortKey f (sortPermOfPPart f a)) := by
  intro a b hab
  dsimp only
  rw [sortPermOfPPart_apply_key f a, sortPermOfPPart_apply_key f b]
  exact ((Finset.univ.image (pPartSortKey f)).orderIsoOfFin (sortPermOfPPart_card f)).strictMono hab

private lemma sortPermOfPPart_unique {n : ℕ} (f : Fin n → ℕ) (π : Equiv.Perm (Fin n))
    (hmono : StrictMono (fun a : Fin n ↦ pPartSortKey f (π a))) :
    π = sortPermOfPPart f := by
  let s : Finset (ℕ ×ₗ Fin n) := Finset.univ.image (pPartSortKey f)
  have hs : s.card = n := by
    rw [Finset.card_image_of_injective _ (pPartSortKey_injective f),
      Finset.card_univ, Fintype.card_fin]
  let g : Fin n ↪ s :=
    ⟨fun a ↦ ⟨pPartSortKey f (π a), Finset.mem_image.mpr ⟨π a, Finset.mem_univ _, rfl⟩⟩,
      fun a b h ↦ hmono.injective (Subtype.mk.inj h)⟩
  let iso₁ : Fin n ≃o s :=
    RelIso.ofSurjective ⟨g, fun {a b} ↦ hmono.le_iff_le⟩ fun y ↦ by
      rcases Finset.mem_image.mp y.2 with ⟨x, _, hx⟩
      refine ⟨π.symm x, Subtype.ext ?_⟩
      change pPartSortKey f (π (π.symm x)) = y.1
      rw [Equiv.apply_symm_apply, hx]
  have heq : iso₁ = s.orderIsoOfFin hs := Subsingleton.elim _ _
  ext a
  have h1 : pPartSortKey f (π a) = ((s.orderIsoOfFin hs) a).1 :=
    congrArg Subtype.val (congrFun (congrArg DFunLike.coe heq) a)
  have h2 := sortPermOfPPart_apply_key f a hs
  exact congrArg Fin.val (pPartSortKey_injective f (h1.trans h2.symm))

/-- A function `f : Fin n → ℕ` is a $\pi$-partition if and only if `a ↦ (f (π a), π a)` is
strictly monotone in the lexicographic order `ℕ ×ₗ Fin n`. -/
theorem isPiPartition_iff_strictMono_sortKey {n : ℕ} (π : Equiv.Perm (Fin n)) (f : Fin n → ℕ) :
    IsPiPartition π f ↔ StrictMono (fun a : Fin n ↦ pPartSortKey f (π a)) := by
  constructor
  · intro hpi
    have hadj : ∀ r : Fin (n - 1),
        pPartSortKey f (π (posLeft r)) < pPartSortKey f (π (posRight r)) := by
      intro r
      rcases hpi r with ⟨hle, hdes⟩
      rw [pPartSortKey_lt_iff]
      rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · right
        refine ⟨heq, ?_⟩
        have hnot_des : r ∉ descents π := fun hd ↦ (hdes hd).ne heq
        rw [mem_descents_iff, not_lt] at hnot_des
        exact lt_of_le_of_ne hnot_des
          (π.injective.ne (Fin.lt_def.mpr (by simp)).ne)
      · exact Or.inl hlt
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Fin.lt_def.mp hab))
    induction d generalizing a b with
    | zero =>
      let r : Fin (n - 1) := ⟨a, by omega⟩
      have ha : posLeft r = a := rfl
      have hb : posRight r = b := Fin.ext (by rw [val_posRight]; dsimp [r]; omega)
      rw [← ha, ← hb]
      exact hadj r
    | succ d ih =>
      have ha1 : (a : ℕ) + 1 < n := by omega
      let a' : Fin n := ⟨a + 1, ha1⟩
      let r : Fin (n - 1) := ⟨a, by omega⟩
      have ha : posLeft r = a := rfl
      have ha' : posRight r = a' := rfl
      have h1 : pPartSortKey f (π a) < pPartSortKey f (π a') := by
        rw [← ha, ← ha']
        exact hadj r
      exact h1.trans (ih (Fin.lt_def.mpr (by dsimp [a']; omega)) (by dsimp [a']; omega))
  · intro hmono r
    have hlt := (pPartSortKey_lt_iff f (π (posLeft r)) (π (posRight r))).mp
      (hmono (Fin.lt_def.mpr (by simp)))
    rcases hlt with hflt | ⟨hfeq, hplt⟩
    · exact ⟨hflt.le, fun _ ↦ hflt⟩
    · refine ⟨hfeq.le, fun hdes ↦ ?_⟩
      exact absurd (mem_descents_iff.mp hdes) (lt_asymm hplt)

/-- `sortPermOfPPart f` is always a $\pi$-partition permutation for `f`. -/
theorem isPiPartition_sortPermOfPPart {n : ℕ} (f : Fin n → ℕ) :
    IsPiPartition (sortPermOfPPart f) f :=
  (isPiPartition_iff_strictMono_sortKey (sortPermOfPPart f) f).mpr
    (pPartSortKey_sortPermOfPPart_strictMono f)

/-- Uniqueness of the $\pi$-partition permutation: if `IsPiPartition π f`, then
`π = sortPermOfPPart f`. -/
theorem eq_sortPermOfPPart_of_isPiPartition {n : ℕ} {π : Equiv.Perm (Fin n)} {f : Fin n → ℕ}
    (h : IsPiPartition π f) : π = sortPermOfPPart f :=
  sortPermOfPPart_unique f π ((isPiPartition_iff_strictMono_sortKey π f).mp h)

/-- **Equation `\eqref{eq:Ap}`**: the set of $P$-partitions decomposes as the disjoint union over
linear extensions $\pi \in \mathcal{L}(P)$ of the sets of $\pi$-partitions; equivalently,
`f : Fin n → ℕ` is a $P$-partition if and only if there exists a unique linear extension `π` of
`P` for which `f` is a $\pi$-partition. -/
theorem isPPartition_iff_exists_unique_linearExtension {n : ℕ} (P : PartialOrder (Fin n))
    (f : Fin n → ℕ) :
    IsPPartition P f ↔
      ∃! π : Equiv.Perm (Fin n), IsPosetLinearExtension P π ∧ IsPiPartition π f := by
  constructor
  · intro hf
    refine ⟨sortPermOfPPart f, ⟨?_, isPiPartition_sortPermOfPPart f⟩, ?_⟩
    · rw [isPosetLinearExtension_iff_lt]
      intro a b hlt
      have hmono := pPartSortKey_sortPermOfPPart_strictMono f
      have hkey : pPartSortKey f (sortPermOfPPart f a) < pPartSortKey f (sortPermOfPPart f b) := by
        rw [pPartSortKey_lt_iff]
        by_cases hij : (sortPermOfPPart f a : ℕ) < (sortPermOfPPart f b : ℕ)
        · rcases Nat.eq_or_lt_of_le (hf.le_of_lt_of_lt hlt (Fin.lt_def.mpr hij)) with heq | hflt
          · exact Or.inr ⟨heq, Fin.lt_def.mpr hij⟩
          · exact Or.inl hflt
        · by_cases hji : (sortPermOfPPart f b : ℕ) < (sortPermOfPPart f a : ℕ)
          · exact Or.inl (hf.lt_of_lt_of_gt hlt (Fin.lt_def.mpr hji))
          · have heq : sortPermOfPPart f a = sortPermOfPPart f b :=
              Fin.ext (Nat.le_antisymm (Nat.not_lt.mp hji) (Nat.not_lt.mp hij))
            have hlt' : P.lt (sortPermOfPPart f a) (sortPermOfPPart f a) := heq ▸ hlt
            exact False.elim (((P.lt_iff_le_not_ge _ _).mp hlt').2 (P.le_refl _))
      by_cases hab : (a : ℕ) < (b : ℕ)
      · exact Fin.lt_def.mpr hab
      · exfalso
        rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hab) with hba_eq | hba_lt
        · have hab_eq : a = b := Fin.ext hba_eq.symm
          subst hab_eq
          rcases (pPartSortKey_lt_iff f (sortPermOfPPart f a) (sortPermOfPPart f a)).mp hkey with
            h1 | ⟨_, h2⟩
          · exact Nat.lt_irrefl _ h1
          · exact Nat.lt_irrefl _ (Fin.lt_def.mp h2)
        · have hkey' := hmono (Fin.lt_def.mpr hba_lt)
          rw [pPartSortKey_lt_iff] at hkey hkey'
          clear hlt
          omega
    · intro π ⟨_, hpi⟩
      exact eq_sortPermOfPPart_of_isPiPartition hpi
  · rintro ⟨π, ⟨hlin, hpi⟩, _⟩ i j hlt
    have hpos : π.symm i < π.symm j := hlin.symm_lt_of_lt hlt
    have hmono := (isPiPartition_iff_strictMono_sortKey π f).mp hpi
    have hkey := (pPartSortKey_lt_iff f i j).mp (by
      simpa only [Equiv.apply_symm_apply] using hmono hpos)
    rcases hkey with hflt | ⟨hfeq, hij⟩
    · exact ⟨fun _ ↦ hflt.le, fun _ ↦ hflt⟩
    · refine ⟨fun _ ↦ hfeq.le, fun hji ↦ ?_⟩
      have hij_lt : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp hij
      have hji_lt : (j : ℕ) < (i : ℕ) := Fin.lt_def.mp hji
      clear hlt
      omega

end PPartitions

/-! ### 3. Order Polynomial Count $\Omega_P(k)$ and $P$-Compatible Barred Permutations -/

section OrderPolynomial

/-- The order polynomial evaluation $\Omega_P(k)$, counting $P$-partitions
`f : Fin n → Fin (k + 1)` with values in `{0, 1, ..., k}`. -/
noncomputable def orderPolyCount {n : ℕ} (P : PartialOrder (Fin n)) (k : ℕ) : ℕ := by
  classical
  exact #{f : Fin n → Fin (k + 1) | IsPPartition P (fun i ↦ (f i : ℕ))}

/-- Cardinality characterization of `orderPolyCount P k` via subtypes. -/
theorem orderPolyCount_def {n : ℕ} (P : PartialOrder (Fin n)) (k : ℕ) :
    orderPolyCount P k =
      Fintype.card {f : Fin n → Fin (k + 1) // IsPPartition P (fun i ↦ (f i : ℕ))} := by
  classical
  rw [orderPolyCount, Fintype.card_subtype]

/-- Computable filter formula for `orderPolyCount P k` when `P.lt` is decidable. -/
theorem orderPolyCount_eq_filter {n : ℕ} (P : PartialOrder (Fin n)) (k : ℕ)
    [DecidableRel P.lt] :
    orderPolyCount P k =
      #{f : Fin n → Fin (k + 1) |
        ∀ i j : Fin n, P.lt i j → (i < j → (f i : ℕ) ≤ f j) ∧ (j < i → (f i : ℕ) < f j)} := by
  classical
  rw [orderPolyCount]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPPartition_def]

/-- For `discretePartialOrder n`, every placement `f : Fin n → Fin (k + 1)` is a $P$-partition,
so $\Omega_P(k) = (k + 1)^n$. -/
@[simp, grind =]
theorem orderPolyCount_discrete (n k : ℕ) :
    orderPolyCount (discretePartialOrder n) k = (k + 1) ^ n := by
  classical
  have hall :
      (Finset.univ.filter fun f : Fin n → Fin (k + 1) ↦
        IsPPartition (discretePartialOrder n) (fun i ↦ (f i : ℕ))) = Finset.univ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, isPPartition_def]
    intro _ _ hp
    exact False.elim hp
  rw [orderPolyCount, hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- For the discrete partial order `⊥` on `Fin n`, every placement `f : Fin n → Fin (k + 1)` is a
$P$-partition, so $\Omega_P(k) = (k + 1)^n$. -/
@[simp, grind =]
theorem orderPolyCount_bot (n k : ℕ) :
    orderPolyCount (⊥ : PartialOrder (Fin n)) k = (k + 1) ^ n :=
  orderPolyCount_discrete n k

/-- For every barred permutation `β : BarredPerm n k`, its associated box placement
`barredPermEquivBoxPlacement n k β` is a `β.perm`-partition. -/
theorem isPiPartition_barredPermEquivBoxPlacement {n k : ℕ} (β : BarredPerm n k) :
    IsPiPartition β.perm (fun i ↦ (barredPermEquivBoxPlacement n k β i : ℕ)) := by
  intro r
  have hL : (barredPermEquivBoxPlacement n k β (β.perm (posLeft r)) : ℕ) =
      (∑ g ∈ Finset.univ.filter (fun g : Fin (n + 1) ↦ (g : ℕ) ≤ r), β.unnecessary g) +
        #(descents β.perm |>.filter fun s : Fin (n - 1) ↦ (s : ℕ) < r) := by
    change (β.boxPos (β.perm.symm (β.perm (posLeft r))) : ℕ) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hR : (barredPermEquivBoxPlacement n k β (β.perm (posRight r)) : ℕ) =
      (∑ g ∈ Finset.univ.filter (fun g : Fin (n + 1) ↦ (g : ℕ) ≤ r + 1), β.unnecessary g) +
        #(descents β.perm |>.filter fun s : Fin (n - 1) ↦ (s : ℕ) < r + 1) := by
    change (β.boxPos (β.perm.symm (β.perm (posRight r))) : ℕ) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hsum_le :
      (∑ g ∈ Finset.univ.filter (fun g : Fin (n + 1) ↦ (g : ℕ) ≤ r), β.unnecessary g) ≤
        ∑ g ∈ Finset.univ.filter (fun g : Fin (n + 1) ↦ (g : ℕ) ≤ r + 1), β.unnecessary g := by
    refine Finset.sum_le_sum_of_subset fun g hg ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    omega
  have hsub :
      (descents β.perm |>.filter fun s : Fin (n - 1) ↦ (s : ℕ) < r) ⊆
        (descents β.perm |>.filter fun s : Fin (n - 1) ↦ (s : ℕ) < r + 1) := by
    intro s hs
    simp only [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, Nat.lt_succ_of_lt hs.2⟩
  refine ⟨by dsimp only; rw [hL, hR]; exact Nat.add_le_add hsum_le (Finset.card_le_card hsub),
    fun hr ↦ ?_⟩
  dsimp only
  rw [hL, hR]
  have hlt_card :
      #(descents β.perm |>.filter fun s : Fin (n - 1) ↦ (s : ℕ) < r) <
        #(descents β.perm |>.filter fun s : Fin (n - 1) ↦ (s : ℕ) < r + 1) := by
    refine Finset.card_lt_card ⟨hsub, fun hrev ↦ ?_⟩
    have hmem : r ∈ (descents β.perm |>.filter fun s : Fin (n - 1) ↦ (s : ℕ) < r + 1) :=
      Finset.mem_filter.mpr ⟨hr, Nat.lt_succ_self (r : ℕ)⟩
    have hlt := (Finset.mem_filter.mp (hrev hmem)).2
    omega
  exact Nat.add_lt_add_of_le_of_lt hsum_le hlt_card

/-- The underlying permutation of `β : BarredPerm n k` coincides with the canonical sorting
permutation `sortPermOfPPart` of its box placement. -/
theorem barredPerm_perm_eq_sortPermOfPPart {n k : ℕ} (β : BarredPerm n k) :
    β.perm = sortPermOfPPart (fun i ↦ (barredPermEquivBoxPlacement n k β i : ℕ)) :=
  eq_sortPermOfPPart_of_isPiPartition (isPiPartition_barredPermEquivBoxPlacement β)

/-- A barred permutation `β : BarredPerm n k` is $P$-compatible (`IsPosetLinearExtension P β.perm`)
if and only if its box placement is a $P$-partition. -/
theorem isPosetLinearExtension_barredPerm_iff_isPPartition {n : ℕ} (P : PartialOrder (Fin n))
    {k : ℕ} (β : BarredPerm n k) :
    IsPosetLinearExtension P β.perm ↔
      IsPPartition P (fun i ↦ (barredPermEquivBoxPlacement n k β i : ℕ)) := by
  rw [isPPartition_iff_exists_unique_linearExtension]
  constructor
  · intro hlin
    exact ⟨β.perm, ⟨hlin, isPiPartition_barredPermEquivBoxPlacement β⟩,
      fun π' ⟨_, hpi'⟩ ↦ (eq_sortPermOfPPart_of_isPiPartition hpi').trans
        (barredPerm_perm_eq_sortPermOfPPart β).symm⟩
  · rintro ⟨π, ⟨hlin, hpi⟩, _⟩
    have heq : β.perm = π :=
      (barredPerm_perm_eq_sortPermOfPPart β).trans
        (eq_sortPermOfPPart_of_isPiPartition hpi).symm
    exact heq ▸ hlin

/-- Bijection between $P$-compatible barred permutations of `n` elements with `k` bars and
$P$-partitions `f : Fin n → Fin (k + 1)`. -/
noncomputable def pCompatibleBarredPermEquivPPartition {n : ℕ} (P : PartialOrder (Fin n))
    (k : ℕ) :
    {β : BarredPerm n k // IsPosetLinearExtension P β.perm} ≃
      {f : Fin n → Fin (k + 1) // IsPPartition P (fun i ↦ (f i : ℕ))} :=
  Equiv.subtypeEquiv (barredPermEquivBoxPlacement n k)
    (isPosetLinearExtension_barredPerm_iff_isPPartition P)

/-- The number of $P$-compatible barred permutations of `n` elements with `k` bars equals
$\Omega_P(k)$. -/
theorem card_pCompatibleBarredPerm {n : ℕ} (P : PartialOrder (Fin n)) (k : ℕ) :
    Fintype.card {β : BarredPerm n k // IsPosetLinearExtension P β.perm} =
      orderPolyCount P k := by
  rw [Fintype.card_congr (pCompatibleBarredPermEquivPPartition P k), orderPolyCount_def]

end OrderPolynomial

/-! ### 4. $P$-Compatible Anchored Barred Permutations and Equation `\eqref{eq:Peul}` -/

section PosetEulerianAlternatingSum

/-- The set `\mathcal{B}_{P, k}` of $P$-compatible anchored barred permutations of `n` elements
with `k` bars. -/
abbrev AnchoredBarredPermOfPoset {n : ℕ} (P : PartialOrder (Fin n)) (k : ℕ) :=
  {β : AnchoredBarredPerm n k // IsPosetLinearExtension P β.perm}

/-- The slice `B_{P, k}^i` of $P$-compatible anchored barred permutations with `k` bars and
exactly `i` float bars. -/
abbrev AnchoredBarredPermOfPosetWithFloats {n : ℕ} (P : PartialOrder (Fin n)) (k i : ℕ) :=
  {β : AnchoredBarredPermOfPoset P k // β.1.floatCount = i}

/-- For `i ≤ k`, $P$-compatible anchored barred permutations with `k` bars and `i` float bars
decompose into a choice of `i` float gaps in `Fin (n + 1)` and a $P$-compatible barred
permutation in `BarredPerm n (k - i)`. -/
def anchoredBarredPermOfPosetWithFloatsEquiv {n : ℕ} (P : PartialOrder (Fin n)) (k i : ℕ)
    (hik : i ≤ k) :
    AnchoredBarredPermOfPosetWithFloats P k i ≃
      {F : Finset (Fin (n + 1)) // F.card = i} ×
        {β : BarredPerm n (k - i) // IsPosetLinearExtension P β.perm} where
  toFun β :=
    (⟨β.1.1.floats, β.2⟩,
      ⟨{ perm := β.1.1.perm
         unnecessary := β.1.1.unnecessary
         bar_count := by
           have h1 := β.1.1.bar_count
           have h2 : β.1.1.floats.card = i := β.2
           omega }, β.1.2⟩)
  invFun p :=
    ⟨⟨{ perm := p.2.1.perm
        floats := p.1.1
        unnecessary := p.2.1.unnecessary
        bar_count := by
          have h1 := p.2.1.bar_count
          have h2 := p.1.2
          omega }, p.2.2⟩, p.1.2⟩
  left_inv β := by ext <;> rfl
  right_inv p := by ext <;> rfl

/-- For `i ≤ k`, $|B_{P, k}^i| = \binom{n + 1}{i} \Omega_P(k - i)$. -/
theorem card_anchoredBarredPermOfPosetWithFloats {n : ℕ} (P : PartialOrder (Fin n))
    (k i : ℕ) (hik : i ≤ k) :
    Fintype.card (AnchoredBarredPermOfPosetWithFloats P k i) =
      (n + 1).choose i * orderPolyCount P (k - i) := by
  rw [Fintype.card_congr (anchoredBarredPermOfPosetWithFloatsEquiv P k i hik),
    Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin,
    card_pCompatibleBarredPerm]

/-- Fiber decomposition of $\mathcal{B}_{P, k}$ over linear extensions $\pi \in \mathcal{L}(P)$. -/
def anchoredBarredPermOfPosetSigmaEquiv {n : ℕ} (P : PartialOrder (Fin n)) (k : ℕ) :
    AnchoredBarredPermOfPoset P k ≃
      Σ π : {π : Equiv.Perm (Fin n) // IsPosetLinearExtension P π},
        AnchoredBarredPermOfPerm π.1 k where
  toFun β := ⟨⟨β.1.perm, β.2⟩, ⟨β.1, rfl⟩⟩
  invFun p := ⟨p.2.1, by rw [p.2.2]; exact p.1.2⟩
  left_inv β := by ext <;> rfl
  right_inv p := by
    rcases p with ⟨⟨π, hπ⟩, ⟨β, hβ⟩⟩
    dsimp only at hβ
    subst hβ
    rfl

/-- **Equation `\eqref{eq:Bp}`** (signed sum form): partitioning $\mathcal{B}_{P, k}$ by
underlying linear extension $\pi \in \mathcal{L}(P)$ decomposes the signed sum into permutation
fibers $\mathcal{B}_{\pi, k}$. -/
theorem sum_sign_anchoredBarredPermOfPoset_eq_sum_perm {n : ℕ}
    (P : PartialOrder (Fin n)) (k : ℕ) :
    ∑ β : AnchoredBarredPermOfPoset P k, β.1.sign =
      ∑ π ∈ posetLinearExtensions P, ∑ β : AnchoredBarredPermOfPerm π k, β.1.sign := by
  classical
  rw [Fintype.sum_equiv (anchoredBarredPermOfPosetSigmaEquiv P k)
    (fun β : AnchoredBarredPermOfPoset P k ↦ β.1.sign)
    (fun p ↦ p.2.1.sign) (fun _ ↦ rfl), Fintype.sum_sigma,
    ← Finset.sum_coe_sort (posetLinearExtensions P)]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ mem_posetLinearExtensions_iff.symm)
    (fun π : {π : Equiv.Perm (Fin n) // IsPosetLinearExtension P π} ↦
      ∑ β : AnchoredBarredPermOfPerm π.1 k, β.1.sign)
    (fun π : posetLinearExtensions P ↦ ∑ β : AnchoredBarredPermOfPerm π.1 k, β.1.sign)
    (fun _ ↦ rfl)

/-- **Equation `\eqref{eq:Peul}`**: D.I.E. alternating sum formula for $P$-Eulerian numbers:
$$\left\langle \begin{matrix} P \\ k \end{matrix} \right\rangle =
  \sum_{i = 0}^{k} (-1)^i \binom{n + 1}{i} \Omega_P(k - i).$$ -/
theorem posetEulerianNumber_eq_alternating_sum {n : ℕ} (P : PartialOrder (Fin n)) (k : ℕ) :
    (posetEulerianNumber P k : ℤ) =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ i * ((n + 1).choose i : ℤ) * (orderPolyCount P (k - i) : ℤ) := by
  classical
  have hslice :
      (∑ β : AnchoredBarredPermOfPoset P k, β.1.sign) =
        ∑ i ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ i * ((n + 1).choose i : ℤ) * (orderPolyCount P (k - i) : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (k + 1))
      (g := fun β : AnchoredBarredPermOfPoset P k ↦ β.1.floatCount)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hconst :
          ∀ β ∈ Finset.univ.filter (fun β : AnchoredBarredPermOfPoset P k ↦ β.1.floatCount = i),
            β.1.sign = (-1 : ℤ) ^ i := fun β hβ ↦
        sign_eq_of_mem_anchoredBarredPermWithFloats ⟨β.1, (Finset.mem_filter.mp hβ).2⟩
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        ← Fintype.card_subtype, card_anchoredBarredPermOfPosetWithFloats P k i hik]
      push_cast
      ring
    · intro β _
      have := β.1.bar_count
      have hfc : β.1.floatCount = β.1.floats.card := rfl
      exact Finset.mem_range.mpr (by omega)
  have hdie :
      (∑ β : AnchoredBarredPermOfPoset P k, β.1.sign) = (posetEulerianNumber P k : ℤ) := by
    rw [sum_sign_anchoredBarredPermOfPoset_eq_sum_perm]
    simp_rw [sum_sign_anchoredBarredPermOfPerm]
    rw [Finset.sum_boole, posetEulerianNumber_def]
  exact hdie.symm.trans hslice

end PosetEulerianAlternatingSum

/-! ### 5. Worked Poset Examples (`fig:LP` and `fig:example`) -/

section Examples

/-- The weak order relation of the 3-element V-shaped poset from Figure `fig:LP` (`0 < 1`,
`2 < 1` in 0-indexed coordinates corresponding to `1 < 2`, `3 < 2` in 1-indexed notation). -/
def vPoset3LE (a b : Fin 3) : Prop :=
  a = b ∨ b = 1

/-- The 3-element poset $P$ from Figure `fig:LP` with $0 <_P 1$ and $2 <_P 1$. -/
@[instance_reducible]
def vPoset3 : PartialOrder (Fin 3) where
  le := vPoset3LE
  lt a b := vPoset3LE a b ∧ ¬ vPoset3LE b a
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hab hbc := hbc.elim (fun h ↦ h ▸ hab) (fun h ↦ Or.inr h)
  le_antisymm _ _ hab hba := hab.elim id fun hb ↦ hba.elim Eq.symm fun ha ↦ ha.trans hb.symm

/-- Decidability of `≤` on `vPoset3`. -/
local instance instDecidableRelVPoset3LE : DecidableRel vPoset3.le :=
  fun a b ↦ inferInstanceAs (Decidable (a = b ∨ b = 1))

/-- Decidability of `<` on `vPoset3`. -/
local instance instDecidableRelVPoset3LT : DecidableRel vPoset3.lt :=
  fun a b ↦ inferInstanceAs (Decidable ((a = b ∨ b = 1) ∧ ¬ (b = a ∨ a = 1)))

/-- In `vPoset3` (Figure `fig:LP`), `0 < 1`. -/
theorem vPoset3_zero_lt_one : vPoset3.lt 0 1 := by
  decide

/-- In `vPoset3` (Figure `fig:LP`), `2 < 1`. -/
theorem vPoset3_two_lt_one : vPoset3.lt 2 1 := by
  decide

/-- Figure `fig:LP` check: $\langle \begin{smallmatrix} P \\ 0 \end{smallmatrix} \rangle = 0$. -/
theorem posetEulerianNumber_vPoset3_zero : posetEulerianNumber vPoset3 0 = 0 := by
  rw [posetEulerianNumber_eq_filter]
  decide

/-- Figure `fig:LP` check: $\langle \begin{smallmatrix} P \\ 1 \end{smallmatrix} \rangle = 2$. -/
theorem posetEulerianNumber_vPoset3_one : posetEulerianNumber vPoset3 1 = 2 := by
  rw [posetEulerianNumber_eq_filter]
  decide

/-- Figure `fig:LP` check: $\langle \begin{smallmatrix} P \\ 2 \end{smallmatrix} \rangle = 0$. -/
theorem posetEulerianNumber_vPoset3_two : posetEulerianNumber vPoset3 2 = 0 := by
  rw [posetEulerianNumber_eq_filter]
  decide

/-- Figure `fig:LP` order polynomial check: $\Omega_P(0) = 0$. -/
theorem orderPolyCount_vPoset3_zero : orderPolyCount vPoset3 0 = 0 := by
  rw [orderPolyCount_eq_filter]
  decide

/-- Figure `fig:LP` order polynomial check: $\Omega_P(1) = 2$. -/
theorem orderPolyCount_vPoset3_one : orderPolyCount vPoset3 1 = 2 := by
  rw [orderPolyCount_eq_filter]
  decide

/-- Figure `fig:LP` order polynomial check: $\Omega_P(2) = 8$. -/
theorem orderPolyCount_vPoset3_two : orderPolyCount vPoset3 2 = 8 := by
  rw [orderPolyCount_eq_filter]
  decide

/-- The weak order relation of the 5-element poset from Figure `fig:example` (`0 < 1 < 4` and
`0 < 3 < 2` in 0-indexed coordinates corresponding to `1 < 2 < 5` and `1 < 4 < 3`). -/
def examplePoset5LE (a b : Fin 5) : Prop :=
  a = b ∨ a = 0 ∨ (a = 1 ∧ b = 4) ∨ (a = 3 ∧ b = 2)

/-- The 5-element poset $P$ from Figure `fig:example` with $0 <_P 1 <_P 4$ and
$0 <_P 3 <_P 2$. -/
@[instance_reducible]
def examplePoset5 : PartialOrder (Fin 5) where
  le := examplePoset5LE
  lt a b := examplePoset5LE a b ∧ ¬ examplePoset5LE b a
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [examplePoset5LE]
  le_antisymm a b hab hba := by
    fin_cases a <;> fin_cases b <;> simp_all [examplePoset5LE]

/-- Decidability of `≤` on `examplePoset5`. -/
local instance instDecidableRelExamplePoset5LE : DecidableRel examplePoset5.le :=
  fun a b ↦ inferInstanceAs
    (Decidable (a = b ∨ a = 0 ∨ (a = 1 ∧ b = 4) ∨ (a = 3 ∧ b = 2)))

/-- Decidability of `<` on `examplePoset5`. -/
local instance instDecidableRelExamplePoset5LT : DecidableRel examplePoset5.lt :=
  fun a b ↦ inferInstanceAs
    (Decidable ((a = b ∨ a = 0 ∨ (a = 1 ∧ b = 4) ∨ (a = 3 ∧ b = 2)) ∧
      ¬ (b = a ∨ b = 0 ∨ (b = 1 ∧ a = 4) ∨ (b = 3 ∧ a = 2))))

/-- In `examplePoset5` (Figure `fig:example`), `0 < 1`. -/
theorem examplePoset5_zero_lt_one : examplePoset5.lt 0 1 := by
  decide

/-- In `examplePoset5` (Figure `fig:example`), `1 < 4`. -/
theorem examplePoset5_one_lt_four : examplePoset5.lt 1 4 := by
  decide

/-- In `examplePoset5` (Figure `fig:example`), `0 < 3`. -/
theorem examplePoset5_zero_lt_three : examplePoset5.lt 0 3 := by
  decide

/-- In `examplePoset5` (Figure `fig:example`), `3 < 2`. -/
theorem examplePoset5_three_lt_two : examplePoset5.lt 3 2 := by
  decide

/-- Figure `fig:example` check:
$\langle \begin{smallmatrix} P \\ 0 \end{smallmatrix} \rangle = 0$. -/
theorem posetEulerianNumber_examplePoset5_zero :
    posetEulerianNumber examplePoset5 0 = 0 := by
  rw [posetEulerianNumber_eq_filter]
  decide

/-- Figure `fig:example` check:
$\langle \begin{smallmatrix} P \\ 1 \end{smallmatrix} \rangle = 3$. -/
theorem posetEulerianNumber_examplePoset5_one :
    posetEulerianNumber examplePoset5 1 = 3 := by
  rw [posetEulerianNumber_eq_filter]
  decide

/-- Figure `fig:example` check:
$\langle \begin{smallmatrix} P \\ 2 \end{smallmatrix} \rangle = 3$. -/
theorem posetEulerianNumber_examplePoset5_two :
    posetEulerianNumber examplePoset5 2 = 3 := by
  rw [posetEulerianNumber_eq_filter]
  decide

/-- Figure `fig:example` check:
$\langle \begin{smallmatrix} P \\ 3 \end{smallmatrix} \rangle = 0$. -/
theorem posetEulerianNumber_examplePoset5_three :
    posetEulerianNumber examplePoset5 3 = 0 := by
  rw [posetEulerianNumber_eq_filter]
  decide

/-- Figure `fig:example` order polynomial check: $\Omega_P(0) = 0$. -/
theorem orderPolyCount_examplePoset5_zero : orderPolyCount examplePoset5 0 = 0 := by
  rw [orderPolyCount_eq_filter]
  decide

/-- Figure `fig:example` order polynomial check: $\Omega_P(1) = 3$. -/
theorem orderPolyCount_examplePoset5_one : orderPolyCount examplePoset5 1 = 3 := by
  rw [orderPolyCount_eq_filter]
  decide

/-- Figure `fig:example` order polynomial check: $\Omega_P(2) = 21$. -/
theorem orderPolyCount_examplePoset5_two : orderPolyCount examplePoset5 2 = 21 := by
  rw [orderPolyCount_eq_filter]
  decide

end Examples

end Papers.arxiv_2511_19076
