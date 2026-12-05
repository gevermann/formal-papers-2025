module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Maria P. Balmaceda, Dom Vito A.
   Briones, Joris Buloron, "Association Scheme on Triples from the Unitary Group",
   arXiv:2511.01604, https://arxiv.org/abs/2511.01604. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.Triple.TwoTransitive
public import Mathlib.Algebra.CharP.Defs
public import Papers.arxiv_2511_01604.StabilizerOrbits

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Association Scheme on Triples from $U(3, q^2)$, Valencies, Transversals, and Triple Invariant

This module constructs the association scheme on triples (AST) arising from the $2$-transitive
action of the three-dimensional unitary group $U(3, q^2)$ on the projective Hermitian quadratic
cone $\mathbb{P}C$, determines its relation count and nontrivial valencies, constructs the
explicit primitive-element coset transversal in characteristic $2$, establishes real-carrier
counterexamples for two source discrepancies, and develops the projective Hermitian triple invariant
$\kappa$ and the $S_3$-action on the nontrivial relations under standard Lean axioms:

1. **Canonical $2$-transitive AST and total relation count $q + 5$**:
   `isTripleAssociationScheme_unitaryCanonical` and `unitaryCanonical_numRelations` combine
   `isTripleAssociationScheme_twoTransitiveRel` with the $(q + 1)$-orbit decomposition of
   $U(3, q^2)_{[u], [v]}$ on $\mathbb{P}C \setminus \{[u], [v]\}$ to show that the AST of
   $U(3, q^2)$ has $q + 5$ relations ($m = q + 4$ nontrivial classes).
2. **Explicit coset transversal `UnitaryTransversal` and AST `unitaryRel`**:
   `UnitaryTransversal F σ` packages a nonzero trace-zero element $a$ and a complete transversal
   $(b_t, c_t)_{t < q}$ of $F_0^\times$-cosets in $\{x \in F : x + \sigma(x) \ne 0\}$ solving
   $b_t + \sigma(b_t) + c_t \sigma(c_t) = 0$ (`nonempty_unitaryTransversal`). `unitaryRel T`
   enumerates $R_0, R_1, R_2, R_3$, $R_4 = ([u], [v], [a u + v])^{U(3, q^2)}$ (independent of
   $a$), and $R_{t + 5} = ([u], [v], [b_t u + v + c_t w])^{U(3, q^2)}$, forming an AST
   (`isTripleAssociationScheme_unitaryRel`).
3. **Nontrivial valencies**:
   `valency_unitaryRel_four` ($n_4 = q - 1$) and `valency_unitaryRel_of_five_le`
   ($n_i = q^2 - 1$ for $i \ge 5$).
4. **Even-characteristic primitive-element transversal and errata counterexamples**:
   In characteristic $2$, `evenCharTransversal` builds `UnitaryTransversal F σ` from a generator
   $\alpha$ of $F^\times$ via $a = \alpha^{q + 1}$ and $b_t = \alpha^{(q + 1) + (t + 1)}$.
   `errata_cosets_fUnits_mod_f0Units` shows $|F^\times / F_0^\times| = q + 1 \ne q$, and
   `errata_evenChar_i_eq_q_add_four_in_ker_trace` shows on $\mathrm{GF}(4)$ ($q = 2$) that at
   $i = q + 4 = 6$, $\alpha^{(q + 1) + i} = \alpha^9 = 1 \in \ker T$.
5. **Hermitian triple invariant `tripleKappa` and $S_3$-action**:
   `tripleKappa σ x y z = B(z, y) / (B(z, x) B(x, y))` characterizes membership in $R_4$
   (`mem_unitaryRel_four_iff_tripleKappa`) and $R_i$ for $i \ge 5$
   (`mem_unitaryRel_of_five_le_iff_tripleKappa`), yielding full $S_3$-invariance of $R_4$
   (`permuteTriple_image_unitaryRel_four`) and explicit transposition laws on $R_i$ ($i \ge 5$).
-/

public section

namespace Papers.arxiv_2511_01604

open AssociationScheme.Triple
open scoped LinearAlgebra.Projectivization Matrix

/-! ### 1. Canonical $2$-Transitive AST of $U(3, q^2)$ and Relation Count $q + 5$ -/

section CanonicalUnitaryAST

variable (F : Type*) [Field F] [Finite F] (σ : F →+* F) [FiniteField.IsQuadraticInvolution σ]

/-- The canonical orbit partition `twoTransitiveRel (UnitaryGroup3 F σ) (IsotropicCone F σ)` from
the $2$-transitive action of $U(3, q^2)$ on $\mathbb{P}C$ is an association scheme on triples. -/
theorem isTripleAssociationScheme_unitaryCanonical :
    IsTripleAssociationScheme (twoTransitiveRel (UnitaryGroup3 F σ) (IsotropicCone F σ)) :=
  isTripleAssociationScheme_twoTransitiveRel (three_le_natCard_isotropicCone F σ)

/-- The number of non-diagonal classes of the canonical AST of $U(3, q^2)$ on $\mathbb{P}C$
equals $q + 4$. -/
theorem unitaryCanonical_numClasses :
    twoTransitiveNumClasses (UnitaryGroup3 F σ) (IsotropicCone F σ) = qParam F σ + 4 := by
  rw [twoTransitiveNumClasses_eq_add_three (ptU_ne_ptV F σ),
    natCard_orbits_ofFixingSubgroup_ptU_ptV F σ]

/-- The total number of relations of the AST from the $2$-transitive action of $U(3, q^2)$ on
$\mathbb{P}C$ equals $q + 5$. -/
theorem unitaryCanonical_numRelations :
    twoTransitiveNumClasses (UnitaryGroup3 F σ) (IsotropicCone F σ) + 1 = qParam F σ + 5 := by
  rw [twoTransitiveNumClasses_add_one_eq_add_four (ptU_ne_ptV F σ),
    natCard_orbits_ofFixingSubgroup_ptU_ptV F σ]

end CanonicalUnitaryAST

/-! ### 2. Explicit Transversal `UnitaryTransversal` and Relation Family `unitaryRel` -/

section ExplicitUnitaryAST

/-- Shift transversal index `t : Fin q` (`0 ≤ t < q`) to AST relation index `t + 5`. -/
def idxOfFive {q : ℕ} (t : Fin q) : Fin (q + 4 + 1) := ⟨t.val + 5, by omega⟩

/-- Definitional expansion of `idxOfFive`. -/
theorem idxOfFive_def {q : ℕ} (t : Fin q) : idxOfFive t = ⟨t.val + 5, by omega⟩ := by rfl

/-- Underlying natural number of `idxOfFive t` is `t.val + 5`. -/
@[simp, grind =]
theorem val_idxOfFive {q : ℕ} (t : Fin q) : (idxOfFive t).val = t.val + 5 := by rfl

/-- Every `idxOfFive t` satisfies `5 ≤ (idxOfFive t).val`. -/
theorem five_le_idxOfFive {q : ℕ} (t : Fin q) : 5 ≤ (idxOfFive t).val := by simp

/-- Every `idxOfFive t` satisfies `4 ≤ (idxOfFive t).val`. -/
theorem four_le_idxOfFive {q : ℕ} (t : Fin q) : 4 ≤ (idxOfFive t).val := by simp

/-- `idxOfFive` is injective. -/
theorem idxOfFive_injective {q : ℕ} : Function.Injective (@idxOfFive q) := by
  intro s t h; have hv := congrArg Fin.val h; simp only [val_idxOfFive] at hv
  exact Fin.ext (by omega)

/-- Injectivity `iff` for `idxOfFive`. -/
@[simp] theorem idxOfFive_inj {q : ℕ} {s t : Fin q} : idxOfFive s = idxOfFive t ↔ s = t :=
  idxOfFive_injective.eq_iff

/-- Convert relation index `i : Fin (q + 4 + 1)` with `5 ≤ i.val` to `⟨i.val - 5, _⟩ : Fin q`. -/
def toTransversalIdx {q : ℕ} {i : Fin (q + 4 + 1)} (hi : 5 ≤ i.val) : Fin q :=
  ⟨i.val - 5, by have := i.isLt; omega⟩

/-- Definitional expansion of `toTransversalIdx`. -/
theorem toTransversalIdx_def {q : ℕ} {i : Fin (q + 4 + 1)} (hi : 5 ≤ i.val) :
    toTransversalIdx hi = ⟨i.val - 5, by have := i.isLt; omega⟩ := by rfl

/-- Underlying natural number of `toTransversalIdx hi` is `i.val - 5`. -/
@[simp, grind =]
theorem val_toTransversalIdx {q : ℕ} {i : Fin (q + 4 + 1)} (hi : 5 ≤ i.val) :
    (toTransversalIdx hi).val = i.val - 5 := by rfl

/-- Left inverse identity `toTransversalIdx (idxOfFive t) = t`. -/
@[simp] theorem toTransversalIdx_idxOfFive {q : ℕ} (t : Fin q) (hi : 5 ≤ (idxOfFive t).val) :
    toTransversalIdx hi = t := by ext; simp

/-- Right inverse identity `idxOfFive (toTransversalIdx hi) = i`. -/
@[simp] theorem idxOfFive_toTransversalIdx {q : ℕ} {i : Fin (q + 4 + 1)} (hi : 5 ≤ i.val) :
    idxOfFive (toTransversalIdx hi) = i := by ext; simp; omega

/-- Two indices `i, j ≥ 5` have equal `toTransversalIdx` iff `i = j`. -/
@[simp] theorem toTransversalIdx_inj {q : ℕ} {i j : Fin (q + 4 + 1)} (hi : 5 ≤ i.val)
    (hj : 5 ≤ j.val) : toTransversalIdx hi = toTransversalIdx hj ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  rw [← idxOfFive_toTransversalIdx hi, ← idxOfFive_toTransversalIdx hj, h]

/-- Explicit parameter transversal enumerating the nontrivial relations of the AST of
$U(3, q^2)$ on $\mathbb{P}C$: a nonzero trace-zero element `a` for $R_4$, together with a
complete set of $F_0^\times$-coset representatives `b : Fin (qParam F σ) → F` in
$\{x \in F : x + \sigma(x) \ne 0\}$ and norm witnesses `c : Fin (qParam F σ) → F` satisfying
`b t + σ (b t) + c t * σ (c t) = 0`. -/
structure UnitaryTransversal (F : Type*) [Field F] (σ : F →+* F) where
  /-- Nonzero trace-zero parameter `a` for `[a u + v] ∈ Ω₀`. -/
  a : F
  /-- `a` is nonzero. -/
  ha_ne : a ≠ 0
  /-- `a` has relative trace zero (`a + σ a = 0`). -/
  ha_trace : a + σ a = 0
  /-- Complete transversal of $F_0^\times$-cosets in $\{x \in F : x + \sigma(x) \ne 0\}$. -/
  b : Fin (qParam F σ) → F
  /-- Companion elements solving `b t + σ (b t) + c t * σ (c t) = 0`. -/
  c : Fin (qParam F σ) → F
  /-- Every coset representative `b t` has nonzero relative trace. -/
  hb_trace : ∀ t : Fin (qParam F σ), b t + σ (b t) ≠ 0
  /-- Isotropy equation for `[b_t u + v + c_t w] ∈ Ω'`. -/
  hbc : ∀ t : Fin (qParam F σ), b t + σ (b t) + c t * σ (c t) = 0
  /-- Distinct indices lie in distinct $F_0^\times$-cosets. -/
  hb_incomp : Pairwise fun s t ↦ ¬ sameF0Coset σ (b s) (b t)
  /-- Every element of $F \setminus \ker T$ belongs to the $F_0^\times$-coset of some `b t`. -/
  hb_cover : ∀ x : F, x + σ x ≠ 0 → ∃ t : Fin (qParam F σ), sameF0Coset σ x (b t)

/-- Every transversal representative `T.b t` is nonzero. -/
theorem UnitaryTransversal.b_ne_zero {F : Type*} [Field F] {σ : F →+* F}
    (T : UnitaryTransversal F σ) (t : Fin (qParam F σ)) : T.b t ≠ 0 :=
  ne_zero_of_add_map_ne_zero (T.hb_trace t)

/-- Every companion element `T.c t` is nonzero. -/
theorem UnitaryTransversal.c_ne_zero {F : Type*} [Field F] {σ : F →+* F}
    (T : UnitaryTransversal F σ) (t : Fin (qParam F σ)) : T.c t ≠ 0 := by
  intro hc0
  apply T.hb_trace t
  have h := T.hbc t
  simpa [hc0] using h

/-- `sameF0Coset σ (T.b s) (T.b t)` holds iff `s = t`. -/
@[simp]
theorem UnitaryTransversal.sameF0Coset_b_iff {F : Type*} [Field F] {σ : F →+* F}
    (T : UnitaryTransversal F σ) {s t : Fin (qParam F σ)} :
    sameF0Coset σ (T.b s) (T.b t) ↔ s = t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sameF0Coset_refl σ _⟩
  by_contra hne
  exact T.hb_incomp hne h

/-- Every `x : F` with `x + σ x ≠ 0` lies in the $F_0^\times$-coset of a unique `T.b t`. -/
theorem UnitaryTransversal.existsUnique_sameF0Coset {F : Type*} [Field F] {σ : F →+* F}
    (T : UnitaryTransversal F σ) {x : F} (hx : x + σ x ≠ 0) :
    ∃! t : Fin (qParam F σ), sameF0Coset σ x (T.b t) := by
  obtain ⟨t, ht⟩ := T.hb_cover x hx
  refine ⟨t, ht, fun s hs ↦ ?_⟩
  exact (T.sameF0Coset_b_iff).mp (sameF0Coset_trans (sameF0Coset_symm hs) ht)

/-- Existence of an explicit parameter transversal `UnitaryTransversal F σ` for every finite field
`F` equipped with a quadratic involution `σ`. -/
theorem nonempty_unitaryTransversal
    (F : Type*) [Field F] [Finite F] (σ : F →+* F) [FiniteField.IsQuadraticInvolution σ] :
    Nonempty (UnitaryTransversal F σ) := by
  obtain ⟨a, ha_ne, ha_trace⟩ := exists_ne_zero_traceZero F σ
  let e : Fin (qParam F σ) ≃ TraceNeZeroCosetQuotient F σ :=
    (Finite.equivFinOfCardEq (natCard_traceNeZeroCosetQuotient F σ)).symm
  let b : Fin (qParam F σ) → F := fun t ↦ (Quotient.out (e t)).1
  have hb_trace : ∀ t : Fin (qParam F σ), b t + σ (b t) ≠ 0 := fun t ↦ (Quotient.out (e t)).2
  let c : Fin (qParam F σ) → F :=
    fun t ↦ (exists_add_map_add_mul_map_eq_zero F σ (b t)).choose
  have hbc : ∀ t : Fin (qParam F σ), b t + σ (b t) + c t * σ (c t) = 0 :=
    fun t ↦ (exists_add_map_add_mul_map_eq_zero F σ (b t)).choose_spec
  refine ⟨{
    a := a
    ha_ne := ha_ne
    ha_trace := ha_trace
    b := b
    c := c
    hb_trace := hb_trace
    hbc := hbc
    hb_incomp := fun s t hne hcoset ↦ hne <| e.injective <| by
      rw [← Quotient.out_eq (e s), ← Quotient.out_eq (e t), traceNeZeroCosetQuotient_mk_eq_iff]
      exact hcoset
    hb_cover := fun x hx ↦ by
      let q : TraceNeZeroCosetQuotient F σ := Quotient.mk (traceNeZeroCosetSetoid F σ) ⟨x, hx⟩
      refine ⟨e.symm q, ?_⟩
      have hq : Quotient.mk (traceNeZeroCosetSetoid F σ) ⟨x, hx⟩ =
          Quotient.mk (traceNeZeroCosetSetoid F σ) (Quotient.out (e (e.symm q))) := by
        rw [e.apply_symm_apply, Quotient.out_eq]
      exact traceNeZeroCosetQuotient_mk_eq_iff.mp hq
  }⟩

/-- Explicit ternary relation family `unitaryRel T` on `IsotropicCone F σ` indexed by
`Fin (qParam F σ + 4 + 1)`:
* `0, 1, 2, 3`: the four canonical degenerate relations;
* `4`: $R_4 = ([u], [v], [a u + v])^{U(3, q^2)}$;
* `i` (`5 ≤ i.val`): $R_i = ([u], [v], [b_{i - 5} u + v + c_{i - 5} w])^{U(3, q^2)}$. -/
noncomputable def unitaryRel {F : Type*} [Field F] {σ : F →+* F}
    (T : UnitaryTransversal F σ) (i : Fin (qParam F σ + 4 + 1)) :
    Set (IsotropicCone F σ × IsotropicCone F σ × IsotropicCone F σ) :=
  if i.val = 0 then {t | t.1 = t.2.1 ∧ t.2.1 = t.2.2}
  else if i.val = 1 then {t | t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1}
  else if i.val = 2 then {t | t.1 = t.2.2 ∧ t.1 ≠ t.2.1}
  else if i.val = 3 then {t | t.1 = t.2.1 ∧ t.1 ≠ t.2.2}
  else if hi : 5 ≤ i.val then
    MulAction.orbit (UnitaryGroup3 F σ)
      (ptU F σ, ptV F σ, ptOmegaPrime (T.hbc (toTransversalIdx hi)))
  else
    MulAction.orbit (UnitaryGroup3 F σ) (ptU F σ, ptV F σ, ptOmega0 T.ha_ne T.ha_trace)

/-- Definitional expansion of `unitaryRel`. -/
theorem unitaryRel_def {F : Type*} [Field F] {σ : F →+* F}
    (T : UnitaryTransversal F σ) (i : Fin (qParam F σ + 4 + 1)) :
    unitaryRel T i =
      if i.val = 0 then {t | t.1 = t.2.1 ∧ t.2.1 = t.2.2}
      else if i.val = 1 then {t | t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1}
      else if i.val = 2 then {t | t.1 = t.2.2 ∧ t.1 ≠ t.2.1}
      else if i.val = 3 then {t | t.1 = t.2.1 ∧ t.1 ≠ t.2.2}
      else if hi : 5 ≤ i.val then
        MulAction.orbit (UnitaryGroup3 F σ)
          (ptU F σ, ptV F σ, ptOmegaPrime (T.hbc (toTransversalIdx hi)))
      else
        MulAction.orbit (UnitaryGroup3 F σ)
          (ptU F σ, ptV F σ, ptOmega0 T.ha_ne T.ha_trace) := by rfl

private lemma fin_val_one (q : ℕ) : (1 : Fin (q + 4 + 1)).val = 1 :=
  Nat.mod_eq_of_lt (show 1 < q + 4 + 1 by omega)

private lemma fin_val_two (q : ℕ) : (2 : Fin (q + 4 + 1)).val = 2 :=
  Nat.mod_eq_of_lt (show 2 < q + 4 + 1 by omega)

private lemma fin_val_three (q : ℕ) : (3 : Fin (q + 4 + 1)).val = 3 :=
  Nat.mod_eq_of_lt (show 3 < q + 4 + 1 by omega)

private lemma fin_val_four (q : ℕ) : (4 : Fin (q + 4 + 1)).val = 4 :=
  Nat.mod_eq_of_lt (show 4 < q + 4 + 1 by omega)

/-- Evaluation of `unitaryRel T 0`. -/
@[simp]
theorem unitaryRel_zero {F : Type*} [Field F] {σ : F →+* F} (T : UnitaryTransversal F σ) :
    unitaryRel T 0 = {t | t.1 = t.2.1 ∧ t.2.1 = t.2.2} := by
  simp [unitaryRel_def]

/-- Evaluation of `unitaryRel T 1`. -/
@[simp]
theorem unitaryRel_one {F : Type*} [Field F] {σ : F →+* F} (T : UnitaryTransversal F σ) :
    unitaryRel T 1 = {t | t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1} := by
  have h1 := fin_val_one (qParam F σ)
  rw [unitaryRel_def]
  split_ifs <;> first | omega | rfl

/-- Evaluation of `unitaryRel T 2`. -/
@[simp]
theorem unitaryRel_two {F : Type*} [Field F] {σ : F →+* F} (T : UnitaryTransversal F σ) :
    unitaryRel T 2 = {t | t.1 = t.2.2 ∧ t.1 ≠ t.2.1} := by
  have h2 := fin_val_two (qParam F σ)
  rw [unitaryRel_def]
  split_ifs <;> first | omega | rfl

/-- Evaluation of `unitaryRel T 3`. -/
@[simp]
theorem unitaryRel_three {F : Type*} [Field F] {σ : F →+* F} (T : UnitaryTransversal F σ) :
    unitaryRel T 3 = {t | t.1 = t.2.1 ∧ t.1 ≠ t.2.2} := by
  have h3 := fin_val_three (qParam F σ)
  rw [unitaryRel_def]
  split_ifs <;> first | omega | rfl

/-- Evaluation of `unitaryRel T 4`: $R_4 = ([u], [v], [a u + v])^{U(3, q^2)}$. -/
@[simp]
theorem unitaryRel_four {F : Type*} [Field F] {σ : F →+* F} (T : UnitaryTransversal F σ) :
    unitaryRel T 4 =
      MulAction.orbit (UnitaryGroup3 F σ) (ptU F σ, ptV F σ, ptOmega0 T.ha_ne T.ha_trace) := by
  have h4 := fin_val_four (qParam F σ)
  rw [unitaryRel_def]
  split_ifs <;> first | omega | rfl

/-- Evaluation of `unitaryRel T i` for `5 ≤ i.val`. -/
theorem unitaryRel_of_five_le {F : Type*} [Field F] {σ : F →+* F} (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) :
    unitaryRel T i = MulAction.orbit (UnitaryGroup3 F σ)
      (ptU F σ, ptV F σ, ptOmegaPrime (T.hbc (toTransversalIdx hi))) := by
  rw [unitaryRel_def]
  split_ifs <;> first | omega | rfl

/-- Evaluation of `unitaryRel T (idxOfFive t)`. -/
@[simp]
theorem unitaryRel_idxOfFive {F : Type*} [Field F] {σ : F →+* F} (T : UnitaryTransversal F σ)
    (t : Fin (qParam F σ)) :
    unitaryRel T (idxOfFive t) =
      MulAction.orbit (UnitaryGroup3 F σ) (ptU F σ, ptV F σ, ptOmegaPrime (T.hbc t)) := by
  rw [unitaryRel_of_five_le T (five_le_idxOfFive t), toTransversalIdx_idxOfFive]

/-- Every relation `unitaryRel T i` is invariant under the diagonal action of `UnitaryGroup3 F σ`.
-/
theorem smul_mem_unitaryRel_iff {F : Type*} [Field F] {σ : F →+* F} (T : UnitaryTransversal F σ)
    (g : UnitaryGroup3 F σ) (i : Fin (qParam F σ + 4 + 1))
    (t : IsotropicCone F σ × IsotropicCone F σ × IsotropicCone F σ) :
    g • t ∈ unitaryRel T i ↔ t ∈ unitaryRel T i := by
  have hforw : ∀ (h : UnitaryGroup3 F σ)
      (s : IsotropicCone F σ × IsotropicCone F σ × IsotropicCone F σ),
      s ∈ unitaryRel T i → h • s ∈ unitaryRel T i := by
    intro h s hs
    rcases lt_or_ge i.val 4 with hilt | hige
    · rcases i with ⟨ival, hival⟩; dsimp only at hilt
      have hcases : ival = 0 ∨ ival = 1 ∨ ival = 2 ∨ ival = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [show (⟨0, hival⟩ : Fin _) = 0 from rfl, unitaryRel_zero] at hs ⊢
        exact ⟨congrArg (h • ·) hs.1, congrArg (h • ·) hs.2⟩
      · have heq : (⟨1, hival⟩ : Fin _) = 1 := Fin.ext (fin_val_one _).symm
        rw [heq, unitaryRel_one] at hs ⊢
        exact ⟨congrArg (h • ·) hs.1, (MulAction.injective h).ne hs.2⟩
      · have heq : (⟨2, hival⟩ : Fin _) = 2 := Fin.ext (fin_val_two _).symm
        rw [heq, unitaryRel_two] at hs ⊢
        exact ⟨congrArg (h • ·) hs.1, (MulAction.injective h).ne hs.2⟩
      · have heq : (⟨3, hival⟩ : Fin _) = 3 := Fin.ext (fin_val_three _).symm
        rw [heq, unitaryRel_three] at hs ⊢
        exact ⟨congrArg (h • ·) hs.1, (MulAction.injective h).ne hs.2⟩
    · rcases eq_or_lt_of_le hige with hi4 | hi5
      · have heq : i = 4 := Fin.ext (hi4.symm.trans (fin_val_four _).symm)
        rw [heq, unitaryRel_four] at hs ⊢
        exact MulAction.mem_orbit_trans (MulAction.mem_orbit s h) hs
      · rw [unitaryRel_of_five_le T hi5] at hs ⊢
        exact MulAction.mem_orbit_trans (MulAction.mem_orbit s h) hs
  exact ⟨fun hgt ↦ inv_smul_smul g t ▸ hforw g⁻¹ (g • t) hgt, hforw g t⟩

section FiniteInvolutionAST

variable {F : Type*} [Field F] [Finite F] {σ : F →+* F} [FiniteField.IsQuadraticInvolution σ]

/-- Fiber characterization of `unitaryRel T 4` over `([u], [v])`:
`([u], [v], z) ∈ unitaryRel T 4 ↔ z ∈ omega0 F σ`. -/
theorem ptU_ptV_mem_unitaryRel_four_iff (T : UnitaryTransversal F σ) (z : IsotropicCone F σ) :
    (ptU F σ, ptV F σ, z) ∈ unitaryRel T 4 ↔ z ∈ omega0 F σ := by
  rw [unitaryRel_four, mem_orbit_triple_iff_mem_orbit_twoPointStab]
  exact orbit_ptOmega0 T.ha_ne T.ha_trace ▸ Iff.rfl

/-- Independence of $R_4$ from the choice of nonzero trace-zero parameter `a`: for every `a ≠ 0`
with `a + σ a = 0`, `unitaryRel T 4` equals the `U(3, q²)`-orbit of `([u], [v], [a u + v])`. -/
theorem unitaryRel_four_eq_orbit_ptOmega0 (T : UnitaryTransversal F σ) {a : F}
    (ha0 : a ≠ 0) (ha : a + σ a = 0) :
    unitaryRel T 4 =
      MulAction.orbit (UnitaryGroup3 F σ) (ptU F σ, ptV F σ, ptOmega0 ha0 ha) := by
  have hmem : (ptU F σ, ptV F σ, ptOmega0 ha0 ha) ∈ unitaryRel T 4 :=
    (ptU_ptV_mem_unitaryRel_four_iff T _).mpr (ptOmega0_mem_omega0 ha0 ha)
  rw [unitaryRel_four] at hmem ⊢
  exact (MulAction.orbit_eq_iff.mpr hmem).symm

/-- `unitaryRel T 4` is independent of the transversal `T : UnitaryTransversal F σ`. -/
theorem unitaryRel_four_indep (T₁ T₂ : UnitaryTransversal F σ) :
    unitaryRel T₁ 4 = unitaryRel T₂ 4 :=
  (unitaryRel_four_eq_orbit_ptOmega0 T₁ T₂.ha_ne T₂.ha_trace).trans (unitaryRel_four T₂).symm

/-- Parametric fiber membership for `unitaryRel T i` (`5 ≤ i.val`) on `ptOmegaPrime hbc`. -/
theorem ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) {b c : F}
    (hbc : b + σ b + c * σ c = 0) :
    (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∈ unitaryRel T i ↔
      sameF0Coset σ b (T.b (toTransversalIdx hi)) := by
  rw [unitaryRel_of_five_le T hi, mem_orbit_triple_iff_mem_orbit_twoPointStab]
  exact ptOmegaPrime_mem_orbit_iff hbc (T.hbc (toTransversalIdx hi))

/-- Parametric fiber membership for `unitaryRel T (idxOfFive t)` on `ptOmegaPrime hbc`. -/
theorem ptU_ptV_ptOmegaPrime_mem_unitaryRel_idxOfFive_iff (T : UnitaryTransversal F σ)
    (t : Fin (qParam F σ)) {b c : F} (hbc : b + σ b + c * σ c = 0) :
    (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∈ unitaryRel T (idxOfFive t) ↔
      sameF0Coset σ b (T.b t) := by
  rw [ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T (five_le_idxOfFive t),
    toTransversalIdx_idxOfFive]

/-- General fiber characterization of `unitaryRel T i` (`5 ≤ i.val`) over `([u], [v])`. -/
theorem ptU_ptV_mem_unitaryRel_of_five_le_iff (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (z : IsotropicCone F σ) :
    (ptU F σ, ptV F σ, z) ∈ unitaryRel T i ↔
      ∃ (b c : F) (_ : b + σ b ≠ 0) (hbc : b + σ b + c * σ c = 0),
        z = ptOmegaPrime hbc ∧ sameF0Coset σ b (T.b (toTransversalIdx hi)) := by
  constructor
  · intro hz
    rw [unitaryRel_of_five_le T hi, mem_orbit_triple_iff_mem_orbit_twoPointStab] at hz
    obtain ⟨g, hg⟩ := hz
    have hz_mem : z ∈ omegaPrime F σ := by
      rw [← hg]
      exact smul_mem_omegaPrime g.2
        (ptOmegaPrime_mem_omegaPrime (T.hb_trace (toTransversalIdx hi))
          (T.hbc (toTransversalIdx hi)))
    obtain ⟨b, c, hb, hbc, rfl⟩ := mem_omegaPrime_iff.mp hz_mem
    refine ⟨b, c, hb, hbc, rfl, ?_⟩
    exact (ptOmegaPrime_mem_orbit_iff hbc (T.hbc (toTransversalIdx hi))).mp ⟨g, hg⟩
  · rintro ⟨b, c, _, hbc, rfl, hcoset⟩
    exact (ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hi hbc).mpr hcoset

/-- General fiber characterization of `unitaryRel T (idxOfFive t)` over `([u], [v])`. -/
theorem ptU_ptV_mem_unitaryRel_idxOfFive_iff (T : UnitaryTransversal F σ)
    (t : Fin (qParam F σ)) (z : IsotropicCone F σ) :
    (ptU F σ, ptV F σ, z) ∈ unitaryRel T (idxOfFive t) ↔
      ∃ (b c : F) (_ : b + σ b ≠ 0) (hbc : b + σ b + c * σ c = 0),
        z = ptOmegaPrime hbc ∧ sameF0Coset σ b (T.b t) := by
  rw [ptU_ptV_mem_unitaryRel_of_five_le_iff T (five_le_idxOfFive t), toTransversalIdx_idxOfFive]

/-- The explicit relation family `unitaryRel T` forms an association scheme on triples on
`IsotropicCone F σ`. -/
theorem isTripleAssociationScheme_unitaryRel (T : UnitaryTransversal F σ) :
    IsTripleAssociationScheme (unitaryRel T) := by
  have hΩ : 3 ≤ Nat.card (IsotropicCone F σ) := three_le_natCard_isotropicCone F σ
  have hm : 4 ≤ qParam F σ + 4 := by omega
  have h4val : (4 : Fin (qParam F σ + 4 + 1)).val = 4 := fin_val_four _
  have horb : ∀ i : Fin (qParam F σ + 4 + 1), 4 ≤ i.val →
      ∃ t : IsotropicCone F σ × IsotropicCone F σ × IsotropicCone F σ,
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
          unitaryRel T i = MulAction.orbit (UnitaryGroup3 F σ) t := by
    intro i hi
    rcases eq_or_lt_of_le hi with hi4 | hi5
    · have heq : i = 4 := Fin.ext (hi4.symm.trans h4val.symm)
      subst heq
      exact ⟨(ptU F σ, ptV F σ, ptOmega0 T.ha_ne T.ha_trace), ptU_ne_ptV F σ,
        (ptOmega0_ne_ptV T.ha_ne T.ha_trace).symm, (ptOmega0_ne_ptU T.ha_ne T.ha_trace).symm,
        unitaryRel_four T⟩
    · let idx := toTransversalIdx hi5
      exact ⟨(ptU F σ, ptV F σ, ptOmegaPrime (T.hbc idx)), ptU_ne_ptV F σ,
        (ptOmegaPrime_ne_ptV (T.hb_trace idx) (T.hbc idx)).symm,
        (ptOmegaPrime_ne_ptU (T.hbc idx)).symm, unitaryRel_of_five_le T hi5⟩
  refine isTripleAssociationScheme_of_twoTransitive_pairwiseDisjoint
    (G := UnitaryGroup3 F σ) hΩ hm ?_ ?_ horb
    (unitaryRel_zero T) (unitaryRel_one T) (unitaryRel_two T) (unitaryRel_three T)
  · intro i j hi hj hne
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases eq_or_lt_of_le hi with hi4 | hi5
    · have hi_eq : i = 4 := Fin.ext (hi4.symm.trans h4val.symm)
      subst hi_eq
      rcases eq_or_lt_of_le hj with hj4 | hj5
      · exact hne (Fin.ext (h4val.trans hj4))
      · rw [unitaryRel_four] at hxi
        obtain ⟨g, rfl⟩ := hxi
        rw [smul_mem_unitaryRel_iff, ptU_ptV_mem_unitaryRel_of_five_le_iff T hj5] at hxj
        obtain ⟨b, c, hb, hbc, heq, _⟩ := hxj
        exact ptOmegaPrime_ne_ptOmega0 T.ha_ne T.ha_trace hb hbc heq.symm
    · rcases eq_or_lt_of_le hj with hj4 | hj5
      · have hj_eq : j = 4 := Fin.ext (hj4.symm.trans h4val.symm)
        subst hj_eq
        rw [unitaryRel_four] at hxj
        obtain ⟨g, rfl⟩ := hxj
        rw [smul_mem_unitaryRel_iff, ptU_ptV_mem_unitaryRel_of_five_le_iff T hi5] at hxi
        obtain ⟨b, c, hb, hbc, heq, _⟩ := hxi
        exact ptOmegaPrime_ne_ptOmega0 T.ha_ne T.ha_trace hb hbc heq.symm
      · rw [unitaryRel_of_five_le T hi5] at hxi
        obtain ⟨g, rfl⟩ := hxi
        rw [smul_mem_unitaryRel_iff,
          ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hj5] at hxj
        have hidx := (T.sameF0Coset_b_iff).mp hxj
        exact hne ((toTransversalIdx_inj hi5 hj5).mp hidx)
  · rintro ⟨x, y, z⟩ h12 h23 h13
    obtain ⟨w, hw⟩ := exists_mem_orbit_of_pairwise_ne (G := UnitaryGroup3 F σ)
      (ptU_ne_ptV F σ) h12 h23 h13
    obtain ⟨g, hg⟩ := hw
    rcases mem_ofFixingSubgroup_ptU_ptV_iff.mp w.2 with hw0 | hw'
    · refine ⟨4, by rw [h4val], ?_⟩
      rw [← hg, smul_mem_unitaryRel_iff, ptU_ptV_mem_unitaryRel_four_iff]
      exact hw0
    · obtain ⟨b, c, hb, hbc, hw_eq⟩ := mem_omegaPrime_iff.mp hw'
      obtain ⟨idx, hcoset⟩ := T.hb_cover b hb
      refine ⟨idxOfFive idx, four_le_idxOfFive idx, ?_⟩
      rw [← hg, smul_mem_unitaryRel_iff, hw_eq,
        ptU_ptV_ptOmegaPrime_mem_unitaryRel_idxOfFive_iff]
      exact hcoset

end FiniteInvolutionAST

end ExplicitUnitaryAST

/-! ### 3. Valencies of the Nontrivial Relations -/

section Valencies

variable {F : Type*} [Field F] [Finite F] {σ : F →+* F} [FiniteField.IsQuadraticInvolution σ]

/-- The valency $n_4$ of $R_4 = ([u], [v], [a u + v])^{U(3, q^2)}$ equals $q - 1$. -/
theorem valency_unitaryRel_four (T : UnitaryTransversal F σ) :
    valency (unitaryRel T) 4 = qParam F σ - 1 := by
  rw [valency_eq_natCard_orbit_twoPointStab (isTripleAssociationScheme_unitaryRel T)
    (ptU_ne_ptV F σ) (unitaryRel_four T)]
  exact natCard_orbit_ptOmega0 T.ha_ne T.ha_trace

/-- For every relation index $i \ge 5$, the valency $n_i$ of $R_i$ equals $q^2 - 1$. -/
theorem valency_unitaryRel_of_five_le (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) :
    valency (unitaryRel T) i = qParam F σ ^ 2 - 1 := by
  rw [valency_eq_natCard_orbit_twoPointStab (isTripleAssociationScheme_unitaryRel T)
    (ptU_ne_ptV F σ) (unitaryRel_of_five_le T hi)]
  exact natCard_orbit_ptOmegaPrime (T.hb_trace (toTransversalIdx hi))
    (T.hbc (toTransversalIdx hi))

/-- Specialization of `valency_unitaryRel_of_five_le` to `idxOfFive t`. -/
@[simp]
theorem valency_unitaryRel_idxOfFive (T : UnitaryTransversal F σ) (t : Fin (qParam F σ)) :
    valency (unitaryRel T) (idxOfFive t) = qParam F σ ^ 2 - 1 :=
  valency_unitaryRel_of_five_le T (five_le_idxOfFive t)

end Valencies

/-! ### 4. Even-Characteristic Primitive-Element Transversal and Errata Counterexamples -/

section EvenCharacteristicAndErrata

private lemma natCard_units_eq_qParam_sq_sub_one (F : Type*) [Field F] [Finite F] (σ : F →+* F)
    [FiniteField.IsQuadraticInvolution σ] : Nat.card Fˣ = qParam F σ ^ 2 - 1 := by
  have e : Fˣ ≃ {x : F // x ≠ 0} :=
    ⟨fun u ↦ ⟨u.1, u.ne_zero⟩, fun x ↦ Units.mk0 x.1 x.2, fun u ↦ by ext; rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, natCard_ne_zero F σ]

/-- Every finite field `F` possesses a primitive element `α ≠ 0` whose natural-number powers
generate all nonzero elements of `F`. -/
theorem exists_primitive_element (F : Type*) [Field F] [Finite F] :
    ∃ α : F, α ≠ 0 ∧ ∀ x : F, x ≠ 0 → ∃ k : ℕ, α ^ k = x := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  refine ⟨(u : F), u.ne_zero, fun x hx ↦ ?_⟩
  obtain ⟨k, hk⟩ := hu (Units.mk0 x hx)
  exact ⟨k, by simpa using congrArg (Units.val : Fˣ → F) hk⟩

/-- Over a finite field `F` with quadratic involution `σ`, for any nonzero `α : F`, the
`(q + 1)`-st power `α ^ (qParam F σ + 1)` belongs to $F_0^\times$. -/
theorem inF0Units_pow_qParam_add_one {F : Type*} [Field F] [Finite F] {σ : F →+* F}
    [FiniteField.IsQuadraticInvolution σ] {α : F} (hα0 : α ≠ 0) :
    inF0Units σ (α ^ (qParam F σ + 1)) := by
  refine ⟨pow_ne_zero _ hα0, ?_⟩
  have hpow_one : α ^ (qParam F σ ^ 2 - 1) = 1 := by
    let u : Fˣ := Units.mk0 α hα0
    have hu : u ^ Nat.card Fˣ = 1 := pow_card_eq_one'
    rw [natCard_units_eq_qParam_sq_sub_one F σ] at hu
    simpa [u] using congrArg (Units.val : Fˣ → F) hu
  have hq : 1 < qParam F σ := one_lt_qParam (σ := σ)
  have hexp : (qParam F σ + 1) * qParam F σ = (qParam F σ ^ 2 - 1) + (qParam F σ + 1) := by
    zify [show 1 ≤ qParam F σ ^ 2 by nlinarith]
    ring
  rw [apply_eq_pow_qParam, ← pow_mul, hexp, pow_add, hpow_one, one_mul]

private lemma inF0Units_pow {F : Type*} [Field F] {σ : F →+* F} {x : F}
    (hx : inF0Units σ x) (n : ℕ) : inF0Units σ (x ^ n) :=
  ⟨pow_ne_zero n hx.1, by rw [map_pow, hx.2]⟩

private lemma charTwo_add_self {F : Type*} [Field F] [CharP F 2] (x : F) : x + x = 0 := by
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  rw [← two_mul, h2, zero_mul]

private lemma charTwo_add_eq_zero_iff {F : Type*} [Field F] [CharP F 2] {x y : F} :
    x + y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ charTwo_add_self y⟩
  calc x = x + (y + y) := by rw [charTwo_add_self, add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

/-- In characteristic `2`, the fixed subfield `fixedSubfield F σ` is contained in the kernel of
the relative trace map `x ↦ x + σ x`. -/
theorem fixedSubfield_subset_ker_trace_of_charTwo (F : Type*) [Field F] [CharP F 2]
    (σ : F →+* F) :
    (fixedSubfield F σ : Set F) ⊆ {x : F | x + σ x = 0} := by
  intro r hr
  change r + σ r = 0
  rw [mem_fixedSubfield_iff.mp hr]
  exact charTwo_add_self r

/-- In characteristic `2`, every element of $F_0^\times$ has relative trace zero. -/
theorem add_map_eq_zero_of_inF0Units_charTwo {F : Type*} [Field F] [CharP F 2] {σ : F →+* F}
    {r : F} (hr : inF0Units σ r) : r + σ r = 0 :=
  fixedSubfield_subset_ker_trace_of_charTwo F σ (mem_fixedSubfield_of_inF0Units hr)

/-- For a primitive element `α` of `F` (`∀ x ≠ 0, ∃ k, α ^ k = x`), a power `α ^ m` belongs to
$F_0^\times$ if and only if `qParam F σ + 1` divides `m`. -/
theorem inF0Units_pow_iff_dvd_of_primitive {F : Type*} [Field F] [Finite F] {σ : F →+* F}
    [FiniteField.IsQuadraticInvolution σ] {α : F} (hα0 : α ≠ 0)
    (hα : ∀ x : F, x ≠ 0 → ∃ k : ℕ, α ^ k = x) (m : ℕ) :
    inF0Units σ (α ^ m) ↔ (qParam F σ + 1) ∣ m := by
  refine ⟨fun hm ↦ ?_, fun ⟨d, hd⟩ ↦ by
    rw [hd, pow_mul]
    exact inF0Units_pow (inF0Units_pow_qParam_add_one hα0) d⟩
  let u : Fˣ := Units.mk0 α hα0
  have htop : Subgroup.zpowers u = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro v
    obtain ⟨k, hk⟩ := hα v.1 v.ne_zero
    exact ⟨(k : ℤ), by ext; simpa [u] using hk⟩
  have hord : orderOf u = qParam F σ ^ 2 - 1 := by
    rw [← Nat.card_zpowers, htop, Subgroup.card_top, natCard_units_eq_qParam_sq_sub_one F σ]
  have hq : 1 < qParam F σ := one_lt_qParam (σ := σ)
  have hpow_eq : α ^ (m * qParam F σ) = α ^ m := by
    have hσm := hm.2
    rwa [apply_eq_pow_qParam, ← pow_mul] at hσm
  have hu_one : u ^ (m * (qParam F σ - 1)) = 1 := by
    have hexp : m * qParam F σ = m + m * (qParam F σ - 1) := by
      zify [hq.le]; ring
    have hval : (u ^ m : Fˣ) * u ^ (m * (qParam F σ - 1)) = u ^ m * 1 := by
      ext
      simpa [u, ← pow_add, ← hexp] using hpow_eq
    exact mul_left_cancel hval
  have hdvd : qParam F σ ^ 2 - 1 ∣ m * (qParam F σ - 1) := by
    rw [← hord]
    exact orderOf_dvd_iff_pow_eq_one.mpr hu_one
  have hfac : qParam F σ ^ 2 - 1 = (qParam F σ + 1) * (qParam F σ - 1) := by
    zify [hq.le, show 1 ≤ qParam F σ ^ 2 by nlinarith]; ring
  rw [hfac] at hdvd
  exact (mul_dvd_mul_iff_right (show qParam F σ - 1 ≠ 0 by omega)).mp hdvd

/-- Repaired even-characteristic parameter transversal constructed from a primitive element `α` of
`F`: `a = α ^ (q + 1)` and `b t = α ^ ((q + 1) + (t.val + 1))` for `t : Fin q` (corresponding to
$b_i = \alpha^{(q + 1) + (i - 4)}$ for $5 \le i \le q + 4$). -/
noncomputable def evenCharTransversal {F : Type*} [Field F] [Finite F] [CharP F 2]
    (σ : F →+* F) [FiniteField.IsQuadraticInvolution σ] {α : F} (hα0 : α ≠ 0)
    (hα : ∀ x : F, x ≠ 0 → ∃ k : ℕ, α ^ k = x) : UnitaryTransversal F σ :=
  let q := qParam F σ
  let b : Fin q → F := fun t ↦ α ^ ((q + 1) + (t.val + 1))
  have hb_trace : ∀ t : Fin q, b t + σ (b t) ≠ 0 := by
    intro t h0
    have hfix : σ (b t) = b t := (charTwo_add_eq_zero_iff.mp h0).symm
    have hin : inF0Units σ (b t) := ⟨pow_ne_zero _ hα0, hfix⟩
    have hdvd : (q + 1) ∣ ((q + 1) + (t.val + 1)) :=
      (inF0Units_pow_iff_dvd_of_primitive hα0 hα _).mp hin
    have hdvd' : (q + 1) ∣ (t.val + 1) := (Nat.dvd_add_right (dvd_refl (q + 1))).mp hdvd
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := t.isLt; omega) hdvd'
  { a := α ^ (q + 1)
    ha_ne := pow_ne_zero _ hα0
    ha_trace := add_map_eq_zero_of_inF0Units_charTwo (inF0Units_pow_qParam_add_one hα0)
    b := b
    c := fun t ↦ (exists_add_map_add_mul_map_eq_zero F σ (b t)).choose
    hb_trace := hb_trace
    hbc := fun t ↦ (exists_add_map_add_mul_map_eq_zero F σ (b t)).choose_spec
    hb_incomp := by
      have hlt : ∀ {s t : Fin q}, s.val < t.val → ¬ sameF0Coset σ (b t) (b s) := by
        intro s t hst hcoset
        have hdiv : b t / b s = α ^ (t.val - s.val) := by
          dsimp [b]
          have hexp : (q + 1) + (t.val + 1) = (t.val - s.val) + ((q + 1) + (s.val + 1)) := by
            omega
          rw [hexp, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _ hα0)]
        have hin : inF0Units σ (α ^ (t.val - s.val)) := by
          rw [← hdiv]
          exact (sameF0Coset_iff_div (pow_ne_zero _ hα0)).mp hcoset
        have hdvd := (inF0Units_pow_iff_dvd_of_primitive hα0 hα (t.val - s.val)).mp hin
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := t.isLt; omega) hdvd
      intro s t hne hcoset
      rcases lt_trichotomy s.val t.val with hst | hveq | hts
      · exact hlt hst (sameF0Coset_symm hcoset)
      · exact hne (Fin.ext hveq)
      · exact hlt hts hcoset
    hb_cover := by
      intro x hx
      obtain ⟨k, rfl⟩ := hα x (ne_zero_of_add_map_ne_zero hx)
      have hndvd : ¬ ((q + 1) ∣ k) := fun hdvd ↦ hx <|
        add_map_eq_zero_of_inF0Units_charTwo
          ((inF0Units_pow_iff_dvd_of_primitive hα0 hα k).mpr hdvd)
      have hmod_ne : k % (q + 1) ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
      have hmod_lt : k % (q + 1) < q + 1 := Nat.mod_lt k (by omega)
      let t : Fin q := ⟨k % (q + 1) - 1, by omega⟩
      have ht : t.val + 1 = k % (q + 1) := by dsimp [t]; omega
      let g : F := α ^ (q + 1)
      have hg : inF0Units σ g := inF0Units_pow_qParam_add_one hα0
      refine ⟨t, ⟨g ^ (k / (q + 1)) * g⁻¹,
        inF0Units_mul (inF0Units_pow hg _) (inF0Units_inv hg), ?_⟩⟩
      dsimp [b]
      rw [ht]
      have hk_eq : α ^ k = g ^ (k / (q + 1)) * α ^ (k % (q + 1)) := by
        conv_lhs => rw [← Nat.div_add_mod k (q + 1)]
        rw [pow_add, pow_mul]
      rw [hk_eq, pow_add]
      change g ^ (k / (q + 1)) * α ^ (k % (q + 1)) =
        g ^ (k / (q + 1)) * g⁻¹ * (g * α ^ (k % (q + 1)))
      rw [mul_assoc (g ^ (k / (q + 1))), ← mul_assoc g⁻¹, inv_mul_cancel₀ hg.1, one_mul] }

/-- Definitional `a`-parameter of `evenCharTransversal`. -/
@[simp]
theorem evenCharTransversal_a {F : Type*} [Field F] [Finite F] [CharP F 2]
    (σ : F →+* F) [FiniteField.IsQuadraticInvolution σ] {α : F} (hα0 : α ≠ 0)
    (hα : ∀ x : F, x ≠ 0 → ∃ k : ℕ, α ^ k = x) :
    (evenCharTransversal σ hα0 hα).a = α ^ (qParam F σ + 1) := by rfl

/-- Definitional `b`-transversal of `evenCharTransversal`. -/
@[simp]
theorem evenCharTransversal_b {F : Type*} [Field F] [Finite F] [CharP F 2]
    (σ : F →+* F) [FiniteField.IsQuadraticInvolution σ] {α : F} (hα0 : α ≠ 0)
    (hα : ∀ x : F, x ≠ 0 → ∃ k : ℕ, α ^ k = x) (t : Fin (qParam F σ)) :
    (evenCharTransversal σ hα0 hα).b t = α ^ ((qParam F σ + 1) + (t.val + 1)) := by rfl

/-- Erratum verification for the coset count of $F^\times / F_0^\times$ vs.
$(F \setminus \ker T) / F_0^\times$: the quotient `UnitsCosetQuotient F σ`
($F^\times / F_0^\times$) has cardinality `q + 1 ≠ q`, whereas `TraceNeZeroCosetQuotient F σ`
($(F \setminus \ker T) / F_0^\times$) has cardinality `q`. -/
theorem errata_cosets_fUnits_mod_f0Units
    (F : Type*) [Field F] [Finite F] (σ : F →+* F) [FiniteField.IsQuadraticInvolution σ] :
    Nat.card (UnitsCosetQuotient F σ) = qParam F σ + 1 ∧
      Nat.card (UnitsCosetQuotient F σ) ≠ qParam F σ ∧
      Nat.card (TraceNeZeroCosetQuotient F σ) = qParam F σ :=
  ⟨natCard_unitsCosetQuotient F σ, by rw [natCard_unitsCosetQuotient]; omega,
    natCard_traceNeZeroCosetQuotient F σ⟩

/-- Erratum counterexample on `GaloisField 2 2` ($\mathrm{GF}(4)$, $q = 2$) with
`frobeniusInvolution 2 1`: the index range $\{4, \dots, q + 4\} = \{4, 5, 6\}$ has $q + 1 = 3$
elements rather than $q = 2$, and for every nonzero element $\alpha \in \mathrm{GF}(4)^\times$
(hence for every primitive element generating $\mathrm{GF}(4)^\times$), at $i = q + 4 = 6$ we have
$\alpha^{(2 + 1) + 6} = \alpha^9 = 1$ and
$\alpha^{(2 + 1) + 6} + \sigma(\alpha^{(2 + 1) + 6}) = 0$, so
$\alpha^{(2 + 1) + 6} \notin \{b : b + \sigma(b) \ne 0\}$. -/
theorem errata_evenChar_i_eq_q_add_four_in_ker_trace :
    qParam (GaloisField 2 2) (frobeniusInvolution 2 1) = 2 ∧
      (Finset.Icc 4 (2 + 4)).card = 2 + 1 ∧
      ∀ α : GaloisField 2 2, α ≠ 0 →
        α ^ ((2 + 1) + 6) = 1 ∧
          α ^ ((2 + 1) + 6) + frobeniusInvolution 2 1 (α ^ ((2 + 1) + 6)) = 0 ∧
          α ^ ((2 + 1) + 6) ∉
            {b : GaloisField 2 2 | b + frobeniusInvolution 2 1 b ≠ 0} := by
  have hq : qParam (GaloisField 2 (2 * 1)) (frobeniusInvolution 2 1) = 2 := by
    simpa using qParam_frobeniusInvolution 2 1
  refine ⟨hq, by decide, fun α hα0 ↦ ?_⟩
  have hcard_units : Nat.card (GaloisField 2 (2 * 1))ˣ = 3 := by
    rw [natCard_units_eq_qParam_sq_sub_one (GaloisField 2 (2 * 1)) (frobeniusInvolution 2 1), hq]
    rfl
  have hα3 : α ^ 3 = 1 := by
    let u : (GaloisField 2 (2 * 1))ˣ := Units.mk0 α hα0
    have hu : u ^ Nat.card (GaloisField 2 (2 * 1))ˣ = 1 := pow_card_eq_one'
    rw [hcard_units] at hu
    simpa [u] using congrArg (Units.val : (GaloisField 2 (2 * 1))ˣ → _) hu
  have hα9 : α ^ ((2 + 1) + 6) = 1 := by
    change α ^ (3 * 3) = 1
    rw [pow_mul, hα3, one_pow]
  have htr : α ^ ((2 + 1) + 6) + frobeniusInvolution 2 1 (α ^ ((2 + 1) + 6)) = 0 := by
    rw [hα9, map_one]
    exact charTwo_add_self (1 : GaloisField 2 2)
  exact ⟨hα9, htr, fun hmem ↦ hmem htr⟩

end EvenCharacteristicAndErrata

/-! ### 5. Hermitian Triple Invariant `tripleKappa` and $S_3$-Action on `unitaryRel` -/

section TripleKappaAndPermutations

private lemma hermitianForm_add_smul_add_smul' {F : Type*} [CommRing F] (σ : F →+* F)
    (a b : F) (x y : Fin 3 → F) :
    hermitianForm σ (a • x + b • y) (a • x + b • y) =
      a * σ a * hermitianForm σ x x + a * σ b * hermitianForm σ x y +
        b * σ a * hermitianForm σ y x + b * σ b * hermitianForm σ y y := by
  rw [hermitianForm_add_left, hermitianForm_add_right, hermitianForm_add_right,
    hermitianForm_smul_left, hermitianForm_smul_left, hermitianForm_smul_left,
    hermitianForm_smul_left, hermitianForm_smul_right, hermitianForm_smul_right,
    hermitianForm_smul_right, hermitianForm_smul_right]
  ring

/-- Over any field with a nontrivial involution `σ`, two nonzero isotropic vectors `x, y` satisfy
`hermitianForm σ x y = 0` if and only if they define the same projective isotropic line. -/
theorem hermitianForm_eq_zero_iff_lineMk_eq_of_involutive {F : Type*} [Field F] {σ : F →+* F}
    (hσ : Function.Involutive σ) (hne : σ ≠ RingHom.id F) {x y : Fin 3 → F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hx_iso : hermitianForm σ x x = 0)
    (hy_iso : hermitianForm σ y y = 0) :
    hermitianForm σ x y = 0 ↔ lineMk hx hx_iso = lineMk hy hy_iso := by
  constructor
  · intro hxy
    by_contra hline
    have hli : LinearIndependent F ![x, y] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      have hc0 : c 0 = 0 := by
        by_contra h0
        apply hline
        rw [lineMk_eq_lineMk_iff']
        refine ⟨-(c 0)⁻¹ * c 1, ?_⟩
        have h1 : c 0 • x = -(c 1 • y) := eq_neg_of_add_eq_zero_left hc
        have h2 := congrArg ((c 0)⁻¹ • ·) h1
        simp only [smul_neg, smul_smul, inv_mul_cancel₀ h0, one_smul] at h2
        rw [h2, neg_mul, neg_smul]
      have hc1 : c 1 = 0 := by
        have h1 : c 1 • y = 0 := by simpa [hc0] using hc
        exact (smul_eq_zero.mp h1).resolve_right hy
      intro i; fin_cases i <;> assumption
    have hyx : hermitianForm σ y x = 0 := by
      rw [hermitianForm_swap hσ, hxy, map_zero]
    have hrange : Set.range ![x, y] = ({x, y} : Set (Fin 3 → F)) := by
      ext z; simp [or_comm]
    let W : Submodule F (Fin 3 → F) := Submodule.span F (Set.range ![x, y])
    have hW_iso : ∀ z ∈ W, hermitianForm σ z z = 0 := by
      intro z hz
      have hz' : z ∈ Submodule.span F ({x, y} : Set (Fin 3 → F)) := by
        simpa [W, hrange] using hz
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz'
      rw [hermitianForm_add_smul_add_smul', hx_iso, hxy, hyx, hy_iso]
      ring
    have hle := finrank_le_one_of_totallyIsotropic hσ hne hW_iso
    have hdim : Module.finrank F W = 2 := by
      dsimp [W]
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    omega
  · intro hline
    obtain ⟨a, rfl⟩ := (lineMk_eq_lineMk_iff' hx hy hx_iso hy_iso).mp hline
    rw [hermitianForm_smul_left, hy_iso, mul_zero]

/-- For nonzero isotropic vectors `x, y`, `hermitianForm σ x y = 0` iff
`lineMk hx hx_iso = lineMk hy hy_iso`. -/
theorem hermitianForm_eq_zero_iff_lineMk_eq {F : Type*} [Field F] [Finite F] {σ : F →+* F}
    [hσ : FiniteField.IsQuadraticInvolution σ] {x y : Fin 3 → F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hx_iso : hermitianForm σ x x = 0)
    (hy_iso : hermitianForm σ y y = 0) :
    hermitianForm σ x y = 0 ↔ lineMk hx hx_iso = lineMk hy hy_iso :=
  hermitianForm_eq_zero_iff_lineMk_eq_of_involutive hσ.involutive hσ.ne_id hx hy hx_iso hy_iso

/-- Negated form of `hermitianForm_eq_zero_iff_lineMk_eq`: `hermitianForm σ x y ≠ 0` iff
`lineMk hx hx_iso ≠ lineMk hy hy_iso`. -/
theorem hermitianForm_ne_zero_iff_lineMk_ne {F : Type*} [Field F] [Finite F] {σ : F →+* F}
    [FiniteField.IsQuadraticInvolution σ] {x y : Fin 3 → F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hx_iso : hermitianForm σ x x = 0)
    (hy_iso : hermitianForm σ y y = 0) :
    hermitianForm σ x y ≠ 0 ↔ lineMk hx hx_iso ≠ lineMk hy hy_iso :=
  (hermitianForm_eq_zero_iff_lineMk_eq hx hy hx_iso hy_iso).not

/-- The projective Hermitian triple ratio
$\kappa(x, y, z) = \frac{B(z, y)}{B(z, x) B(x, y)}$. -/
def tripleKappa {F : Type*} [Field F] (σ : F →+* F) (x y z : Fin 3 → F) : F :=
  hermitianForm σ z y / (hermitianForm σ z x * hermitianForm σ x y)

/-- Definitional formula for `tripleKappa`. -/
theorem tripleKappa_def {F : Type*} [Field F] (σ : F →+* F) (x y z : Fin 3 → F) :
    tripleKappa σ x y z =
      hermitianForm σ z y / (hermitianForm σ z x * hermitianForm σ x y) := by rfl

/-- `tripleKappa` is invariant under the action of `UnitaryGroup3 F σ`. -/
@[simp]
theorem tripleKappa_mulVec {F : Type*} [Field F] {σ : F →+* F} (g : UnitaryGroup3 F σ)
    (x y z : Fin 3 → F) :
    tripleKappa σ (g.1.1 *ᵥ x) (g.1.1 *ᵥ y) (g.1.1 *ᵥ z) = tripleKappa σ x y z := by
  simp only [tripleKappa_def, mem_unitaryGroup3_iff.mp g.2]

/-- Scaling the first vector `x ↦ r • x` multiplies `tripleKappa` by `(r * σ r)⁻¹`. -/
theorem tripleKappa_smul_left {F : Type*} [Field F] (σ : F →+* F) (r : F)
    (x y z : Fin 3 → F) :
    tripleKappa σ (r • x) y z = (r * σ r)⁻¹ * tripleKappa σ x y z := by
  simp only [tripleKappa_def, hermitianForm_smul_left, hermitianForm_smul_right]
  ring

/-- Scaling the second vector `y ↦ s • y` (`s ≠ 0`) leaves `tripleKappa` invariant. -/
@[simp]
theorem tripleKappa_smul_mid {F : Type*} [Field F] (σ : F →+* F) {s : F} (hs : s ≠ 0)
    (x y z : Fin 3 → F) :
    tripleKappa σ x (s • y) z = tripleKappa σ x y z := by
  have hσs : σ s ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hs
  simp only [tripleKappa_def, hermitianForm_smul_right]
  calc σ s * hermitianForm σ z y / (hermitianForm σ z x * (σ s * hermitianForm σ x y))
      = (σ s * hermitianForm σ z y) / (σ s * (hermitianForm σ z x * hermitianForm σ x y)) := by
          ring
    _ = hermitianForm σ z y / (hermitianForm σ z x * hermitianForm σ x y) :=
          mul_div_mul_left _ _ hσs

/-- Scaling the third vector `z ↦ t • z` (`t ≠ 0`) leaves `tripleKappa` invariant. -/
@[simp]
theorem tripleKappa_smul_right {F : Type*} [Field F] (σ : F →+* F) {t : F} (ht : t ≠ 0)
    (x y z : Fin 3 → F) :
    tripleKappa σ x y (t • z) = tripleKappa σ x y z := by
  simp only [tripleKappa_def, hermitianForm_smul_left]
  calc t * hermitianForm σ z y / (t * hermitianForm σ z x * hermitianForm σ x y)
      = (t * hermitianForm σ z y) / (t * (hermitianForm σ z x * hermitianForm σ x y)) := by ring
    _ = hermitianForm σ z y / (hermitianForm σ z x * hermitianForm σ x y) :=
          mul_div_mul_left _ _ ht

/-- Full projective scaling law for `tripleKappa`: scaling `(x, y, z) ↦ (r • x, s • y, t • z)`
with `s ≠ 0` and `t ≠ 0` multiplies `tripleKappa` by `(r * σ r)⁻¹`. -/
theorem tripleKappa_smul {F : Type*} [Field F] (σ : F →+* F) {r s t : F}
    (hs : s ≠ 0) (ht : t ≠ 0) (x y z : Fin 3 → F) :
    tripleKappa σ (r • x) (s • y) (t • z) = (r * σ r)⁻¹ * tripleKappa σ x y z := by
  rw [tripleKappa_smul_right σ ht, tripleKappa_smul_mid σ hs, tripleKappa_smul_left]

/-- Projective scaling by nonzero scalars `r, s, t ≠ 0` preserves the $F_0^\times$-coset of
`tripleKappa`. -/
theorem sameF0Coset_tripleKappa_smul {F : Type*} [Field F] {σ : F →+* F}
    (hσ : Function.Involutive σ) {r s t : F} (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (x y z : Fin 3 → F) :
    sameF0Coset σ (tripleKappa σ (r • x) (s • y) (t • z)) (tripleKappa σ x y z) :=
  ⟨(r * σ r)⁻¹, inF0Units_inv (relNorm_mem_inF0Units hσ hr), tripleKappa_smul σ hs ht x y z⟩

/-- Evaluation of `tripleKappa` on `(u, v, b u + v + c w)` gives `b`. -/
@[simp]
theorem tripleKappa_vecU_vecV_vecOmegaPrime {F : Type*} [Field F] (σ : F →+* F) (b c : F) :
    tripleKappa σ (vecU F) (vecV F) (b • vecU F + vecV F + c • vecW F) = b := by
  simp [tripleKappa_def, hermitianForm_def]

/-- Evaluation of `tripleKappa` on `(u, v, a u + v)` gives `a`. -/
@[simp]
theorem tripleKappa_vecU_vecV_vecOmega0 {F : Type*} [Field F] (σ : F →+* F) (a : F) :
    tripleKappa σ (vecU F) (vecV F) (a • vecU F + vecV F) = a := by
  simp [tripleKappa_def, hermitianForm_def]

/-- Swapping the last two vectors conjugates `tripleKappa`:
`tripleKappa σ x z y = σ (tripleKappa σ x y z)`. -/
theorem tripleKappa_swap_yz {F : Type*} [Field F] {σ : F →+* F} (hσ : Function.Involutive σ)
    (x y z : Fin 3 → F) :
    tripleKappa σ x z y = σ (tripleKappa σ x y z) := by
  rw [tripleKappa_def, tripleKappa_def, map_div₀, map_mul, hermitianForm_symm hσ z y,
    hermitianForm_symm hσ z x, hermitianForm_symm hσ x y, mul_comm (hermitianForm σ x z)]

/-- Swapping the first two vectors (`B(x, y) ≠ 0`) transforms `tripleKappa` via
`tripleKappa σ y x z = (B(x, y) * B(y, x))⁻¹ * (tripleKappa σ x y z)⁻¹`. -/
theorem tripleKappa_swap_xy {F : Type*} [Field F] (σ : F →+* F) {x y z : Fin 3 → F}
    (hxy : hermitianForm σ x y ≠ 0) :
    tripleKappa σ y x z =
      (hermitianForm σ x y * hermitianForm σ y x)⁻¹ * (tripleKappa σ x y z)⁻¹ := by
  rw [tripleKappa_def, tripleKappa_def, inv_div]
  field_simp [hxy]

/-- Swapping the first and third vectors (`B(z, x) ≠ 0`) transforms `tripleKappa` via
`tripleKappa σ z y x = (B(z, x) * B(x, z))⁻¹ * (tripleKappa σ x y z)⁻¹`. -/
theorem tripleKappa_swap_xz {F : Type*} [Field F] (σ : F →+* F) {x y z : Fin 3 → F}
    (hzx : hermitianForm σ z x ≠ 0) :
    tripleKappa σ z y x =
      (hermitianForm σ z x * hermitianForm σ x z)⁻¹ * (tripleKappa σ x y z)⁻¹ := by
  rw [tripleKappa_def, tripleKappa_def, inv_div]
  field_simp [hzx]

/-- When `B(x, y) ≠ 0` and `σ` is involutive, `tripleKappa σ y x z` lies in the same
$F_0^\times$-coset as `(tripleKappa σ x y z)⁻¹`. -/
theorem sameF0Coset_tripleKappa_swap_xy {F : Type*} [Field F] {σ : F →+* F}
    (hσ : Function.Involutive σ) {x y z : Fin 3 → F} (hxy : hermitianForm σ x y ≠ 0) :
    sameF0Coset σ (tripleKappa σ y x z) (tripleKappa σ x y z)⁻¹ := by
  refine ⟨(hermitianForm σ x y * hermitianForm σ y x)⁻¹, ?_, tripleKappa_swap_xy σ hxy⟩
  rw [hermitianForm_swap hσ x y]
  exact inF0Units_inv (relNorm_mem_inF0Units hσ hxy)

/-- When `B(z, x) ≠ 0` and `σ` is involutive, `tripleKappa σ z y x` lies in the same
$F_0^\times$-coset as `(tripleKappa σ x y z)⁻¹`. -/
theorem sameF0Coset_tripleKappa_swap_xz {F : Type*} [Field F] {σ : F →+* F}
    (hσ : Function.Involutive σ) {x y z : Fin 3 → F} (hzx : hermitianForm σ z x ≠ 0) :
    sameF0Coset σ (tripleKappa σ z y x) (tripleKappa σ x y z)⁻¹ := by
  refine ⟨(hermitianForm σ z x * hermitianForm σ x z)⁻¹, ?_, tripleKappa_swap_xz σ hzx⟩
  rw [hermitianForm_swap hσ z x]
  exact inF0Units_inv (relNorm_mem_inF0Units hσ hzx)

section FiniteInvolutionKappa

variable {F : Type*} [Field F] [Finite F] {σ : F →+* F} [hσ : FiniteField.IsQuadraticInvolution σ]

/-- For three pairwise-distinct isotropic lines `[x], [y], [z]`, `tripleKappa σ x y z` is
nonzero. -/
theorem tripleKappa_ne_zero {x y z : Fin 3 → F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hx_iso : hermitianForm σ x x = 0) (hy_iso : hermitianForm σ y y = 0)
    (hz_iso : hermitianForm σ z z = 0)
    (hxy : lineMk hx hx_iso ≠ lineMk hy hy_iso)
    (hyz : lineMk hy hy_iso ≠ lineMk hz hz_iso)
    (hxz : lineMk hx hx_iso ≠ lineMk hz hz_iso) :
    tripleKappa σ x y z ≠ 0 := by
  have hBzy : hermitianForm σ z y ≠ 0 :=
    (hermitianForm_ne_zero_iff_lineMk_ne hz hy hz_iso hy_iso).mpr hyz.symm
  have hBzx : hermitianForm σ z x ≠ 0 :=
    (hermitianForm_ne_zero_iff_lineMk_ne hz hx hz_iso hx_iso).mpr hxz.symm
  have hBxy : hermitianForm σ x y ≠ 0 :=
    (hermitianForm_ne_zero_iff_lineMk_ne hx hy hx_iso hy_iso).mpr hxy
  exact div_ne_zero hBzy (mul_ne_zero hBzx hBxy)

private lemma exists_unitary_normalForm_of_pairwise_ne {x y z : Fin 3 → F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hx_iso : hermitianForm σ x x = 0) (hy_iso : hermitianForm σ y y = 0)
    (hz_iso : hermitianForm σ z z = 0)
    (hxy : lineMk hx hx_iso ≠ lineMk hy hy_iso)
    (hyz : lineMk hy hy_iso ≠ lineMk hz hz_iso)
    (hxz : lineMk hx hx_iso ≠ lineMk hz hz_iso) :
    ∃ (g : UnitaryGroup3 F σ) (d e : F) (hde : d + σ d + e * σ e = 0),
      g • lineMk hx hx_iso = ptU F σ ∧
        g • lineMk hy hy_iso = ptV F σ ∧
        g • lineMk hz hz_iso = ptOmegaPrime hde ∧
        ptOmegaPrime hde ∈ omega0 F σ ∪ omegaPrime F σ ∧
        sameF0Coset σ (tripleKappa σ x y z) d := by
  obtain ⟨g, hgx, hgy⟩ :=
    (MulAction.is_two_pretransitive_iff.mp
      (instIsMultiplyPretransitive_unitaryGroup3_isotropicCone F σ)) hxy (ptU_ne_ptV F σ)
  have hgz_ne_u : g • lineMk hz hz_iso ≠ ptU F σ :=
    fun h ↦ hxz (MulAction.injective g (hgx.trans h.symm))
  have hgz_ne_v : g • lineMk hz hz_iso ≠ ptV F σ :=
    fun h ↦ hyz (MulAction.injective g (hgy.trans h.symm))
  have hgz_mem : g • lineMk hz hz_iso ∈ omega0 F σ ∪ omegaPrime F σ := by
    rw [← compl_pair_eq_omega0_union_omegaPrime, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    exact ⟨hgz_ne_u, hgz_ne_v⟩
  have hd_exists : ∃ (d e : F) (hde : d + σ d + e * σ e = 0),
      g • lineMk hz hz_iso = ptOmegaPrime hde := by
    rcases hgz_mem with h0 | hprime
    · obtain ⟨d, hd0, hd, heq⟩ := mem_omega0_iff.mp h0
      refine ⟨d, 0, by simpa using hd, heq.trans ?_⟩
      rw [ptOmega0_def, ptOmegaPrime_def, lineMk_eq_lineMk_iff']
      exact ⟨1, by simp⟩
    · obtain ⟨d, e, _, hde, heq⟩ := mem_omegaPrime_iff.mp hprime
      exact ⟨d, e, hde, heq⟩
  obtain ⟨d, e, hde, hgz⟩ := hd_exists
  have hptU : ptU F σ = lineMk (vecU_ne_zero F) (hermitianForm_vecU_vecU σ) := rfl
  have hptV : ptV F σ = lineMk (vecV_ne_zero F) (hermitianForm_vecV_vecV σ) := rfl
  have hgx' := hgx; rw [hptU, smul_lineMk, lineMk_eq_lineMk_iff] at hgx'
  have hgy' := hgy; rw [hptV, smul_lineMk, lineMk_eq_lineMk_iff] at hgy'
  have hgz' := hgz; rw [ptOmegaPrime_def, smul_lineMk, lineMk_eq_lineMk_iff] at hgz'
  obtain ⟨ru, hru⟩ := hgx'
  obtain ⟨sv, hsv⟩ := hgy'
  obtain ⟨tw, htw⟩ := hgz'
  have hκ : tripleKappa σ x y z = ((ru : F) * σ (ru : F))⁻¹ * d := by
    rw [← tripleKappa_mulVec g x y z]
    have hux : g.1.1 *ᵥ x = (ru : F) • vecU F := by simpa [Units.smul_def] using hru.symm
    have hvy : g.1.1 *ᵥ y = (sv : F) • vecV F := by simpa [Units.smul_def] using hsv.symm
    have hwz : g.1.1 *ᵥ z = (tw : F) • (d • vecU F + vecV F + e • vecW F) := by
      simpa [Units.smul_def] using htw.symm
    rw [hux, hvy, hwz, tripleKappa_smul σ sv.ne_zero tw.ne_zero,
      tripleKappa_vecU_vecV_vecOmegaPrime]
  exact ⟨g, d, e, hde, hgx, hgy, hgz, hgz ▸ hgz_mem,
    ⟨((ru : F) * σ (ru : F))⁻¹,
      inF0Units_inv (relNorm_mem_inF0Units hσ.involutive ru.ne_zero), hκ⟩⟩

/-- Complete projective characterization of $R_4$ via `tripleKappa`: three isotropic lines
`([x], [y], [z])` belong to `unitaryRel T 4` if and only if they are pairwise distinct and
`tripleKappa σ x y z + σ (tripleKappa σ x y z) = 0`. -/
theorem mem_unitaryRel_four_iff_tripleKappa (T : UnitaryTransversal F σ) {x y z : Fin 3 → F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hx_iso : hermitianForm σ x x = 0) (hy_iso : hermitianForm σ y y = 0)
    (hz_iso : hermitianForm σ z z = 0) :
    (lineMk hx hx_iso, lineMk hy hy_iso, lineMk hz hz_iso) ∈ unitaryRel T 4 ↔
      lineMk hx hx_iso ≠ lineMk hy hy_iso ∧
        lineMk hy hy_iso ≠ lineMk hz hz_iso ∧
        lineMk hx hx_iso ≠ lineMk hz hz_iso ∧
        tripleKappa σ x y z + σ (tripleKappa σ x y z) = 0 := by
  have h4le : 4 ≤ (4 : Fin (qParam F σ + 4 + 1)).val := by rw [fin_val_four]
  constructor
  · intro hmem
    obtain ⟨hxy, hyz, hxz⟩ :=
      (isTripleAssociationScheme_unitaryRel T).pairwise_ne_of_four_le h4le hmem
    obtain ⟨g, d, e, hde, hgx, hgy, hgz, _, hcoset⟩ :=
      exists_unitary_normalForm_of_pairwise_ne hx hy hz hx_iso hy_iso hz_iso hxy hyz hxz
    have hmem' : (ptU F σ, ptV F σ, ptOmegaPrime hde) ∈ unitaryRel T 4 := by
      have hgmem := (smul_mem_unitaryRel_iff T g 4 _).mpr hmem
      rwa [smul_triple, hgx, hgy, hgz] at hgmem
    obtain ⟨a, ha0, ha, heq⟩ := mem_omega0_iff.mp ((ptU_ptV_mem_unitaryRel_four_iff T _).mp hmem')
    obtain ⟨rfl, _⟩ := (ptOmegaPrime_eq_ptOmega0_iff ha0 ha hde).mp heq
    have hnot : ¬ (tripleKappa σ x y z + σ (tripleKappa σ x y z) ≠ 0) :=
      fun hne ↦ ((add_map_ne_zero_iff_of_sameF0Coset hcoset).mp hne) ha
    exact ⟨hxy, hyz, hxz, not_not.mp hnot⟩
  · rintro ⟨hxy, hyz, hxz, htr⟩
    obtain ⟨g, d, e, hde, hgx, hgy, hgz, hmem_union, hcoset⟩ :=
      exists_unitary_normalForm_of_pairwise_ne hx hy hz hx_iso hy_iso hz_iso hxy hyz hxz
    have hd_tr : d + σ d = 0 := by
      by_contra hd_ne
      exact ((add_map_ne_zero_iff_of_sameF0Coset hcoset).mpr hd_ne) htr
    have homega0 : ptOmegaPrime hde ∈ omega0 F σ := by
      rcases hmem_union with h0 | hprime
      · exact h0
      · exact absurd ((ptOmegaPrime_mem_omegaPrime_iff hde).mp hprime) (not_not.mpr hd_tr)
    rw [← smul_mem_unitaryRel_iff T g, smul_triple, hgx, hgy, hgz,
      ptU_ptV_mem_unitaryRel_four_iff]
    exact homega0

/-- Complete projective characterization of $R_i$ (`5 ≤ i.val`) via `tripleKappa`: three isotropic
lines `([x], [y], [z])` belong to `unitaryRel T i` if and only if they are pairwise distinct and
`sameF0Coset σ (tripleKappa σ x y z) (T.b (toTransversalIdx hi))`. -/
theorem mem_unitaryRel_of_five_le_iff_tripleKappa (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) {x y z : Fin 3 → F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hx_iso : hermitianForm σ x x = 0) (hy_iso : hermitianForm σ y y = 0)
    (hz_iso : hermitianForm σ z z = 0) :
    (lineMk hx hx_iso, lineMk hy hy_iso, lineMk hz hz_iso) ∈ unitaryRel T i ↔
      lineMk hx hx_iso ≠ lineMk hy hy_iso ∧
        lineMk hy hy_iso ≠ lineMk hz hz_iso ∧
        lineMk hx hx_iso ≠ lineMk hz hz_iso ∧
        sameF0Coset σ (tripleKappa σ x y z) (T.b (toTransversalIdx hi)) := by
  have hi4 : 4 ≤ i.val := by omega
  constructor
  · intro hmem
    obtain ⟨hxy, hyz, hxz⟩ :=
      (isTripleAssociationScheme_unitaryRel T).pairwise_ne_of_four_le hi4 hmem
    obtain ⟨g, d, e, hde, hgx, hgy, hgz, _, hcoset⟩ :=
      exists_unitary_normalForm_of_pairwise_ne hx hy hz hx_iso hy_iso hz_iso hxy hyz hxz
    have hmem' : (ptU F σ, ptV F σ, ptOmegaPrime hde) ∈ unitaryRel T i := by
      have hgmem := (smul_mem_unitaryRel_iff T g i _).mpr hmem
      rwa [smul_triple, hgx, hgy, hgz] at hgmem
    have hd_coset := (ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hi hde).mp hmem'
    exact ⟨hxy, hyz, hxz, sameF0Coset_trans hcoset hd_coset⟩
  · rintro ⟨hxy, hyz, hxz, hcoset⟩
    obtain ⟨g, d, e, hde, hgx, hgy, hgz, _, hκd⟩ :=
      exists_unitary_normalForm_of_pairwise_ne hx hy hz hx_iso hy_iso hz_iso hxy hyz hxz
    rw [← smul_mem_unitaryRel_iff T g, smul_triple, hgx, hgy, hgz,
      ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hi]
    exact sameF0Coset_trans (sameF0Coset_symm hκd) hcoset

/-- Specialization of `mem_unitaryRel_of_five_le_iff_tripleKappa` to `idxOfFive t`. -/
theorem mem_unitaryRel_idxOfFive_iff_tripleKappa (T : UnitaryTransversal F σ)
    (t : Fin (qParam F σ)) {x y z : Fin 3 → F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hx_iso : hermitianForm σ x x = 0) (hy_iso : hermitianForm σ y y = 0)
    (hz_iso : hermitianForm σ z z = 0) :
    (lineMk hx hx_iso, lineMk hy hy_iso, lineMk hz hz_iso) ∈ unitaryRel T (idxOfFive t) ↔
      lineMk hx hx_iso ≠ lineMk hy hy_iso ∧
        lineMk hy hy_iso ≠ lineMk hz hz_iso ∧
        lineMk hx hx_iso ≠ lineMk hz hz_iso ∧
        sameF0Coset σ (tripleKappa σ x y z) (T.b t) := by
  rw [mem_unitaryRel_of_five_le_iff_tripleKappa T (five_le_idxOfFive t) hx hy hz
    hx_iso hy_iso hz_iso, toTransversalIdx_idxOfFive]

omit [Finite F] hσ in
private lemma inv_add_map_eq_zero_of_add_map_eq_zero {κ : F} (hκ : κ + σ κ = 0) :
    κ⁻¹ + σ κ⁻¹ = 0 := by
  by_cases h0 : κ = 0
  · simp [h0]
  · have hσκ : σ κ ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr h0
    rw [map_inv₀, inv_add_inv h0 hσκ, hκ, zero_div]

/-- Swapping the last two coordinates preserves `unitaryRel T 4`. -/
theorem swap_yz_mem_unitaryRel_four_iff (T : UnitaryTransversal F σ)
    (p q r : IsotropicCone F σ) :
    (p, r, q) ∈ unitaryRel T 4 ↔ (p, q, r) ∈ unitaryRel T 4 := by
  induction p using IsotropicCone.ind with | h x hx hx_iso =>
  induction q using IsotropicCone.ind with | h y hy hy_iso =>
  induction r using IsotropicCone.ind with | h z hz hz_iso =>
  rw [mem_unitaryRel_four_iff_tripleKappa T hx hz hy hx_iso hz_iso hy_iso,
    mem_unitaryRel_four_iff_tripleKappa T hx hy hz hx_iso hy_iso hz_iso,
    tripleKappa_swap_yz hσ.involutive, hσ.involutive, add_comm (σ _)]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, h2.symm, h1, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, h2.symm, h1, h4⟩⟩

/-- Swapping the first two coordinates preserves `unitaryRel T 4`. -/
theorem swap_xy_mem_unitaryRel_four_iff (T : UnitaryTransversal F σ)
    (p q r : IsotropicCone F σ) :
    (q, p, r) ∈ unitaryRel T 4 ↔ (p, q, r) ∈ unitaryRel T 4 := by
  have hforw : ∀ a b c : IsotropicCone F σ,
      (a, b, c) ∈ unitaryRel T 4 → (b, a, c) ∈ unitaryRel T 4 := by
    intro a b c habc
    induction a using IsotropicCone.ind with | h x hx hx_iso =>
    induction b using IsotropicCone.ind with | h y hy hy_iso =>
    induction c using IsotropicCone.ind with | h z hz hz_iso =>
    obtain ⟨hxy, hyz, hxz, htr⟩ :=
      (mem_unitaryRel_four_iff_tripleKappa T hx hy hz hx_iso hy_iso hz_iso).mp habc
    have hBxy : hermitianForm σ x y ≠ 0 :=
      (hermitianForm_ne_zero_iff_lineMk_ne hx hy hx_iso hy_iso).mpr hxy
    have hcoset := sameF0Coset_tripleKappa_swap_xy hσ.involutive (z := z) hBxy
    have htr_inv : (tripleKappa σ x y z)⁻¹ + σ (tripleKappa σ x y z)⁻¹ = 0 :=
      inv_add_map_eq_zero_of_add_map_eq_zero htr
    have htr_swap : tripleKappa σ y x z + σ (tripleKappa σ y x z) = 0 := by
      by_contra hne
      exact ((add_map_ne_zero_iff_of_sameF0Coset hcoset).mp hne) htr_inv
    exact (mem_unitaryRel_four_iff_tripleKappa T hy hx hz hy_iso hx_iso hz_iso).mpr
      ⟨hxy.symm, hxz, hyz, htr_swap⟩
  exact ⟨hforw q p r, hforw p q r⟩

/-- Swapping the first and third coordinates preserves `unitaryRel T 4`. -/
theorem swap_xz_mem_unitaryRel_four_iff (T : UnitaryTransversal F σ)
    (p q r : IsotropicCone F σ) :
    (r, q, p) ∈ unitaryRel T 4 ↔ (p, q, r) ∈ unitaryRel T 4 := by
  rw [swap_xy_mem_unitaryRel_four_iff, swap_yz_mem_unitaryRel_four_iff,
    swap_xy_mem_unitaryRel_four_iff]

/-- Every coordinate permutation `π : Equiv.Perm (Fin 3)` preserves membership in
`unitaryRel T 4`. -/
theorem permuteTriple_mem_unitaryRel_four_iff (T : UnitaryTransversal F σ)
    (π : Equiv.Perm (Fin 3)) (t : IsotropicCone F σ × IsotropicCone F σ × IsotropicCone F σ) :
    permuteTriple π t ∈ unitaryRel T 4 ↔ t ∈ unitaryRel T 4 := by
  rcases t with ⟨p, q, r⟩
  have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
  have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
  have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
  rw [permuteTriple_def]
  generalize h0 : π 0 = a0
  generalize h1 : π 1 = a1
  generalize h2 : π 2 = a2
  rw [h0, h1] at h01; rw [h1, h2] at h12; rw [h0, h2] at h02
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2
  all_goals try exact absurd rfl h01
  all_goals try exact absurd rfl h12
  all_goals try exact absurd rfl h02
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    tripleAt_zero, tripleAt_one, tripleAt_two]
  · exact swap_yz_mem_unitaryRel_four_iff T p q r
  · exact swap_xy_mem_unitaryRel_four_iff T p q r
  · exact (swap_yz_mem_unitaryRel_four_iff T q p r).trans
      (swap_xy_mem_unitaryRel_four_iff T p q r)
  · exact (swap_xy_mem_unitaryRel_four_iff T p r q).trans
      (swap_yz_mem_unitaryRel_four_iff T p q r)
  · exact swap_xz_mem_unitaryRel_four_iff T p q r

/-- Full $S_3$-symmetry of $R_4$: for every permutation `π : Equiv.Perm (Fin 3)`,
`permuteTriple π '' unitaryRel T 4 = unitaryRel T 4`. -/
theorem permuteTriple_image_unitaryRel_four (T : UnitaryTransversal F σ)
    (π : Equiv.Perm (Fin 3)) :
    permuteTriple π '' unitaryRel T 4 = unitaryRel T 4 := by
  ext t
  refine ⟨fun ⟨s, hs, hst⟩ ↦ hst ▸ (permuteTriple_mem_unitaryRel_four_iff T π s).mpr hs,
    fun ht ↦ ⟨permuteTriple π⁻¹ t,
      (permuteTriple_mem_unitaryRel_four_iff T π⁻¹ t).mpr ht, permuteTriple_apply_symm π t⟩⟩

omit [Finite F] hσ in
private lemma sameF0Coset_inv_of_sameF0Coset {u v : F} (h : sameF0Coset σ u v) :
    sameF0Coset σ u⁻¹ v⁻¹ := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inF0Units_inv hs, mul_inv s v⟩

omit [Finite F] hσ in
private lemma sameF0Coset_map_of_sameF0Coset {u v : F} (h : sameF0Coset σ u v) :
    sameF0Coset σ (σ u) (σ v) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨σ s, inF0Units_apply hs, map_mul σ s v⟩

private lemma permuteTriple_mem_unitaryRel_of_five_le_aux (T : UnitaryTransversal F σ)
    {i j : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val)
    {p q r : IsotropicCone F σ} (hmem : (p, q, r) ∈ unitaryRel T i)
    (π : Equiv.Perm (Fin 3)) {w : F}
    (hκ : ∀ (x y z : Fin 3 → F) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
      (hx_iso : hermitianForm σ x x = 0) (hy_iso : hermitianForm σ y y = 0)
      (hz_iso : hermitianForm σ z z = 0),
      lineMk hx hx_iso ≠ lineMk hy hy_iso → lineMk hy hy_iso ≠ lineMk hz hz_iso →
      lineMk hx hx_iso ≠ lineMk hz hz_iso →
      sameF0Coset σ (tripleKappa σ x y z) (T.b (toTransversalIdx hi)) →
      sameF0Coset σ
        (tripleKappa σ (![x, y, z] (π 0)) (![x, y, z] (π 1)) (![x, y, z] (π 2))) w) :
    permuteTriple π (p, q, r) ∈ unitaryRel T j ↔
      sameF0Coset σ w (T.b (toTransversalIdx hj)) := by
  induction p using IsotropicCone.ind with | h x hx hx_iso =>
  induction q using IsotropicCone.ind with | h y hy hy_iso =>
  induction r using IsotropicCone.ind with | h z hz hz_iso =>
  obtain ⟨hxy, hyz, hxz, hcoset⟩ :=
    (mem_unitaryRel_of_five_le_iff_tripleKappa T hi hx hy hz hx_iso hy_iso hz_iso).mp hmem
  let vecs : Fin 3 → Fin 3 → F := ![x, y, z]
  have hne : ∀ k : Fin 3, vecs k ≠ 0 := fun k ↦ by fin_cases k <;> assumption
  have hiso : ∀ k : Fin 3, hermitianForm σ (vecs k) (vecs k) = 0 := fun k ↦ by
    fin_cases k <;> assumption
  have hpt : ∀ k : Fin 3,
      tripleAt (lineMk hx hx_iso, lineMk hy hy_iso, lineMk hz hz_iso) k =
        lineMk (hne k) (hiso k) := fun k ↦ by
    fin_cases k
    · exact tripleAt_zero _
    · exact tripleAt_one _
    · exact tripleAt_two _
  have hdist : ∀ a b : Fin 3, a ≠ b →
      lineMk (hne a) (hiso a) ≠ lineMk (hne b) (hiso b) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    all_goals first | exact absurd rfl hab | exact hxy | exact hxy.symm | exact hyz |
      exact hyz.symm | exact hxz | exact hxz.symm
  have hperm : permuteTriple π (lineMk hx hx_iso, lineMk hy hy_iso, lineMk hz hz_iso) =
      (lineMk (hne (π 0)) (hiso (π 0)), lineMk (hne (π 1)) (hiso (π 1)),
        lineMk (hne (π 2)) (hiso (π 2))) := by
    rw [permuteTriple_def, hpt, hpt, hpt]
  have htot := hκ x y z hx hy hz hx_iso hy_iso hz_iso hxy hyz hxz hcoset
  rw [hperm, mem_unitaryRel_of_five_le_iff_tripleKappa T hj (hne (π 0)) (hne (π 1)) (hne (π 2))
    (hiso (π 0)) (hiso (π 1)) (hiso (π 2))]
  refine ⟨fun ⟨_, _, _, hcj⟩ ↦ sameF0Coset_trans (sameF0Coset_symm htot) hcj, fun hbj ↦
    ⟨hdist _ _ (π.injective.ne (by decide)), hdist _ _ (π.injective.ne (by decide)),
      hdist _ _ (π.injective.ne (by decide)), sameF0Coset_trans htot hbj⟩⟩

private lemma permuteTriple_swap_12 {Ω : Type*} (p q r : Ω) :
    permuteTriple (Equiv.swap (1 : Fin 3) 2) (p, q, r) = (p, r, q) := by
  rw [permuteTriple_def]
  have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  rw [h0, h1, h2, tripleAt_zero, tripleAt_one, tripleAt_two]

private lemma permuteTriple_swap_01 {Ω : Type*} (p q r : Ω) :
    permuteTriple (Equiv.swap (0 : Fin 3) 1) (p, q, r) = (q, p, r) := by
  rw [permuteTriple_def]
  have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  rw [h0, h1, h2, tripleAt_zero, tripleAt_one, tripleAt_two]

private lemma permuteTriple_swap_02 {Ω : Type*} (p q r : Ω) :
    permuteTriple (Equiv.swap (0 : Fin 3) 2) (p, q, r) = (r, q, p) := by
  rw [permuteTriple_def]
  have h0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have h2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  rw [h0, h1, h2, tripleAt_zero, tripleAt_one, tripleAt_two]

/-- Transposition `(1 2)` (`(p, q, r) ↦ (p, r, q)`) on `unitaryRel T i` (`5 ≤ i.val`): if
`(p, q, r) ∈ unitaryRel T i`, then `(p, r, q) ∈ unitaryRel T j` (`5 ≤ j.val`) iff
`sameF0Coset σ (σ (T.b (toTransversalIdx hi))) (T.b (toTransversalIdx hj))`. -/
theorem swap_yz_mem_unitaryRel_of_five_le_iff (T : UnitaryTransversal F σ)
    {i j : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val)
    {p q r : IsotropicCone F σ} (hmem : (p, q, r) ∈ unitaryRel T i) :
    (p, r, q) ∈ unitaryRel T j ↔
      sameF0Coset σ (σ (T.b (toTransversalIdx hi))) (T.b (toTransversalIdx hj)) := by
  rw [← permuteTriple_swap_12]
  exact permuteTriple_mem_unitaryRel_of_five_le_aux T hi hj hmem (Equiv.swap 1 2)
    (w := σ (T.b (toTransversalIdx hi))) fun x y z _ _ _ _ _ _ _ _ _ hcoset ↦ by
      have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
      have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
      have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
      rw [h0, h1, h2]
      change sameF0Coset σ (tripleKappa σ x z y) _
      rw [tripleKappa_swap_yz hσ.involutive]
      exact sameF0Coset_map_of_sameF0Coset hcoset

/-- Transposition `(0 1)` (`(p, q, r) ↦ (q, p, r)`) on `unitaryRel T i` (`5 ≤ i.val`): if
`(p, q, r) ∈ unitaryRel T i`, then `(q, p, r) ∈ unitaryRel T j` (`5 ≤ j.val`) iff
`sameF0Coset σ (T.b (toTransversalIdx hi))⁻¹ (T.b (toTransversalIdx hj))`. -/
theorem swap_xy_mem_unitaryRel_of_five_le_iff (T : UnitaryTransversal F σ)
    {i j : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val)
    {p q r : IsotropicCone F σ} (hmem : (p, q, r) ∈ unitaryRel T i) :
    (q, p, r) ∈ unitaryRel T j ↔
      sameF0Coset σ (T.b (toTransversalIdx hi))⁻¹ (T.b (toTransversalIdx hj)) := by
  rw [← permuteTriple_swap_01]
  exact permuteTriple_mem_unitaryRel_of_five_le_aux T hi hj hmem (Equiv.swap 0 1)
    (w := (T.b (toTransversalIdx hi))⁻¹) fun x y z hx hy _ hx_iso hy_iso _ hxy _ _ hcoset ↦ by
      have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
      have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
      have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      rw [h0, h1, h2]
      change sameF0Coset σ (tripleKappa σ y x z) _
      have hBxy : hermitianForm σ x y ≠ 0 :=
        (hermitianForm_ne_zero_iff_lineMk_ne hx hy hx_iso hy_iso).mpr hxy
      exact sameF0Coset_trans (sameF0Coset_tripleKappa_swap_xy hσ.involutive (z := z) hBxy)
        (sameF0Coset_inv_of_sameF0Coset hcoset)

/-- Transposition `(0 2)` (`(p, q, r) ↦ (r, q, p)`) on `unitaryRel T i` (`5 ≤ i.val`): if
`(p, q, r) ∈ unitaryRel T i`, then `(r, q, p) ∈ unitaryRel T j` (`5 ≤ j.val`) iff
`sameF0Coset σ (T.b (toTransversalIdx hi))⁻¹ (T.b (toTransversalIdx hj))`. -/
theorem swap_xz_mem_unitaryRel_of_five_le_iff (T : UnitaryTransversal F σ)
    {i j : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val)
    {p q r : IsotropicCone F σ} (hmem : (p, q, r) ∈ unitaryRel T i) :
    (r, q, p) ∈ unitaryRel T j ↔
      sameF0Coset σ (T.b (toTransversalIdx hi))⁻¹ (T.b (toTransversalIdx hj)) := by
  rw [← permuteTriple_swap_02]
  exact permuteTriple_mem_unitaryRel_of_five_le_aux T hi hj hmem (Equiv.swap 0 2)
    (w := (T.b (toTransversalIdx hi))⁻¹) fun x y z hx _ hz hx_iso _ hz_iso _ _ hxz hcoset ↦ by
      have h0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
      have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
      have h2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
      rw [h0, h1, h2]
      change sameF0Coset σ (tripleKappa σ z y x) _
      have hBzx : hermitianForm σ z x ≠ 0 :=
        (hermitianForm_ne_zero_iff_lineMk_ne hz hx hz_iso hx_iso).mpr hxz.symm
      exact sameF0Coset_trans (sameF0Coset_tripleKappa_swap_xz hσ.involutive (y := y) hBzx)
        (sameF0Coset_inv_of_sameF0Coset hcoset)

end FiniteInvolutionKappa

end TripleKappaAndPermutations

end Papers.arxiv_2511_01604
