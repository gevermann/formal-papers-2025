module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Heering, Vladislav Taranchuk,
   "Line-parallelisms of PG$(n, 2)$ from Preparata-like codes", arXiv:2508.19901,
   https://arxiv.org/abs/2508.19901. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.CrookedFunction
public import PaperLib.FieldTheory.Finite.GoldFunction
public import PaperLib.LinearAlgebra.Projectivization.Parallelism
public import Papers.arxiv_2508_19901.CrookedParallelism

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Characterization of Functions Inducing a Parallelism via $c_f$

This module formalizes the concluding characterization remarks in Section 6 of Philipp Heering and
Vladislav Taranchuk, *Line-parallelisms of $\mathrm{PG}(n, 2)$ from Preparata-like codes*
(`arXiv:2508.19901`):

1. **Total line coloring and constant-shift invariance (`rawCrookedLineColoring`,
   `crookedColoring_add_const`, `DefinesCrookedParallelism`,
   `definesCrookedParallelism_add_const_iff`)**: for any $f : F \to F$ over a finite field of
   characteristic $2$, $c_f$ descends to a total line coloring `rawCrookedLineColoring f` that is
   invariant under $f \mapsto f + c$. `DefinesCrookedParallelism f` asserts that every projective
   line of $\mathbb{P}(\mathbb{F}_2, F \times \mathbb{F}_2)$ receives a nonzero color and the
   nonzero color classes form a `Projectivization.IsLineParallelism`.
2. **Three-way characterization under $f(0) = 0$ and shift-invariant general form**: for
   $f : F \to F$ with $f(0) = 0$, `DefinesCrookedParallelism f` is equivalent to:
   - $f$ is an APN permutation with $f(x) \neq f(x + y) + f(y) + f(x + z) + f(z)$ for $x \neq 0$;
   - $f$ is an APN permutation with $f(x) \notin H_x + H_x$ for $x \neq 0$
     ($H_x = \mathrm{Im}(D_x f)$);
   - $|\{a, f(x) + a\} \cap H_x| = 1$ for all $x \neq 0$ and $a \in F$.
   Replacing $f(x)$ by $f(x) + f(0)$ yields the unconditional equivalences for all $f : F \to F$.
3. **Intended-domain sharpness counterexamples on $\mathbb{F}_8$**: explicit counterexamples on
   `GaloisField 2 3` showing that both $f(0) = 0$ (or the $f(0)$-shift) and $x \neq 0$ in the
   coset condition are necessary.

## Main declarations

* `rawCrookedLineColoring`, `crookedColoring_add_const`: total line coloring and shift invariance.
* `DefinesCrookedParallelism`, `definesCrookedParallelism_add_const_iff`,
  `definesCrookedParallelism_of_isCrooked`: parallelism-inducing predicate and crooked sufficiency.
* `definesCrookedParallelism_iff_apn_bijective_quad`,
  `definesCrookedParallelism_iff_apn_bijective_notMem_add`,
  `definesCrookedParallelism_iff_coset_inter_card_eq_one`: equivalences under $f(0) = 0$.
* `definesCrookedParallelism_iff_apn_bijective_shifted_quad`,
  `definesCrookedParallelism_iff_apn_bijective_shifted_notMem_add`,
  `definesCrookedParallelism_iff_shifted_coset_inter_card_eq_one`: unconditional shift-invariant
  equivalences for arbitrary $f : F \to F$.
* `shiftedGold_definesCrookedParallelism_and_mem_sumset_galoisField_three`,
  `goldFunction_coset_inter_card_zero_at_zero_galoisField_three`: $\mathbb{F}_8$ counterexamples.

## Source correspondence

* Section 6, line 807: `DefinesCrookedParallelism`,
  `definesCrookedParallelism_iff_apn_bijective_quad`,
  `definesCrookedParallelism_iff_apn_bijective_shifted_quad`.
* Section 6, lines 809–815, items (1)–(3):
  `definesCrookedParallelism_iff_apn_bijective_notMem_add`,
  `definesCrookedParallelism_iff_coset_inter_card_eq_one`,
  `definesCrookedParallelism_iff_apn_bijective_shifted_notMem_add`,
  `definesCrookedParallelism_iff_shifted_coset_inter_card_eq_one`.

## Formalization Notes

In Section 6 of `arXiv:2508.19901` (lines 807 and 812–815):
1. Since $c_{f + c} = c_f$ in characteristic $2$, `DefinesCrookedParallelism` is invariant under
   adding a constant, whereas $f(x) \notin H_x + H_x$ is not (`f(x) = x^3 + 1` on $\mathbb{F}_8$
   satisfies `DefinesCrookedParallelism f` with $f(1) = 0 \in H_1 + H_1$). Assuming $f(0) = 0$ or
   replacing $f(x)$ by $f(x) + f(0)$ restores the equivalence.
2. Item (3) on line 814 states $|F_{x, a} \cap H_x| = 1$ for all $x, a \in \mathbb{F}_{2^n}$
   without excluding $x = 0$; at $x = 0, a = 1$, $|F_{0, 1} \cap H_0| = 0$ even for $f(x) = x^3$
   on $\mathbb{F}_8$. Restricting to $x \neq 0$ (matching item (2)) restores the equivalence.
See `README.md#formalization-notes` for details.
-/

public section

namespace Papers.arxiv_2508_19901

open Projectivization
open scoped LinearAlgebra.Projectivization

section RawLineColoring

variable {F : Type*} [Field F] [CharP F 2]

private lemma two_eq_zero_char : (2 : F) = 0 := CharTwo.two_eq_zero

private lemma zmodTwo_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

/-- Adding a constant $c \in F$ to $f$ leaves `crookedColoring` unchanged in characteristic $2$,
since the four evaluations of $f$ cancel $c + c + c + c = 0$. -/
@[simp]
lemma crookedColoring_add_const (f : F → F) (c : F) (p q : F × ZMod 2) :
    crookedColoring (fun x ↦ f x + c) p q = crookedColoring f p q := by
  simp only [crookedColoring_def]; linear_combination (2 * c) * two_eq_zero_char (F := F)

private lemma diffMap_add_const (f : F → F) (c a x : F) :
    FiniteField.diffMap (fun y ↦ f y + c) a x = FiniteField.diffMap f a x := by
  simp only [FiniteField.diffMap_apply]; linear_combination c * two_eq_zero_char (F := F)

private lemma diffImage_add_const (f : F → F) (c a : F) :
    FiniteField.diffImage (fun y ↦ f y + c) a = FiniteField.diffImage f a := by
  simp only [FiniteField.diffImage_def, funext (diffMap_add_const f c a)]

private lemma isAPN_add_const_iff [Finite F] (f : F → F) (c : F) :
    FiniteField.IsAPN (fun y ↦ f y + c) ↔ FiniteField.IsAPN f := by
  simp only [FiniteField.isAPN_iff_forall_ne]
  have hcancel : ∀ a x : F, (f (x + a) + c) + (f x + c) = f (x + a) + f x := fun a x ↦ by
    linear_combination c * two_eq_zero_char (F := F)
  simp only [hcancel]

omit [CharP F 2] in
private lemma bijective_add_const_iff (f : F → F) (c : F) :
    Function.Bijective (fun y ↦ f y + c) ↔ Function.Bijective f := by
  refine ⟨fun h ↦ ⟨fun x y hxy ↦ h.1 (congrArg (· + c) hxy), fun y ↦ ?_⟩,
    fun h ↦ ⟨fun x y hxy ↦ h.1 (add_right_cancel hxy), fun y ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := h.2 (y + c); exact ⟨x, add_right_cancel hx⟩
  · obtain ⟨x, hx⟩ := h.2 (y - c); exact ⟨x, by dsimp; rw [hx, sub_add_cancel]⟩

variable [Module (ZMod 2) F]

omit [CharP F 2] in
/-- Total line coloring induced by an arbitrary function $f : F \to F$ on projective lines of
$\mathbb{P}(\mathbb{F}_2, F \times \mathbb{F}_2)$, sending a line $L$ to $c_f(p, q) \in F$ for
any $\mathbb{F}_2$-basis $(p, q)$ of $L$. -/
@[expose]
noncomputable def rawCrookedLineColoring (f : F → F)
    (L : Projectivization.Line (ZMod 2) (F × ZMod 2)) : F :=
  have : Module.Finite (ZMod 2) L.1.submodule := Module.finite_of_finrank_eq_succ L.isLine'
  let b : Module.Basis (Fin 2) (ZMod 2) L.1.submodule :=
    Module.finBasisOfFinrankEq (ZMod 2) L.1.submodule L.isLine'
  crookedColoring f (b 0 : F × ZMod 2) (b 1 : F × ZMod 2)

omit [CharP F 2] in
/-- Definitional unfolding of `rawCrookedLineColoring`. -/
lemma rawCrookedLineColoring_def (f : F → F)
    (L : Projectivization.Line (ZMod 2) (F × ZMod 2)) :
    rawCrookedLineColoring f L =
      have : Module.Finite (ZMod 2) L.1.submodule := Module.finite_of_finrank_eq_succ L.isLine'
      let b : Module.Basis (Fin 2) (ZMod 2) L.1.submodule :=
        Module.finBasisOfFinrankEq (ZMod 2) L.1.submodule L.isLine'
      crookedColoring f (b 0 : F × ZMod 2) (b 1 : F × ZMod 2) :=
  rfl

/-- Evaluation of `rawCrookedLineColoring` on any pair of distinct nonzero vectors on $L$. -/
lemma rawCrookedLineColoring_of_mem (f : F → F)
    {L : Projectivization.Line (ZMod 2) (F × ZMod 2)}
    {p q : F × ZMod 2} {hp : p ≠ 0} {hq : q ≠ 0}
    (hpL : Projectivization.mk (ZMod 2) p hp ∈ L)
    (hqL : Projectivization.mk (ZMod 2) q hq ∈ L) (hpq : p ≠ q) :
    rawCrookedLineColoring f L = crookedColoring f p q := by
  rw [rawCrookedLineColoring_def]
  have : Module.Finite (ZMod 2) L.1.submodule := Module.finite_of_finrank_eq_succ L.isLine'
  let b : Module.Basis (Fin 2) (ZMod 2) L.1.submodule :=
    Module.finBasisOfFinrankEq (ZMod 2) L.1.submodule L.isLine'
  have hp₀ : (b 0 : F × ZMod 2) ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 0)
  have hq₀ : (b 1 : F × ZMod 2) ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 1)
  have hp₀q₀ : (b 0 : F × ZMod 2) ≠ (b 1 : F × ZMod 2) :=
    Subtype.coe_injective.ne (b.injective.ne (by decide))
  exact crookedColoring_eq_of_mem_line ((Subspace.mem_submodule_iff L.1 hp₀).mp (b 0).2)
    ((Subspace.mem_submodule_iff L.1 hq₀).mp (b 1).2) hpL hqL hp₀q₀ hpq

/-- Evaluation of `rawCrookedLineColoring` on `lineOfPoints hpq`. -/
@[simp]
lemma rawCrookedLineColoring_lineOfPoints (f : F → F)
    {p q : F × ZMod 2} {hp : p ≠ 0} {hq : q ≠ 0}
    (hpq : Projectivization.mk (ZMod 2) p hp ≠ Projectivization.mk (ZMod 2) q hq) :
    rawCrookedLineColoring f (lineOfPoints hpq) = crookedColoring f p q :=
  rawCrookedLineColoring_of_mem f (mem_lineOfPoints_left hpq) (mem_lineOfPoints_right hpq)
    fun heq ↦ hpq ((zmodTwo_mk_eq_mk_iff p q hp hq).mpr heq)

/-- Adding a constant $c \in F$ to $f$ leaves `rawCrookedLineColoring` unchanged. -/
@[simp]
lemma rawCrookedLineColoring_add_const (f : F → F) (c : F)
    (L : Projectivization.Line (ZMod 2) (F × ZMod 2)) :
    rawCrookedLineColoring (fun x ↦ f x + c) L = rawCrookedLineColoring f L := by
  simp only [rawCrookedLineColoring_def, crookedColoring_add_const]

omit [CharP F 2] in
/-- Predicate asserting that $f : F \to F$ defines a line-parallelism of
$\mathbb{P}(\mathbb{F}_2, F \times \mathbb{F}_2)$ via `rawCrookedLineColoring`: every projective
line receives a nonzero color in $F \setminus \{0\}$, and the nonzero color classes form a
`Projectivization.IsLineParallelism`. -/
@[expose]
def DefinesCrookedParallelism (f : F → F) : Prop :=
  (∀ L : Projectivization.Line (ZMod 2) (F × ZMod 2), rawCrookedLineColoring f L ≠ 0) ∧
    IsLineParallelism (Set.range fun c : { c : F // c ≠ 0 } ↦
      { L : Projectivization.Subspace (ZMod 2) (F × ZMod 2) |
        ∃ hL : IsLine L, rawCrookedLineColoring f ⟨L, hL⟩ = c.1 })

omit [CharP F 2] in
/-- Definitional characterization of `DefinesCrookedParallelism`. -/
theorem definesCrookedParallelism_def (f : F → F) :
    DefinesCrookedParallelism f ↔
      (∀ L : Projectivization.Line (ZMod 2) (F × ZMod 2), rawCrookedLineColoring f L ≠ 0) ∧
        IsLineParallelism (Set.range fun c : { c : F // c ≠ 0 } ↦
          { L : Projectivization.Subspace (ZMod 2) (F × ZMod 2) |
            ∃ hL : IsLine L, rawCrookedLineColoring f ⟨L, hL⟩ = c.1 }) :=
  Iff.rfl

/-- Constant-shift invariance: $f + c$ defines a crooked line-parallelism if and only if $f$
does. -/
@[simp]
theorem definesCrookedParallelism_add_const_iff (f : F → F) (c : F) :
    DefinesCrookedParallelism (fun x ↦ f x + c) ↔ DefinesCrookedParallelism f := by
  simp only [definesCrookedParallelism_def, rawCrookedLineColoring_add_const]

end RawLineColoring

section Characterization

variable {F : Type*} [Field F] [CharP F 2] [Module (ZMod 2) F] [Finite F]

omit [CharP F 2] in
private lemma natCard_nonzero_eq_qBinom :
    Nat.card { c : F // c ≠ 0 } = qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) F) 1 := by
  classical
  let n := Module.finrank (ZMod 2) F
  let _ : Fintype F := Fintype.ofFinite F
  let e : F ≃ Option { c : F // c ≠ 0 } :=
    { toFun := fun x ↦ if h : x = 0 then none else some ⟨x, h⟩
      invFun := fun o ↦ match o with | none => 0 | some c => c.1
      left_inv := fun x ↦ by by_cases h : x = 0 <;> simp [h]
      right_inv := fun o ↦ by cases o with | none => simp | some c => simp [c.2] }
  have hcardF : Nat.card F = 2 ^ n := by
    have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hcard_opt : Nat.card (Option { c : F // c ≠ 0 }) = Nat.card { c : F // c ≠ 0 } + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  have hq : qBinom (Nat.card (ZMod 2)) n 1 = 2 ^ n - 1 := by
    rw [qBinom_one_right, Nat.card_zmod]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have := Nat.one_le_pow k 2 (by decide); omega
  rw [Nat.card_congr e, hcard_opt] at hcardF; rw [hq]; omega

omit [CharP F 2] in
private lemma definesCrookedParallelism_iff_lineColoring (f : F → F) :
    DefinesCrookedParallelism f ↔
      (∀ L : Projectivization.Line (ZMod 2) (F × ZMod 2), rawCrookedLineColoring f L ≠ 0) ∧
        ∀ L₁ L₂ : Projectivization.Line (ZMod 2) (F × ZMod 2), L₁ ≠ L₂ →
          (∃ p : ℙ (ZMod 2) (F × ZMod 2), p ∈ L₁.1 ∧ p ∈ L₂.1) →
          rawCrookedLineColoring f L₁ ≠ rawCrookedLineColoring f L₂ := by
  refine ⟨fun ⟨h0, hP⟩ ↦ ⟨h0, fun L₁ L₂ hne ⟨p, hp₁, hp₂⟩ heq ↦ ?_⟩, fun ⟨h0, hdist⟩ ↦ ⟨h0, ?_⟩⟩
  · let a : { c : F // c ≠ 0 } := ⟨rawCrookedLineColoring f L₁, h0 L₁⟩
    have hS : IsLineSpread { L | ∃ hL : IsLine L, rawCrookedLineColoring f ⟨L, hL⟩ = a.1 } :=
      hP.isLineSpread ⟨a, rfl⟩
    have hL_eq : L₁.1 = L₂.1 :=
      (hS.existsUnique_mem p).unique ⟨⟨L₁.2, rfl⟩, hp₁⟩ ⟨⟨L₂.2, heq.symm⟩, hp₂⟩
    apply hne; ext1; exact hL_eq
  · let n := Module.finrank (ZMod 2) F
    have hn : Module.finrank (ZMod 2) (F × ZMod 2) = n + 1 := by
      rw [Module.finrank_prod, Module.finrank_self (ZMod 2)]
    have hn1 : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
    let c : Projectivization.Line (ZMod 2) (F × ZMod 2) → { c : F // c ≠ 0 } :=
      fun L ↦ ⟨rawCrookedLineColoring f L, h0 L⟩
    have hc : ∀ L₁ L₂ : Projectivization.Line (ZMod 2) (F × ZMod 2), L₁ ≠ L₂ →
        (∃ p : ℙ (ZMod 2) (F × ZMod 2), p ∈ L₁.1 ∧ p ∈ L₂.1) → c L₁ ≠ c L₂ :=
      fun L₁ L₂ hne hint heq ↦ hdist L₁ L₂ hne hint (congrArg Subtype.val heq)
    have hpar := (isLineParallelism_of_lineColoring hn hn1 natCard_nonzero_eq_qBinom c hc).1
    have hrange : (Set.range fun a : { c : F // c ≠ 0 } ↦
        { L : Projectivization.Subspace (ZMod 2) (F × ZMod 2) |
          ∃ hL : IsLine L, c ⟨L, hL⟩ = a }) =
        (Set.range fun a : { c : F // c ≠ 0 } ↦
          { L : Projectivization.Subspace (ZMod 2) (F × ZMod 2) |
            ∃ hL : IsLine L, rawCrookedLineColoring f ⟨L, hL⟩ = a.1 }) := by
      congr 1; ext a L; simp only [Set.mem_ofPred_eq, c, Subtype.ext_iff]
    rwa [hrange] at hpar

omit [Module (ZMod 2) F] in
private lemma crookedColoring_ne_zero_of_apn_injective {f : F → F} (hf0 : f 0 = 0)
    (hapn : FiniteField.IsAPN f) (hinj : Function.Injective f) {p q : F × ZMod 2}
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q) : crookedColoring f p q ≠ 0 := by
  intro h; rcases p with ⟨x, x₁⟩; rcases q with ⟨y, y₁⟩
  rcases zmodTwo_eq_zero_or_one x₁ with rfl | rfl <;>
    rcases zmodTwo_eq_zero_or_one y₁ with rfl | rfl
  · rw [crookedColoring_zero_zero hf0, FiniteField.crookedBilin_apply] at h
    have hx : x ≠ 0 := fun hx0 ↦ hp (Prod.ext hx0 rfl)
    have hy : y ≠ 0 := fun hy0 ↦ hq (Prod.ext hy0 rfl)
    have hxy : x ≠ y := fun hxy0 ↦ hpq (Prod.ext hxy0 rfl)
    have hdiff : f (x + y) + f x = f (0 + y) + f 0 := by
      rw [zero_add, hf0, add_zero]; linear_combination h - f y * two_eq_zero_char (F := F)
    rcases (FiniteField.isAPN_iff_forall_ne f).mp hapn y hy x 0 hdiff with hx0 | hxy'
    · exact hx hx0.symm
    · exact hxy (CharTwo.add_eq_zero.mp (by simpa using hxy'.symm))
  · rw [crookedColoring_zero_one] at h
    exact hp (Prod.ext (by simpa using congrArg (· - y) (hinj (CharTwo.add_eq_zero.mp h))) rfl)
  · rw [crookedColoring_one_zero] at h
    exact hq (Prod.ext (by simpa using congrArg (· - x) (hinj (CharTwo.add_eq_zero.mp h))) rfl)
  · rw [crookedColoring_one_one] at h
    exact hpq (Prod.ext (hinj (CharTwo.add_eq_zero.mp h)) rfl)

private lemma ne_of_rawCrookedLineColoring_eq_of_quad {f : F → F} (hf0 : f 0 = 0)
    (hapn : FiniteField.IsAPN f) (hinj : Function.Injective f)
    (hquad : ∀ x : F, x ≠ 0 → ∀ y z : F, f x ≠ f (x + y) + f y + f (x + z) + f z)
    {L₁ L₂ : Projectivization.Line (ZMod 2) (F × ZMod 2)} (hne : L₁ ≠ L₂)
    (hint : ∃ p : ℙ (ZMod 2) (F × ZMod 2), p ∈ L₁.1 ∧ p ∈ L₂.1) :
    rawCrookedLineColoring f L₁ ≠ rawCrookedLineColoring f L₂ := by
  intro heq_val; obtain ⟨r, hr1, hr2⟩ := hint
  have hline_pt : ∀ L : Projectivization.Line (ZMod 2) (F × ZMod 2),
      ∃ q : F × ZMod 2, ∃ hq : q ≠ 0,
        Projectivization.mk (ZMod 2) q hq ∈ L ∧ r.rep ≠ q := fun L ↦ by
    have : Module.Finite (ZMod 2) L.1.submodule := Module.finite_of_finrank_eq_succ L.isLine'
    let b : Module.Basis (Fin 2) (ZMod 2) L.1.submodule :=
      Module.finBasisOfFinrankEq (ZMod 2) L.1.submodule L.isLine'
    have hu : (b 0 : F × ZMod 2) ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 0)
    have hv : (b 1 : F × ZMod 2) ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 1)
    have huv : (b 0 : F × ZMod 2) ≠ (b 1 : F × ZMod 2) :=
      Subtype.coe_injective.ne (b.injective.ne (by decide))
    by_cases hru : r.rep = (b 0 : F × ZMod 2)
    · exact ⟨b 1, hv, (Subspace.mem_submodule_iff L.1 hv).mp (b 1).2, hru.symm ▸ huv⟩
    · exact ⟨b 0, hu, (Subspace.mem_submodule_iff L.1 hu).mp (b 0).2, hru⟩
  obtain ⟨p₁, hp₁, hp₁L, hrp₁⟩ := hline_pt L₁
  obtain ⟨p₂, hp₂, hp₂L, hrp₂⟩ := hline_pt L₂
  have hmk_r : Projectivization.mk (ZMod 2) r.rep r.rep_ne_zero = r := mk_rep r
  have hr1' : Projectivization.mk (ZMod 2) r.rep r.rep_ne_zero ∈ L₁ := by rwa [hmk_r]
  have hr2' : Projectivization.mk (ZMod 2) r.rep r.rep_ne_zero ∈ L₂ := by rwa [hmk_r]
  have hce : crookedColoring f r.rep p₁ = crookedColoring f r.rep p₂ :=
    (rawCrookedLineColoring_of_mem f hr1' hp₁L hrp₁).symm.trans
      (heq_val.trans (rawCrookedLineColoring_of_mem f hr2' hp₂L hrp₂))
  have hp1_not_L2 : Projectivization.mk (ZMod 2) p₁ hp₁ ∉ L₂ := fun hp1_L2 ↦ by
    have hmk1 := mt (zmodTwo_mk_eq_mk_iff r.rep p₁ r.rep_ne_zero hp₁).mp hrp₁
    exact hne ((lineOfPoints_unique hmk1 hr1' hp₁L).trans
      (lineOfPoints_unique hmk1 hr2' hp1_L2).symm)
  rcases hr_eq : r.rep with ⟨x, x₁⟩; rcases p₁ with ⟨y, y₁⟩; rcases p₂ with ⟨z, z₁⟩
  have hrx0 : (x, x₁) ≠ 0 := hr_eq ▸ r.rep_ne_zero
  have hrp₁' : (x, x₁) ≠ (y, y₁) := hr_eq ▸ hrp₁
  have hrp₂' : (x, x₁) ≠ (z, z₁) := hr_eq ▸ hrp₂
  have hmk_r' : Projectivization.mk (ZMod 2) (x, x₁) hrx0 = r := by
    have : Projectivization.mk (ZMod 2) (x, x₁) hrx0 =
        Projectivization.mk (ZMod 2) r.rep r.rep_ne_zero := by congr 1; exact hr_eq.symm
    exact this.trans hmk_r
  have hce' : crookedColoring f (x, x₁) (y, y₁) = crookedColoring f (x, x₁) (z, z₁) := by
    simpa [hr_eq] using hce
  have hline_L2 : ∀ u hu, Projectivization.mk (ZMod 2) u hu ∈ L₂ ↔
      u = (x, x₁) ∨ u = (z, z₁) ∨ u = (x, x₁) + (z, z₁) := fun u hu ↦ by
    have hmk2 := mt (zmodTwo_mk_eq_mk_iff _ _ hrx0 hp₂).mp hrp₂'
    have hr2'' : Projectivization.mk (ZMod 2) (x, x₁) hrx0 ∈ L₂ := by rwa [hmk_r']
    rw [lineOfPoints_unique hmk2 hr2'' hp₂L, ← mem_coe_line,
      zmodTwo_mem_lineOfPoints_iff hrx0 hp₂ hu hmk2]
  have hy_not : (y, y₁) ≠ (z, z₁) ∧ (y, y₁) ≠ (x, x₁) + (z, z₁) :=
    ⟨fun h ↦ hp1_not_L2 ((hline_L2 _ hp₁).mpr (Or.inr (Or.inl h))),
      fun h ↦ hp1_not_L2 ((hline_L2 _ hp₁).mpr (Or.inr (Or.inr h)))⟩
  rcases zmodTwo_eq_zero_or_one x₁ with rfl | rfl
  · have hx0 : x ≠ 0 := fun hx ↦ hrx0 (Prod.ext hx rfl)
    rcases zmodTwo_eq_zero_or_one y₁ with rfl | rfl <;>
      rcases zmodTwo_eq_zero_or_one z₁ with rfl | rfl
    · rw [crookedColoring_zero_zero hf0, crookedColoring_zero_zero hf0,
        FiniteField.crookedBilin_apply, FiniteField.crookedBilin_apply] at hce'
      have hdiff : f (y + x) + f y = f (z + x) + f z := by
        rw [add_comm y x, add_comm z x]; linear_combination hce'
      rcases (FiniteField.isAPN_iff_forall_ne f).mp hapn x hx0 z y hdiff.symm with hyz | hyxz
      · exact hy_not.1 (Prod.ext hyz rfl)
      · exact hy_not.2 (Prod.ext (hyxz.trans (add_comm z x)) rfl)
    · rw [crookedColoring_zero_zero hf0, crookedColoring_zero_one,
        FiniteField.crookedBilin_apply] at hce'
      apply hquad x hx0 y z
      linear_combination hce' - (f y + f (x + y)) * two_eq_zero_char (F := F)
    · rw [crookedColoring_zero_one, crookedColoring_zero_zero hf0,
        FiniteField.crookedBilin_apply] at hce'
      apply hquad x hx0 y z
      linear_combination -hce' - (f z + f (x + z)) * two_eq_zero_char (F := F)
    · rw [crookedColoring_zero_one, crookedColoring_zero_one] at hce'
      rcases (FiniteField.isAPN_iff_forall_ne f).mp hapn x hx0 z y
          (by rw [add_comm z x, add_comm y x]; exact hce'.symm) with hyz | hyxz
      · exact hy_not.1 (Prod.ext hyz rfl)
      · exact hy_not.2 (Prod.ext (hyxz.trans (add_comm z x)) (by simp))
  · have hr1'' : Projectivization.mk (ZMod 2) (x, 1) hrx0 ∈ L₁ := by rwa [hmk_r']
    have hr2'' : Projectivization.mk (ZMod 2) (x, 1) hrx0 ∈ L₂ := by rwa [hmk_r']
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h0ne1 : (0 : ZMod 2) ≠ 1 := by decide
    have hpair : ∀ (L : Projectivization.Line (ZMod 2) (F × ZMod 2))
        (hrL : Projectivization.mk (ZMod 2) (x, 1) hrx0 ∈ L) (w : F) (w₁ : ZMod 2)
        (hw : (w, w₁) ≠ 0) (hwL : Projectivization.mk (ZMod 2) (w, w₁) hw ∈ L)
        (hrw : (x, (1 : ZMod 2)) ≠ (w, w₁)),
        ∃ y' : F, ∃ hy' : (y', (0 : ZMod 2)) ≠ 0,
          Projectivization.mk (ZMod 2) (y', 0) hy' ∈ L ∧
          rawCrookedLineColoring f L = f (x + y') + f x := by
      intro L hrL w w₁ hw hwL hrw
      rcases zmodTwo_eq_zero_or_one w₁ with rfl | rfl
      · exact ⟨w, hw, hwL, by
          rw [rawCrookedLineColoring_of_mem f hrL hwL hrw, crookedColoring_one_zero]⟩
      · have hxw0 : (x + w, (0 : ZMod 2)) ≠ 0 := fun h ↦
          hrw (Prod.ext (CharTwo.add_eq_zero.mp (congrArg Prod.fst h)) rfl)
        have hsum_mem : Projectivization.mk (ZMod 2) (x + w, 0) hxw0 ∈ L := by
          have hmkw := mt (zmodTwo_mk_eq_mk_iff _ _ hrx0 hw).mp hrw
          rw [lineOfPoints_unique hmkw hrL hwL, ← mem_coe_line,
            zmodTwo_mem_lineOfPoints_iff hrx0 hw hxw0 hmkw]
          exact Or.inr (Or.inr (Prod.ext rfl h11.symm))
        refine ⟨x + w, hxw0, hsum_mem, ?_⟩
        rw [rawCrookedLineColoring_of_mem f hrL hsum_mem
          (fun h ↦ h0ne1 (congrArg Prod.snd h).symm), crookedColoring_one_zero]
    obtain ⟨y', hy'0, hy'L1, hcy'⟩ := hpair L₁ hr1'' y y₁ hp₁ hp₁L hrp₁'
    obtain ⟨z', hz'0, hz'L2, hcz'⟩ := hpair L₂ hr2'' z z₁ hp₂ hp₂L hrp₂'
    have hy'z' : y' = z' :=
      add_left_cancel (hinj (add_right_cancel (hcy'.symm.trans (heq_val.trans hcz'))))
    subst hy'z'
    have hmk1 : Projectivization.mk (ZMod 2) (x, (1 : ZMod 2)) hrx0 ≠
        Projectivization.mk (ZMod 2) (y', (0 : ZMod 2)) hy'0 := fun h ↦
      one_ne_zero (congrArg Prod.snd ((zmodTwo_mk_eq_mk_iff _ _ _ _).mp h))
    have hz'_eq : Projectivization.mk (ZMod 2) (y', 0) hz'0 =
        Projectivization.mk (ZMod 2) (y', 0) hy'0 := rfl
    exact hne ((lineOfPoints_unique hmk1 hr1'' hy'L1).trans
      (lineOfPoints_unique hmk1 hr2'' (hz'_eq ▸ hz'L2)).symm)

/-- **Four-point characterization under $f(0) = 0$**: for $f : F \to F$ with $f(0) = 0$ over a
finite field $F$ of characteristic $2$, $f$ defines a line-parallelism via `crookedColoring` if
and only if $f$ is an APN permutation satisfying
$f(x) \neq f(x + y) + f(y) + f(x + z) + f(z)$ for all $x \neq 0$ and all $y, z \in F$. -/
theorem definesCrookedParallelism_iff_apn_bijective_quad {f : F → F} (hf0 : f 0 = 0) :
    DefinesCrookedParallelism f ↔
      FiniteField.IsAPN f ∧ Function.Bijective f ∧
        ∀ x : F, x ≠ 0 → ∀ y z : F, f x ≠ f (x + y) + f y + f (x + z) + f z := by
  rw [definesCrookedParallelism_iff_lineColoring]
  refine ⟨fun ⟨h0, hdist⟩ ↦ ?_, fun ⟨hapn, hbij, hquad⟩ ↦ ⟨fun L ↦ ?_, fun L₁ L₂ hne hint ↦ ?_⟩⟩
  · have hinj : Function.Injective f := by
      intro u v huv; by_contra huv_ne
      have hp : (u, (1 : ZMod 2)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.snd h)
      have hq : (v, (1 : ZMod 2)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.snd h)
      have hpq := mt (zmodTwo_mk_eq_mk_iff _ _ hp hq).mp (fun h ↦ huv_ne (congrArg Prod.fst h))
      apply h0 (lineOfPoints hpq)
      rw [rawCrookedLineColoring_lineOfPoints, crookedColoring_one_one, huv,
        CharTwo.add_self_eq_zero]
    have hapn : FiniteField.IsAPN f := by
      rw [FiniteField.isAPN_iff_forall_ne]
      intro a ha y z hdiff; by_contra! hne
      have hr : (a, (0 : ZMod 2)) ≠ 0 := fun h ↦ ha (congrArg Prod.fst h)
      have hp₁ : (y, (1 : ZMod 2)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.snd h)
      have hp₂ : (z, (1 : ZMod 2)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.snd h)
      have hrp₁ : Projectivization.mk (ZMod 2) (a, 0) hr ≠
          Projectivization.mk (ZMod 2) (y, 1) hp₁ := fun h ↦
        zero_ne_one (congrArg Prod.snd ((zmodTwo_mk_eq_mk_iff _ _ hr hp₁).mp h))
      have hrp₂ : Projectivization.mk (ZMod 2) (a, 0) hr ≠
          Projectivization.mk (ZMod 2) (z, 1) hp₂ := fun h ↦
        zero_ne_one (congrArg Prod.snd ((zmodTwo_mk_eq_mk_iff _ _ hr hp₂).mp h))
      have hL_ne : lineOfPoints hrp₁ ≠ lineOfPoints hrp₂ := fun hL_eq ↦ by
        have hz_mem : Projectivization.mk (ZMod 2) (z, 1) hp₂ ∈ lineOfPoints hrp₁ := by
          rw [hL_eq]; exact mem_lineOfPoints_right hrp₂
        rcases (zmodTwo_mem_lineOfPoints_iff hr hp₁ hp₂ hrp₁).mp hz_mem with h1 | h2 | h3
        · exact one_ne_zero (congrArg Prod.snd h1)
        · exact hne.1 (congrArg Prod.fst h2)
        · exact hne.2 ((congrArg Prod.fst h3).trans (add_comm a y))
      apply hdist (lineOfPoints hrp₁) (lineOfPoints hrp₂) hL_ne
        ⟨Projectivization.mk (ZMod 2) (a, 0) hr, mem_lineOfPoints_left hrp₁,
          mem_lineOfPoints_left hrp₂⟩
      rw [rawCrookedLineColoring_lineOfPoints, rawCrookedLineColoring_lineOfPoints,
        crookedColoring_zero_one, crookedColoring_zero_one, add_comm a y, add_comm a z]
      exact hdiff
    have hquad : ∀ x : F, x ≠ 0 → ∀ y z : F, f x ≠ f (x + y) + f y + f (x + z) + f z := by
      intro x hx y z heq
      have hy0 : y ≠ 0 := fun hy_eq ↦ by
        rw [hy_eq, add_zero, hf0, add_zero] at heq
        have hfz : f (x + z) + f z = 0 := by linear_combination -heq
        exact hx (by simpa using congrArg (· - z) (hinj (CharTwo.add_eq_zero.mp hfz)))
      have hyx : y ≠ x := fun hy_eq ↦ by
        rw [hy_eq, CharTwo.add_self_eq_zero, hf0, zero_add] at heq
        have hfz : f (x + z) + f z = 0 := by linear_combination -heq
        exact hx (by simpa using congrArg (· - z) (hinj (CharTwo.add_eq_zero.mp hfz)))
      have hr : (x, (0 : ZMod 2)) ≠ 0 := fun h ↦ hx (congrArg Prod.fst h)
      have hp₁ : (y, (0 : ZMod 2)) ≠ 0 := fun h ↦ hy0 (congrArg Prod.fst h)
      have hp₂ : (z, (1 : ZMod 2)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.snd h)
      have hrp₁ :=
        mt (zmodTwo_mk_eq_mk_iff _ _ hr hp₁).mp (fun h ↦ hyx (congrArg Prod.fst h).symm)
      have hrp₂ : Projectivization.mk (ZMod 2) (x, 0) hr ≠
          Projectivization.mk (ZMod 2) (z, 1) hp₂ := fun h ↦
        zero_ne_one (congrArg Prod.snd ((zmodTwo_mk_eq_mk_iff _ _ hr hp₂).mp h))
      have hL_ne : lineOfPoints hrp₁ ≠ lineOfPoints hrp₂ := fun hL_eq ↦ by
        have hz_mem : Projectivization.mk (ZMod 2) (z, 1) hp₂ ∈ lineOfPoints hrp₁ := by
          rw [hL_eq]; exact mem_lineOfPoints_right hrp₂
        rcases (zmodTwo_mem_lineOfPoints_iff hr hp₁ hp₂ hrp₁).mp hz_mem with h1 | h2 | h3
        · exact one_ne_zero (congrArg Prod.snd h1)
        · exact one_ne_zero (congrArg Prod.snd h2)
        · have hsnd : (1 : ZMod 2) = 0 + 0 := congrArg Prod.snd h3
          exact absurd hsnd (by decide)
      apply hdist (lineOfPoints hrp₁) (lineOfPoints hrp₂) hL_ne
        ⟨Projectivization.mk (ZMod 2) (x, 0) hr, mem_lineOfPoints_left hrp₁,
          mem_lineOfPoints_left hrp₂⟩
      rw [rawCrookedLineColoring_lineOfPoints, rawCrookedLineColoring_lineOfPoints,
        crookedColoring_zero_zero hf0, crookedColoring_zero_one, FiniteField.crookedBilin_apply]
      linear_combination heq + (f y + f (x + y)) * two_eq_zero_char (F := F)
    exact ⟨hapn, Finite.injective_iff_bijective.mp hinj, hquad⟩
  · rw [rawCrookedLineColoring_def]
    have : Module.Finite (ZMod 2) L.1.submodule := Module.finite_of_finrank_eq_succ L.isLine'
    let b := Module.finBasisOfFinrankEq (ZMod 2) L.1.submodule L.isLine'
    exact crookedColoring_ne_zero_of_apn_injective hf0 hapn hbij.injective
      (Subtype.coe_injective.ne (b.ne_zero 0)) (Subtype.coe_injective.ne (b.ne_zero 1))
      (Subtype.coe_injective.ne (b.injective.ne (by decide)))
  · exact ne_of_rawCrookedLineColoring_eq_of_quad hf0 hapn hbij.injective hquad hne hint

/-- Every crooked function over a finite field of characteristic $2$ defines a line-parallelism of
$\mathbb{P}(\mathbb{F}_2, F \times \mathbb{F}_2)$ via `rawCrookedLineColoring`. -/
theorem definesCrookedParallelism_of_isCrooked {f : F → F}
    (hf : FiniteField.IsCrooked f) : DefinesCrookedParallelism f := by
  rw [definesCrookedParallelism_iff_apn_bijective_quad hf.map_zero]
  refine ⟨hf.isAPN, hf.bijective, fun x hx y z heq ↦ ?_⟩
  have ht := hf.triple_diff_ne_zero hx y z 0
  rw [zero_add, hf.map_zero, add_comm y x, add_comm z x, heq] at ht; apply ht
  linear_combination (f y + f z + f (x + y) + f (x + z)) * two_eq_zero_char (F := F)

omit [CharP F 2] [Module (ZMod 2) F] [Finite F] in
private lemma notMem_sumset_diffImage_iff (f : F → F) (x w : F) :
    w ∉ Set.image2 (· + ·) (FiniteField.diffImage f x) (FiniteField.diffImage f x) ↔
      ∀ y z : F, w ≠ f (x + y) + f y + f (x + z) + f z := by
  simp only [Set.mem_image2, FiniteField.mem_diffImage_iff]
  constructor
  · intro hnot y z hw
    refine hnot ⟨f (y + x) + f y, ⟨y, rfl⟩, f (z + x) + f z, ⟨z, rfl⟩, ?_⟩
    rw [add_comm y x, add_comm z x, hw]; ring
  · rintro hall ⟨_, ⟨y, rfl⟩, _, ⟨z, rfl⟩, rfl⟩
    exact hall y z (by rw [add_comm y x, add_comm z x]; ring)

/-- **Derivative-sumset characterization under $f(0) = 0$**: for $f : F \to F$ with $f(0) = 0$
over a finite field $F$ of characteristic $2$, $f$ defines a parallelism via `crookedColoring` if
and only if $f$ is an APN permutation with $f(x) \notin H_x + H_x$ for all $x \neq 0$, where
$H_x = \mathrm{Im}(D_x f)$. -/
theorem definesCrookedParallelism_iff_apn_bijective_notMem_add {f : F → F} (hf0 : f 0 = 0) :
    DefinesCrookedParallelism f ↔
      FiniteField.IsAPN f ∧ Function.Bijective f ∧
        ∀ x : F, x ≠ 0 →
          f x ∉ Set.image2 (· + ·) (FiniteField.diffImage f x) (FiniteField.diffImage f x) := by
  rw [definesCrookedParallelism_iff_apn_bijective_quad hf0]
  simp only [notMem_sumset_diffImage_iff]

/-! ### Private Cardinality and Coset-Intersection Helpers -/

omit [Field F] [CharP F 2] [Module (ZMod 2) F] in
private lemma natCard_add_compl (S : Set F) :
    Nat.card S + Nat.card (Sᶜ : Set F) = Nat.card F := by
  classical
  let _ := Fintype.ofFinite F
  let s₁ : Finset F := Finset.univ.filter (· ∈ S)
  let s₂ : Finset F := Finset.univ.filter (· ∈ (Sᶜ : Set F))
  have hs₁ : s₁.card = Nat.card S := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hs₂ : s₂.card = Nat.card (Sᶜ : Set F) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff] at hx₁ hx₂
    exact hx₂ hx₁
  have hunion : s₁ ∪ s₂ = Finset.univ := by
    ext x; simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_compl_iff, iff_true]; exact em (x ∈ S)
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, hs₁, hs₂, Finset.card_univ, ← Nat.card_eq_fintype_card] at hcard; exact hcard.symm

omit [Field F] [CharP F 2] [Module (ZMod 2) F] [Finite F] in
private lemma natCard_le_of_injective_finite {α β : Type*} [Finite α] [Finite β]
    (g : α → β) (hg : Function.Injective g) : Nat.card α ≤ Nat.card β := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact Fintype.card_le_of_injective g hg

omit [Field F] [CharP F 2] [Module (ZMod 2) F] [Finite F] in
private lemma bijective_of_injective_natCard {α β : Type*} [Finite α] [Finite β]
    (g : α → β) (hinj : Function.Injective g) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective g := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, hcard⟩

omit [Module (ZMod 2) F] [Finite F] in
private lemma exists_diffImage_pair_injection (f : F → F) {x : F} (hx : x ≠ 0) :
    ∃ (pick : FiniteField.diffImage f x → F),
      (∀ b, FiniteField.diffMap f x (pick b) = b.1) ∧
      (∀ p : FiniteField.diffImage f x × Bool,
        FiniteField.diffMap f x (if p.2 then pick p.1 else pick p.1 + x) = p.1.1) ∧
      Function.Injective (fun p : FiniteField.diffImage f x × Bool ↦
        if p.2 then pick p.1 else pick p.1 + x) := by
  classical
  let pick : FiniteField.diffImage f x → F := fun b ↦ b.2.choose
  have hpick : ∀ b : FiniteField.diffImage f x, FiniteField.diffMap f x (pick b) = b.1 :=
    fun b ↦ b.2.choose_spec
  have hdiff_eq : ∀ p : FiniteField.diffImage f x × Bool,
      FiniteField.diffMap f x (if p.2 then pick p.1 else pick p.1 + x) = p.1.1 := by
    rintro ⟨b, (_ | _)⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, FiniteField.diffMap_add_self, hpick]
    · simp only [↓reduceIte, hpick]
  refine ⟨pick, hpick, hdiff_eq, ?_⟩
  rintro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ heq
  have hb : b₁ = b₂ := Subtype.ext ((hdiff_eq (b₁, c₁)).symm.trans
    ((congrArg (FiniteField.diffMap f x) heq).trans (hdiff_eq (b₂, c₂))))
  dsimp at heq
  cases c₁ <;> cases c₂
  · exact Prod.ext hb rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, hb] at heq
    exact absurd (add_left_cancel (heq.trans (add_zero (pick b₂)).symm)) hx
  · simp only [Bool.false_eq_true, ↓reduceIte, hb] at heq
    exact absurd (add_left_cancel (heq.symm.trans (add_zero (pick b₂)).symm)) hx
  · exact Prod.ext hb rfl

omit [Module (ZMod 2) F] in
private lemma natCard_diffImage_mul_two_le (f : F → F) {x : F} (hx : x ≠ 0) :
    Nat.card (FiniteField.diffImage f x) * 2 ≤ Nat.card F := by
  obtain ⟨_, _, _, hinj⟩ := exists_diffImage_pair_injection f hx
  have hle := natCard_le_of_injective_finite _ hinj
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  rwa [Nat.card_prod, hbool] at hle

omit [Module (ZMod 2) F] in
private lemma isAPN_iff_natCard_diffImage_mul_two (f : F → F) :
    FiniteField.IsAPN f ↔
      ∀ x : F, x ≠ 0 → Nat.card (FiniteField.diffImage f x) * 2 = Nat.card F := by
  classical
  rw [FiniteField.isAPN_iff_forall_ne]
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  refine ⟨fun hapn x hx ↦ ?_, fun hcard x hx y z hdiff ↦ ?_⟩
  · obtain ⟨pick, hpick, _, hinj⟩ := exists_diffImage_pair_injection f hx
    have hsurj : Function.Surjective (fun p : FiniteField.diffImage f x × Bool ↦
        if p.2 then pick p.1 else pick p.1 + x) := fun w ↦ by
      let b : FiniteField.diffImage f x := ⟨FiniteField.diffMap f x w, Set.mem_range_self w⟩
      rcases hapn x hx (pick b) w (hpick b) with hw | hw
      · exact ⟨(b, true), hw.symm⟩
      · exact ⟨(b, false), hw.symm⟩
    have hcongr := Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)
    rwa [Nat.card_prod, hbool] at hcongr
  · obtain ⟨pick, _, hdiff_ι, hinj⟩ := exists_diffImage_pair_injection f hx
    let ι : FiniteField.diffImage f x × Bool → F :=
      fun p ↦ if p.2 then pick p.1 else pick p.1 + x
    have hcard_prod : Nat.card (FiniteField.diffImage f x × Bool) = Nat.card F := by
      rw [Nat.card_prod, hbool, hcard x hx]
    have hsurj := (bijective_of_injective_natCard ι hinj hcard_prod).surjective
    obtain ⟨⟨b₁, c₁⟩, hy⟩ := hsurj y; obtain ⟨⟨b₂, c₂⟩, hz⟩ := hsurj z
    have hb : b₁ = b₂ := Subtype.ext ((hdiff_ι (b₁, c₁)).symm.trans
      ((congrArg (FiniteField.diffMap f x) hy).trans (hdiff.trans
        ((congrArg (FiniteField.diffMap f x) hz.symm).trans (hdiff_ι (b₂, c₂))))))
    have hz' : ι (b₁, c₂) = z := by rwa [hb]
    cases c₁ <;> cases c₂
    · exact Or.inl (hz'.symm.trans hy)
    · simp only [ι, Bool.false_eq_true, ↓reduceIte] at hy hz'
      exact Or.inr (by rw [← hy, ← hz', add_assoc, CharTwo.add_self_eq_zero, add_zero])
    · simp only [ι, Bool.false_eq_true, ↓reduceIte] at hy hz'
      exact Or.inr (by rw [← hy, ← hz'])
    · exact Or.inl (hz'.symm.trans hy)

omit [Module (ZMod 2) F] [Finite F] in
private lemma natCard_pair_inter_eq_one_iff {d : F} (hd : d ≠ 0) (S : Set F) (a : F) :
    Nat.card ↑(({a, d + a} : Set F) ∩ S) = 1 ↔ (a ∈ S ↔ d + a ∉ S) := by
  have hda_ne : a ≠ d + a := fun h ↦ hd (by
    have h0 := congrArg (· + a) h.symm
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at h0; exact h0)
  by_cases ha : a ∈ S <;> by_cases hda : d + a ∈ S
  · simp only [ha, hda, not_true_eq_false, iff_false]; intro hcard1
    have : Finite ↑(({a, d + a} : Set F) ∩ S) :=
      Set.Finite.subset (Set.toFinite ({a, d + a} : Set F)) Set.inter_subset_left
    let g : Bool → ↑(({a, d + a} : Set F) ∩ S) :=
      fun b ↦ if b then ⟨a, ⟨Or.inl rfl, ha⟩⟩ else ⟨d + a, ⟨Or.inr rfl, hda⟩⟩
    have hg : Function.Injective g := fun b₁ b₂ hb ↦ by
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd (congrArg Subtype.val hb).symm hda_ne
      · exact absurd (congrArg Subtype.val hb) hda_ne
      · rfl
    have hle := natCard_le_of_injective_finite g hg
    have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [hbool, hcard1] at hle; omega
  · simp only [ha, hda, not_false_eq_true, iff_true]
    have : Unique ↑(({a, d + a} : Set F) ∩ S) :=
      ⟨⟨⟨a, ⟨Or.inl rfl, ha⟩⟩⟩, fun ⟨_, ⟨hzp, hzS⟩⟩ ↦ Subtype.ext
        (hzp.elim id fun h ↦ absurd (h ▸ hzS) hda)⟩
    exact Nat.card_unique
  · simp only [ha, hda, not_true_eq_false, iff_true]
    have : Unique ↑(({a, d + a} : Set F) ∩ S) :=
      ⟨⟨⟨d + a, ⟨Or.inr rfl, hda⟩⟩⟩, fun ⟨_, ⟨hzp, hzS⟩⟩ ↦ Subtype.ext
        (hzp.elim (fun h ↦ absurd (h ▸ hzS) ha) id)⟩
    exact Nat.card_unique
  · simp only [ha, hda, not_false_eq_true, iff_true]
    have : IsEmpty ↑(({a, d + a} : Set F) ∩ S) :=
      ⟨fun ⟨_, ⟨hzp, hzS⟩⟩ ↦ hzp.elim (fun h ↦ ha (h ▸ hzS)) (fun h ↦ hda (h ▸ hzS))⟩
    rw [Nat.card_of_isEmpty]; decide

/-- **Coset-intersection characterization under $f(0) = 0$**: for $f : F \to F$ with $f(0) = 0$
over a finite field $F$ of characteristic $2$, $f$ defines a line-parallelism via
`crookedColoring` if and only if $|\{a, f(x) + a\} \cap \mathrm{Im}(D_x f)| = 1$ for every
$x \neq 0$ and every $a \in F$. -/
theorem definesCrookedParallelism_iff_coset_inter_card_eq_one {f : F → F} (hf0 : f 0 = 0) :
    DefinesCrookedParallelism f ↔
      ∀ x : F, x ≠ 0 → ∀ a : F,
        Nat.card ↑(({a, f x + a} : Set F) ∩ FiniteField.diffImage f x) = 1 := by
  rw [definesCrookedParallelism_iff_apn_bijective_notMem_add hf0]
  refine ⟨fun ⟨hapn, hbij, hnot⟩ x hx a ↦ ?_, fun hcoset ↦ ?_⟩
  · set S := FiniteField.diffImage f x
    have hfx : f x ≠ 0 := fun h0 ↦ hx (hbij.injective (h0.trans hf0.symm))
    rw [natCard_pair_inter_eq_one_iff hfx S a]
    have hnot_both : ∀ u : F, u ∈ S → f x + u ∉ S := fun u hu hfu ↦
      hnot x hx ⟨u, hu, f x + u, hfu, by dsimp; linear_combination u * two_eq_zero_char (F := F)⟩
    have hcard_eq : Nat.card S = Nat.card (Sᶜ : Set F) := by
      have h2 : Nat.card S * 2 = Nat.card F :=
        (isAPN_iff_natCard_diffImage_mul_two f).mp hapn x hx
      have hcompl := natCard_add_compl S; omega
    let g : S → (Sᶜ : Set F) := fun u ↦ ⟨f x + u.1, hnot_both u.1 u.2⟩
    have hg_inj : Function.Injective g := fun _ _ h ↦
      Subtype.ext (add_left_cancel (congrArg Subtype.val h))
    have hg_surj := (bijective_of_injective_natCard g hg_inj hcard_eq).surjective
    refine ⟨hnot_both a, fun hna ↦ ?_⟩
    by_contra ha; obtain ⟨⟨u, hu⟩, hgu⟩ := hg_surj ⟨a, ha⟩
    have hfua : f x + u = a := congrArg Subtype.val hgu
    have hfxa : f x + a = u := by rw [← hfua, CharTwo.add_cancel_left]
    exact hna (hfxa ▸ hu)
  · have hfx_ne : ∀ x : F, x ≠ 0 → f x ≠ 0 := fun x hx hfx0 ↦ by
      have hall : ∀ a : F, a ∈ FiniteField.diffImage f x := fun a ↦ by
        by_contra ha; have h1 := hcoset x hx a
        rw [hfx0, zero_add, Set.pair_eq_singleton] at h1
        have : IsEmpty ↑(({a} : Set F) ∩ FiniteField.diffImage f x) :=
          ⟨fun ⟨_, ⟨hza, hzS⟩⟩ ↦ ha ((Set.mem_singleton_iff.mp hza) ▸ hzS)⟩
        rw [Nat.card_of_isEmpty] at h1; exact Nat.zero_ne_one h1
      have hcard_univ : Nat.card (FiniteField.diffImage f x) = Nat.card F := by
        rw [Set.eq_univ_iff_forall.mpr hall, Nat.card_congr (Equiv.Set.univ F)]
      have := natCard_diffImage_mul_two_le f hx; have : 0 < Nat.card F := Nat.card_pos; omega
    have hiff : ∀ x : F, x ≠ 0 → ∀ a : F,
        a ∈ FiniteField.diffImage f x ↔ f x + a ∉ FiniteField.diffImage f x :=
      fun x hx a ↦ (natCard_pair_inter_eq_one_iff (hfx_ne x hx) _ a).mp (hcoset x hx a)
    have hapn : FiniteField.IsAPN f := (isAPN_iff_natCard_diffImage_mul_two f).mpr fun x hx ↦ by
      set S := FiniteField.diffImage f x
      let e : S ≃ (Sᶜ : Set F) :=
        { toFun := fun u ↦ ⟨f x + u.1, (hiff x hx u.1).mp u.2⟩
          invFun := fun v ↦ ⟨f x + v.1, by by_contra hfv; exact v.2 ((hiff x hx v.1).mpr hfv)⟩
          left_inv := fun u ↦ Subtype.ext (CharTwo.add_cancel_left (f x) u.1)
          right_inv := fun v ↦ Subtype.ext (CharTwo.add_cancel_left (f x) v.1) }
      have := Nat.card_congr e; have := natCard_add_compl S; omega
    have hinj : Function.Injective f := fun u v huv ↦ by
      by_contra huv_ne
      have hx : u + v ≠ 0 := fun h0 ↦ huv_ne (CharTwo.add_eq_zero.mp h0)
      have h0_mem : (0 : F) ∈ FiniteField.diffImage f (u + v) :=
        ⟨u, by simp only [FiniteField.diffMap_apply]; rw [CharTwo.add_cancel_left, huv,
          CharTwo.add_self_eq_zero]⟩
      have hfx_mem : f (u + v) + 0 ∈ FiniteField.diffImage f (u + v) := by
        rw [add_zero]; exact ⟨0, by simp [FiniteField.diffMap_apply, hf0]⟩
      exact (hiff (u + v) hx 0).mp h0_mem hfx_mem
    have hnot : ∀ x : F, x ≠ 0 →
        f x ∉ Set.image2 (· + ·) (FiniteField.diffImage f x) (FiniteField.diffImage f x) := by
      rintro x hx ⟨u, hu, v, hv, huv⟩; dsimp at huv
      have hfuv : f x + u = v := by rw [← huv]; linear_combination u * two_eq_zero_char (F := F)
      exact (hiff x hx u).mp hu (hfuv ▸ hv)
    exact ⟨hapn, Finite.injective_iff_bijective.mp hinj, hnot⟩

/-- **Shift-invariant four-point characterization**: for an arbitrary function $f : F \to F$ over
a finite field $F$ of characteristic $2$ (without assuming $f(0) = 0$), $f$ defines a
line-parallelism via `crookedColoring` if and only if $f$ is an APN permutation satisfying
$f(x) + f(0) \neq f(x + y) + f(y) + f(x + z) + f(z)$ for all $x \neq 0$ and all $y, z \in F$. -/
theorem definesCrookedParallelism_iff_apn_bijective_shifted_quad (f : F → F) :
    DefinesCrookedParallelism f ↔
      FiniteField.IsAPN f ∧ Function.Bijective f ∧
        ∀ x : F, x ≠ 0 → ∀ y z : F, f x + f 0 ≠ f (x + y) + f y + f (x + z) + f z := by
  let f₀ : F → F := fun x ↦ f x + f 0
  rw [← definesCrookedParallelism_add_const_iff f (f 0),
    definesCrookedParallelism_iff_apn_bijective_quad (f := f₀) (CharTwo.add_self_eq_zero (f 0)),
    isAPN_add_const_iff, bijective_add_const_iff]
  have hcancel : ∀ x y z : F,
      f₀ (x + y) + f₀ y + f₀ (x + z) + f₀ z = f (x + y) + f y + f (x + z) + f z := fun x y z ↦ by
    dsimp only [f₀]; linear_combination (2 * f 0) * two_eq_zero_char (F := F)
  simp only [f₀, hcancel]

/-- **Shift-invariant derivative-sumset characterization**: for an arbitrary map $f : F \to F$
over a finite field $F$ of characteristic $2$, $f$ defines a line-parallelism via
`crookedColoring` if and only if $f$ is an APN permutation satisfying
$f(x) + f(0) \notin H_x + H_x$ for all $x \neq 0$, where $H_x = \mathrm{Im}(D_x f)$. -/
theorem definesCrookedParallelism_iff_apn_bijective_shifted_notMem_add (f : F → F) :
    DefinesCrookedParallelism f ↔
      FiniteField.IsAPN f ∧ Function.Bijective f ∧
        ∀ x : F, x ≠ 0 → f x + f 0 ∉
          Set.image2 (· + ·) (FiniteField.diffImage f x) (FiniteField.diffImage f x) := by
  rw [← definesCrookedParallelism_add_const_iff f (f 0),
    definesCrookedParallelism_iff_apn_bijective_notMem_add (CharTwo.add_self_eq_zero (f 0)),
    isAPN_add_const_iff, bijective_add_const_iff]
  simp only [diffImage_add_const]

/-- **Shift-invariant coset-intersection characterization**: for an arbitrary function
$f : F \to F$ over a finite field $F$ of characteristic $2$, $f$ defines a line-parallelism via
`crookedColoring` if and only if $|\{a, f(x) + f(0) + a\} \cap \mathrm{Im}(D_x f)| = 1$ for every
$x \neq 0$ and every $a \in F$. -/
theorem definesCrookedParallelism_iff_shifted_coset_inter_card_eq_one (f : F → F) :
    DefinesCrookedParallelism f ↔
      ∀ x : F, x ≠ 0 → ∀ a : F,
        Nat.card ↑(({a, f x + f 0 + a} : Set F) ∩ FiniteField.diffImage f x) = 1 := by
  rw [← definesCrookedParallelism_add_const_iff f (f 0),
    definesCrookedParallelism_iff_coset_inter_card_eq_one (CharTwo.add_self_eq_zero (f 0))]
  simp only [diffImage_add_const]

end Characterization

section SharpnessCounterexamples

/-- **Intended-domain sharpness counterexample for $f(0) = 0$ on $\mathbb{F}_8$**: the shifted
Gold APN permutation $f(x) = x^3 + 1$ on $\mathbb{F}_8 = \mathrm{GaloisField}\, 2\, 3$ satisfies
`DefinesCrookedParallelism f`, yet at $x = 1 \neq 0$ one has
$f(1) = 0 = f(1 + 0) + f(0) + f(1 + 0) + f(0) \in H_1 + H_1$ and
$|\{0, f(1) + 0\} \cap H_1| = 0$. -/
theorem shiftedGold_definesCrookedParallelism_and_mem_sumset_galoisField_three :
    let f : GaloisField 2 3 → GaloisField 2 3 := fun x ↦ FiniteField.goldFunction 1 x + 1
    DefinesCrookedParallelism f ∧ FiniteField.IsAPN f ∧ Function.Bijective f ∧
      f 1 = f (1 + 0) + f 0 + f (1 + 0) + f 0 ∧
      f 1 ∈ Set.image2 (· + ·) (FiniteField.diffImage f 1) (FiniteField.diffImage f 1) ∧
      Nat.card ↑(({(0 : GaloisField 2 3), f 1 + 0} : Set (GaloisField 2 3)) ∩
        FiniteField.diffImage f 1) = 0 := by
  set g : GaloisField 2 3 → GaloisField 2 3 := FiniteField.goldFunction 1
  set f : GaloisField 2 3 → GaloisField 2 3 := fun x ↦ g x + 1
  have hg := FiniteField.isQuadraticCrooked_goldFunction_galoisField_three.1
  have hf_bij : Function.Bijective f := (bijective_add_const_iff g 1).mpr hg.bijective
  have hf1 : f 1 = 0 := by
    change (1 : GaloisField 2 3) ^ (2 ^ 1 + 1) + 1 = 0; rw [one_pow, CharTwo.add_self_eq_zero]
  have hf0 : f 0 = 1 := by change (0 : GaloisField 2 3) ^ (2 ^ 1 + 1) + 1 = 1; simp
  have hone_mem : (1 : GaloisField 2 3) ∈ FiniteField.diffImage f 1 :=
    ⟨0, by simp only [FiniteField.diffMap_apply]; rw [zero_add, hf1, hf0, zero_add]⟩
  refine ⟨(definesCrookedParallelism_add_const_iff g 1).mpr
      (definesCrookedParallelism_of_isCrooked hg), (isAPN_add_const_iff g 1).mpr hg.isAPN, hf_bij,
    by rw [add_zero, hf1, hf0, zero_add, add_zero, CharTwo.add_self_eq_zero],
    ⟨1, hone_mem, 1, hone_mem, by dsimp; rw [hf1, CharTwo.add_self_eq_zero]⟩, ?_⟩
  rw [hf1, add_zero, Set.pair_eq_singleton]
  have : IsEmpty ↑(({(0 : GaloisField 2 3)} : Set (GaloisField 2 3)) ∩
      FiniteField.diffImage f 1) := ⟨fun ⟨z, ⟨hz0, hzH⟩⟩ ↦ by
    rw [Set.mem_singleton_iff.mp hz0, FiniteField.mem_diffImage_iff] at hzH
    obtain ⟨y, hy⟩ := hzH
    exact one_ne_zero (add_left_cancel
      ((hf_bij.injective (CharTwo.add_eq_zero.mp hy)).trans (add_zero y).symm))⟩
  exact Nat.card_of_isEmpty

/-- **Intended-domain sharpness counterexample for $x \neq 0$ on $\mathbb{F}_8$**: for the
quadratic crooked Gold function $f(x) = x^3$ on $\mathbb{F}_8 = \mathrm{GaloisField}\, 2\, 3$
(which satisfies $f(0) = 0$ and `DefinesCrookedParallelism f`), at $x = 0$ and $a = 1$ one has
$|\{1, f(0) + 1\} \cap \mathrm{Im}(D_0 f)| = 0 \neq 1$. -/
theorem goldFunction_coset_inter_card_zero_at_zero_galoisField_three :
    let f : GaloisField 2 3 → GaloisField 2 3 := FiniteField.goldFunction 1
    FiniteField.IsQuadraticCrooked f ∧ DefinesCrookedParallelism f ∧
      Nat.card ↑(({(1 : GaloisField 2 3), f 0 + 1} : Set (GaloisField 2 3)) ∩
        FiniteField.diffImage f 0) = 0 := by
  set f : GaloisField 2 3 → GaloisField 2 3 := FiniteField.goldFunction 1
  have hq : FiniteField.IsQuadraticCrooked f :=
    FiniteField.isQuadraticCrooked_goldFunction_galoisField_three
  refine ⟨hq, definesCrookedParallelism_of_isCrooked hq.1, ?_⟩
  rw [hq.1.map_zero, zero_add, Set.pair_eq_singleton]
  have : IsEmpty ↑(({(1 : GaloisField 2 3)} : Set (GaloisField 2 3)) ∩
      FiniteField.diffImage f 0) := ⟨fun ⟨z, ⟨hz1, hzH⟩⟩ ↦ by
    rcases (Set.mem_singleton_iff.mp hz1) ▸ hzH with ⟨y, hy⟩
    simp [FiniteField.diffMap_apply, CharTwo.add_self_eq_zero] at hy⟩
  exact Nat.card_of_isEmpty

end SharpnessCounterexamples

end Papers.arxiv_2508_19901
