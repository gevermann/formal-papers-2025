module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhichao Chen, Zixu Li, "A cluster theory
   approach from mutation invariants to Diophantine equations", arXiv:2501.09435,
   https://arxiv.org/abs/2501.09435v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2501_09435.LaurentPoly

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Reductivity and Step 1 Finite-Solutions Engine

Formalizes Definition 4.2, Example 4.3, Lemma 4.4, Step 1 of Theorem 4.5, and the sharp
bound lemma for Corollary 4.6 of Chen--Li, *A cluster theory approach from mutation invariants
to Diophantine equations* (`arXiv:2501.09435`):

1. **Reductivity** (Definition 4.2): `IsReductiveLaurent`, `HasPosXTerm`, `HasPosYTerm`,
   `DependsOnX`, `DependsOnY`, and `isReductiveLaurent_iff_fraction_form`.
2. **Closure & examples** (Lemma 4.4, Example 4.3): closure under adding non-negative terms,
   multiplication, powers, and positive scalar multiplication; non-constant non-negative
   polynomials and the four concrete equations of Section 4(1)--(4).
3. **Bivariate finiteness & sharp floor bounds** (Theorem 4.5 Step 1, Corollary 4.6):
   `x₁_le_floor_of_hasPosXTerm`, `x₂_le_floor_of_hasPosYTerm`,
   `min_le_floor_of_isReductiveLaurent`, `min_le_floor_of_isReductiveLaurent_of_one_le`,
   `finite_pos_y_of_dependsOnY`, and `finite_pos_solutions_of_isReductiveLaurent`.

## Main declarations

- `Papers.«arxiv-2501.09435».IsReductiveLaurent`,
  `Papers.«arxiv-2501.09435».HasPosXTerm`, `Papers.«arxiv-2501.09435».HasPosYTerm`,
  `Papers.«arxiv-2501.09435».DependsOnX`, `Papers.«arxiv-2501.09435».DependsOnY`
- `Papers.«arxiv-2501.09435».isReductiveLaurent_iff_fraction_form`,
  `Papers.«arxiv-2501.09435».mvPolyToLaurent_isReductiveLaurent_of_nonconst`,
  `Papers.«arxiv-2501.09435».concreteLaurent_isReductive`
- `Papers.«arxiv-2501.09435».min_le_floor_of_isReductiveLaurent`,
  `Papers.«arxiv-2501.09435».finite_pos_solutions_of_isReductiveLaurent`

## Formalization notes

See `README.md#formalization-notes` for Corollary 4.6 over `ℚ_{≥ 0}` and Step 1 /
Theorem 4.5's missing two-variable dependence hypothesis (counterexamples are in
`RankTwoAffineAndErrata.lean`).
-/

public section

namespace Papers.arxiv_2501_09435

/-! ### 1. Reductivity, Example 4.3, and Lemma 4.4 -/

section Reductivity

/-- A bivariate Laurent polynomial over `ℚ` is *reductive* (Definition 4.2) if it has
non-negative coefficients and possesses a strictly positive coefficient at some exponent `(i, j)`
with `i ≥ 0`, `j ≥ 0`, and `(i, j) ≠ (0, 0)`. -/
def IsReductiveLaurent (L : LaurentPoly2) : Prop :=
  IsNonnegLaurent L ∧ ∃ p ∈ L.coeff.support, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p ≠ (0, 0)

theorem isReductiveLaurent_def :
    IsReductiveLaurent =
      fun L : LaurentPoly2 ↦
        IsNonnegLaurent L ∧ ∃ p ∈ L.coeff.support, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p ≠ (0, 0) := by rfl

@[simp, grind =] theorem isReductiveLaurent_iff (L : LaurentPoly2) :
    IsReductiveLaurent L ↔
      IsNonnegLaurent L ∧ ∃ p ∈ L.coeff.support, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p ≠ (0, 0) := by rfl

/-- `L` contains a nonzero term `x₁^a x₂^b` with `a > 0` and `b ≥ 0`. -/
def HasPosXTerm (L : LaurentPoly2) : Prop :=
  ∃ p ∈ L.coeff.support, 0 < p.1 ∧ 0 ≤ p.2

theorem hasPosXTerm_def :
    HasPosXTerm = fun L : LaurentPoly2 ↦ ∃ p ∈ L.coeff.support, 0 < p.1 ∧ 0 ≤ p.2 := by rfl

@[simp, grind =] theorem hasPosXTerm_iff (L : LaurentPoly2) :
    HasPosXTerm L ↔ ∃ p ∈ L.coeff.support, 0 < p.1 ∧ 0 ≤ p.2 := by rfl

/-- `L` contains a nonzero term `x₁^a x₂^b` with `a ≥ 0` and `b > 0`. -/
def HasPosYTerm (L : LaurentPoly2) : Prop :=
  ∃ p ∈ L.coeff.support, 0 ≤ p.1 ∧ 0 < p.2

theorem hasPosYTerm_def :
    HasPosYTerm = fun L : LaurentPoly2 ↦ ∃ p ∈ L.coeff.support, 0 ≤ p.1 ∧ 0 < p.2 := by rfl

@[simp, grind =] theorem hasPosYTerm_iff (L : LaurentPoly2) :
    HasPosYTerm L ↔ ∃ p ∈ L.coeff.support, 0 ≤ p.1 ∧ 0 < p.2 := by rfl

/-- `L` genuinely depends on `x₁` (has a nonzero term with `p.1 ≠ 0`). -/
def DependsOnX (L : LaurentPoly2) : Prop :=
  ∃ p ∈ L.coeff.support, p.1 ≠ 0

theorem dependsOnX_def :
    DependsOnX = fun L : LaurentPoly2 ↦ ∃ p ∈ L.coeff.support, p.1 ≠ 0 := by rfl

@[simp, grind =] theorem dependsOnX_iff (L : LaurentPoly2) :
    DependsOnX L ↔ ∃ p ∈ L.coeff.support, p.1 ≠ 0 := by rfl

/-- `L` genuinely depends on `x₂` (has a nonzero term with `p.2 ≠ 0`). -/
def DependsOnY (L : LaurentPoly2) : Prop :=
  ∃ p ∈ L.coeff.support, p.2 ≠ 0

theorem dependsOnY_def :
    DependsOnY = fun L : LaurentPoly2 ↦ ∃ p ∈ L.coeff.support, p.2 ≠ 0 := by rfl

@[simp, grind =] theorem dependsOnY_iff (L : LaurentPoly2) :
    DependsOnY L ↔ ∃ p ∈ L.coeff.support, p.2 ≠ 0 := by rfl

theorem IsReductiveLaurent.isNonnegLaurent {L : LaurentPoly2} (h : IsReductiveLaurent L) :
    IsNonnegLaurent L := h.1

theorem IsReductiveLaurent.hasPosXTerm_or_hasPosYTerm {L : LaurentPoly2}
    (h : IsReductiveLaurent L) : HasPosXTerm L ∨ HasPosYTerm L := by
  obtain ⟨_, p, hp, hp1, hp2, hpne⟩ := h
  by_cases hx : 0 < p.1
  · exact Or.inl ⟨p, hp, hx, hp2⟩
  · have hy : 0 < p.2 := by
      rcases p with ⟨i, j⟩
      by_contra hj
      apply hpne
      ext <;> simp at hp1 hp2 hx hj ⊢ <;> omega
    exact Or.inr ⟨p, hp, hp1, hy⟩

theorem HasPosXTerm.isReductiveLaurent {L : LaurentPoly2} (hnn : IsNonnegLaurent L)
    (hx : HasPosXTerm L) : IsReductiveLaurent L := by
  obtain ⟨p, hp, hp1, hp2⟩ := hx
  exact ⟨hnn, p, hp, hp1.le, hp2, fun h0 ↦ by rw [h0] at hp1; omega⟩

theorem HasPosYTerm.isReductiveLaurent {L : LaurentPoly2} (hnn : IsNonnegLaurent L)
    (hy : HasPosYTerm L) : IsReductiveLaurent L := by
  obtain ⟨p, hp, hp1, hp2⟩ := hy
  exact ⟨hnn, p, hp, hp1, hp2.le, fun h0 ↦ by rw [h0] at hp2; omega⟩

theorem HasPosXTerm.dependsOnX {L : LaurentPoly2} (h : HasPosXTerm L) : DependsOnX L :=
  let ⟨p, hp, hp1, _⟩ := h; ⟨p, hp, hp1.ne'⟩

theorem HasPosYTerm.dependsOnY {L : LaurentPoly2} (h : HasPosYTerm L) : DependsOnY L :=
  let ⟨p, hp, _, hp2⟩ := h; ⟨p, hp, hp2.ne'⟩

theorem hasPosYTerm_iff_swapVars {L : LaurentPoly2} :
    HasPosYTerm L ↔ HasPosXTerm (swapVars L) := by
  constructor
  · rintro ⟨⟨i, j⟩, hp, hi, hj⟩
    refine ⟨(j, i), ?_, hj, hi⟩
    simpa [Finsupp.mem_support_iff] using Finsupp.mem_support_iff.mp hp
  · rintro ⟨⟨j, i⟩, hp, hj, hi⟩
    refine ⟨(i, j), ?_, hi, hj⟩
    simpa [Finsupp.mem_support_iff] using Finsupp.mem_support_iff.mp hp

theorem dependsOnX_iff_swapVars {L : LaurentPoly2} :
    DependsOnX L ↔ DependsOnY (swapVars L) := by
  constructor
  · rintro ⟨⟨i, j⟩, hp, hi⟩
    refine ⟨(j, i), ?_, hi⟩
    simpa [Finsupp.mem_support_iff] using Finsupp.mem_support_iff.mp hp
  · rintro ⟨⟨j, i⟩, hp, hi⟩
    refine ⟨(i, j), ?_, hi⟩
    simpa [Finsupp.mem_support_iff] using Finsupp.mem_support_iff.mp hp

theorem dependsOnY_iff_swapVars {L : LaurentPoly2} :
    DependsOnY L ↔ DependsOnX (swapVars L) := by
  constructor
  · rintro ⟨⟨i, j⟩, hp, hj⟩
    refine ⟨(j, i), ?_, hj⟩
    simpa [Finsupp.mem_support_iff] using Finsupp.mem_support_iff.mp hp
  · rintro ⟨⟨j, i⟩, hp, hj⟩
    refine ⟨(i, j), ?_, hj⟩
    simpa [Finsupp.mem_support_iff] using Finsupp.mem_support_iff.mp hp

/-- Equivalence between `IsReductiveLaurent L` and Definition 4.2's reduced fraction
characterization `L = f(x₁, x₂) / (x₁^u x₂^v)`. -/
theorem isReductiveLaurent_iff_fraction_form (L : LaurentPoly2) :
    IsReductiveLaurent L ↔
      ∃ (f : MvPolynomial (Fin 2) ℚ) (u v : ℕ),
        (∀ s, 0 ≤ f.coeff s) ∧
        laurentToRatFun L =
          algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) f /
            (ratVar 0 ^ u * ratVar 1 ^ v) ∧
        ∃ u' v' : ℕ, u ≤ u' ∧ v ≤ v' ∧ (u', v') ≠ (u, v) ∧
          0 < f.coeff (Finsupp.single 0 u' + Finsupp.single 1 v') := by
  constructor
  · rintro ⟨hnn, ⟨a, b⟩, hp, ha, hb, hne⟩
    obtain ⟨u, v, f, hf⟩ := exists_mvPoly_shift L
    have hnn' : IsNonnegLaurent (L * lmon u v) := hnn.mul (isNonnegLaurent_lmon u v)
    have hfnn : ∀ s, 0 ≤ f.coeff s := fun s ↦ by
      rw [← coeff_mvPolyToLaurent_nat f s, hf]; exact (isNonnegLaurent_iff _).mp hnn' _
    have hdenom : ratVar (n := 2) 0 ^ u * ratVar 1 ^ v ≠ 0 :=
      mul_ne_zero (pow_ne_zero u (ratVar_ne_zero 0)) (pow_ne_zero v (ratVar_ne_zero 1))
    have hrat : laurentToRatFun L =
        algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) f /
          (ratVar 0 ^ u * ratVar 1 ^ v) := by
      rw [eq_div_iff hdenom, ← laurentToRatFun_mvPolyToLaurent, hf, map_mul, laurentToRatFun_lmon]
      norm_cast
    refine ⟨f, u, v, hfnn, hrat, a.toNat + u, b.toNat + v, by omega, by omega, ?_, ?_⟩
    · intro heq
      have h1 : a.toNat + u = u := congrArg Prod.fst heq
      have h2 : b.toNat + v = v := congrArg Prod.snd heq
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      exact hne (Prod.ext ha0 hb0)
    · rw [Finsupp.mem_support_iff] at hp
      have hc : 0 < L.coeff (a, b) :=
        lt_of_le_of_ne ((isNonnegLaurent_iff _).mp hnn (a, b)) hp.symm
      have heq0 : (Finsupp.single 0 (a.toNat + u) + Finsupp.single 1 (b.toNat + v) :
          Fin 2 →₀ ℕ) 0 = a.toNat + u := by simp
      have heq1 : (Finsupp.single 0 (a.toNat + u) + Finsupp.single 1 (b.toNat + v) :
          Fin 2 →₀ ℕ) 1 = b.toNat + v := by simp
      rw [← coeff_mvPolyToLaurent_nat, hf, heq0, heq1, lmon_def,
        AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
      have hsub :
          ((↑(a.toNat + u) : ℤ), (↑(b.toNat + v) : ℤ)) + -((u : ℤ), (v : ℤ)) = (a, b) := by
        ext <;> simp <;> omega
      rw [hsub]; exact hc
  · rintro ⟨f, u, v, hfnn, hrat, u', v', hu, hv, hne, hpos⟩
    have hdenom : ratVar (n := 2) 0 ^ u * ratVar 1 ^ v ≠ 0 :=
      mul_ne_zero (pow_ne_zero u (ratVar_ne_zero 0)) (pow_ne_zero v (ratVar_ne_zero 1))
    have hmul : laurentToRatFun (L * lmon u v) = laurentToRatFun (mvPolyToLaurent f) := by
      rw [map_mul, laurentToRatFun_lmon, laurentToRatFun_mvPolyToLaurent]
      norm_cast at hrat ⊢
      exact (eq_div_iff hdenom).mp hrat
    have hLmul : L * lmon u v = mvPolyToLaurent f := laurentToRatFun_injective hmul
    have hL : L = mvPolyToLaurent f * lmon (-u) (-v) := by
      calc L = L * (lmon u v * lmon (-u) (-v)) := by simp
        _ = (L * lmon u v) * lmon (-u) (-v) := by rw [mul_assoc]
        _ = mvPolyToLaurent f * lmon (-u) (-v) := by rw [hLmul]
    have hnn : IsNonnegLaurent L := by
      rw [hL]
      exact (isNonnegLaurent_mvPolyToLaurent hfnn).mul (isNonnegLaurent_lmon (-u) (-v))
    refine ⟨hnn, ((u' : ℤ) - u, (v' : ℤ) - v), ?_, by omega, by omega, ?_⟩
    · rw [Finsupp.mem_support_iff, hL, lmon_def, AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
      have hsub : (((u' : ℤ) - u, (v' : ℤ) - v) + -((-u : ℤ), (-v : ℤ))) =
          ((u' : ℤ), (v' : ℤ)) := by
        ext <;> simp
      rw [hsub, coeff_mvPolyToLaurent]
      have hnon : 0 ≤ (u' : ℤ) ∧ 0 ≤ (v' : ℤ) := ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩
      rw [ite_eq_left_iff.mpr fun h ↦ (h hnon).elim]
      simpa using hpos.ne'
    · intro heq
      have h1 : (u' : ℤ) - u = 0 := congrArg Prod.fst heq
      have h2 : (v' : ℤ) - v = 0 := congrArg Prod.snd heq
      exact hne (Prod.ext (by omega) (by omega))

/-- **Lemma 4.4(1)**: Adding a non-negative Laurent polynomial preserves reductivity. -/
theorem IsReductiveLaurent.add_nonneg {L₁ L₂ : LaurentPoly2}
    (h₁ : IsReductiveLaurent L₁) (h₂ : IsNonnegLaurent L₂) : IsReductiveLaurent (L₁ + L₂) := by
  obtain ⟨hnn₁, p, hp, hp1, hp2, hne⟩ := h₁
  exact ⟨hnn₁.add h₂, p, hnn₁.mem_support_add_left h₂ hp, hp1, hp2, hne⟩

/-- Symmetric version of Lemma 4.4(1). -/
theorem IsReductiveLaurent.nonneg_add {L₁ L₂ : LaurentPoly2}
    (h₁ : IsNonnegLaurent L₁) (h₂ : IsReductiveLaurent L₂) : IsReductiveLaurent (L₁ + L₂) := by
  rw [add_comm]; exact h₂.add_nonneg h₁

/-- **Lemma 4.4(2)**: The product of two reductive Laurent polynomials is reductive. -/
theorem IsReductiveLaurent.mul {L₁ L₂ : LaurentPoly2}
    (h₁ : IsReductiveLaurent L₁) (h₂ : IsReductiveLaurent L₂) : IsReductiveLaurent (L₁ * L₂) := by
  obtain ⟨hnn₁, p₁, hp₁, ha₁, hb₁, _⟩ := h₁
  obtain ⟨hnn₂, p₂, hp₂, ha₂, hb₂, hne₂⟩ := h₂
  refine ⟨hnn₁.mul hnn₂, p₁ + p₂, hnn₁.mem_support_mul hnn₂ hp₁ hp₂,
    _root_.add_nonneg ha₁ ha₂, _root_.add_nonneg hb₁ hb₂, fun heq ↦ ?_⟩
  have h1 : p₁.1 + p₂.1 = 0 := congrArg Prod.fst heq
  have h2 : p₁.2 + p₂.2 = 0 := congrArg Prod.snd heq
  exact hne₂ (Prod.ext (by omega) (by omega))

theorem IsReductiveLaurent.mul_nonneg_of_hasNonnegTerm {L₁ L₂ : LaurentPoly2}
    (h₁ : IsReductiveLaurent L₁) (h₂ : IsNonnegLaurent L₂)
    (hterm : ∃ p ∈ L₂.coeff.support, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    IsReductiveLaurent (L₁ * L₂) := by
  obtain ⟨hnn₁, p₁, hp₁, ha₁, hb₁, hne₁⟩ := h₁
  obtain ⟨p₂, hp₂, ha₂, hb₂⟩ := hterm
  refine ⟨hnn₁.mul h₂, p₁ + p₂, hnn₁.mem_support_mul h₂ hp₁ hp₂,
    _root_.add_nonneg ha₁ ha₂, _root_.add_nonneg hb₁ hb₂, fun heq ↦ ?_⟩
  have h1 : p₁.1 + p₂.1 = 0 := congrArg Prod.fst heq
  have h2 : p₁.2 + p₂.2 = 0 := congrArg Prod.snd heq
  exact hne₁ (Prod.ext (by omega) (by omega))

theorem IsReductiveLaurent.mul_nonneg_of_coeff_zero_pos {L₁ L₂ : LaurentPoly2}
    (h₁ : IsReductiveLaurent L₁) (h₂ : IsNonnegLaurent L₂) (h0 : 0 < L₂.coeff (0, 0)) :
    IsReductiveLaurent (L₁ * L₂) :=
  h₁.mul_nonneg_of_hasNonnegTerm h₂
    ⟨(0, 0), Finsupp.mem_support_iff.mpr h0.ne', le_rfl, le_rfl⟩

theorem IsReductiveLaurent.pow {L : LaurentPoly2} (hL : IsReductiveLaurent L) :
    ∀ n : ℕ, 0 < n → IsReductiveLaurent (L ^ n)
  | 0, hn => by omega
  | 1, _ => by simpa using hL
  | n + 2, _ => by
    rw [pow_succ]
    exact (hL.pow (n + 1) (Nat.succ_pos n)).mul hL

theorem IsReductiveLaurent.smul {c : ℚ} (hc : 0 < c) {L : LaurentPoly2}
    (hL : IsReductiveLaurent L) : IsReductiveLaurent (c • L) := by
  obtain ⟨hnn, p, hp, hp1, hp2, hne⟩ := hL
  refine ⟨hnn.smul hc.le, p, ?_, hp1, hp2, hne⟩
  rw [Finsupp.mem_support_iff] at hp ⊢
  simp [hc.ne', hp]

theorem isReductive_lmon_mul {u v : ℤ} {R : LaurentPoly2} (hR : IsNonnegLaurent R)
    {p : ℤ × ℤ} (hp : p ∈ R.coeff.support)
    (h1 : 0 ≤ u + p.1) (h2 : 0 ≤ v + p.2) (hne : (u + p.1, v + p.2) ≠ (0, 0)) :
    IsReductiveLaurent (lmon u v * R) :=
  ⟨(isNonnegLaurent_lmon u v).mul hR, (u, v) + p,
    (isNonnegLaurent_lmon u v).mem_support_mul hR (mem_support_lmon.mpr rfl) hp, h1, h2, hne⟩

theorem DependsOnX.add_nonneg {L₁ L₂ : LaurentPoly2}
    (hnn₁ : IsNonnegLaurent L₁) (hnn₂ : IsNonnegLaurent L₂) (hx : DependsOnX L₁) :
    DependsOnX (L₁ + L₂) :=
  let ⟨p, hp, hp1⟩ := hx; ⟨p, hnn₁.mem_support_add_left hnn₂ hp, hp1⟩

theorem DependsOnY.add_nonneg {L₁ L₂ : LaurentPoly2}
    (hnn₁ : IsNonnegLaurent L₁) (hnn₂ : IsNonnegLaurent L₂) (hy : DependsOnY L₁) :
    DependsOnY (L₁ + L₂) :=
  let ⟨p, hp, hp2⟩ := hy; ⟨p, hnn₁.mem_support_add_left hnn₂ hp, hp2⟩

/-- **Example 4.3 (general part)**: Every non-constant polynomial `f ∈ ℚ_{≥ 0}[x₁, x₂]` maps
into a reductive Laurent polynomial. -/
theorem mvPolyToLaurent_isReductiveLaurent_of_nonconst {f : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ s, 0 ≤ f.coeff s) (hnc : ∀ c : ℚ, f ≠ MvPolynomial.C c) :
    IsReductiveLaurent (mvPolyToLaurent f) := by
  have hs : ∃ s ∈ f.support, s ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hnc (f.coeff 0)
    ext s
    rw [MvPolynomial.coeff_C]
    split_ifs with hs0
    · rw [← hs0]
    · by_contra hne
      exact Ne.symm hs0 (hnone s (MvPolynomial.mem_support_iff.mpr hne))
  obtain ⟨s, hs_mem, hs_ne⟩ := hs
  refine ⟨isNonnegLaurent_mvPolyToLaurent hfnn, ((s 0 : ℤ), (s 1 : ℤ)), ?_,
    Int.natCast_nonneg _, Int.natCast_nonneg _, ?_⟩
  · rw [Finsupp.mem_support_iff, coeff_mvPolyToLaurent_nat]
    exact MvPolynomial.mem_support_iff.mp hs_mem
  · intro heq
    apply hs_ne
    ext i; fin_cases i
    · have := congrArg Prod.fst heq; simpa using this
    · have := congrArg Prod.snd heq; simpa using this

/-- Concrete Laurent polynomial for Section 4(1) (`A₁ × A₁`):
`(x₁² x₂ + x₁ x₂² + 2 x₁ + 2 x₂) / (x₁ x₂)`. -/
noncomputable def a1a1ConcreteLaurent : LaurentPoly2 :=
  lmon 1 0 + lmon 0 1 + 2 * lmon (-1) 0 + 2 * lmon 0 (-1)

/-- Concrete Laurent polynomial for Section 4(2) (`A₂`):
`(x₁² x₂ + x₁ x₂² + x₁² + x₂² + 2 x₁ + 2 x₂ + 1) / (x₁ x₂)`. -/
noncomputable def a2ConcreteLaurent : LaurentPoly2 :=
  lmon 1 0 + lmon 0 1 + lmon 1 (-1) + lmon (-1) 1 + 2 * lmon 0 (-1) + 2 * lmon (-1) 0 +
    lmon (-1) (-1)

/-- Concrete Laurent polynomial for Section 4(3) (`B₂`):
`(x₂⁴ + x₁² x₂² + 2 x₂² + x₁² + 2 x₁ + 1) / (x₁ x₂²)`. -/
noncomputable def b2ConcreteLaurent : LaurentPoly2 :=
  lmon (-1) 2 + lmon 1 0 + 2 * lmon (-1) 0 + lmon 1 (-2) + 2 * lmon 0 (-2) + lmon (-1) (-2)

/-- Concrete Laurent polynomial for Section 4(4) (`G₂`):
`(x₂⁴ + x₁ x₂³ + x₂³ + x₁² x₂ + 2 x₁ x₂ + x₁² + x₂ + 2 x₁ + 1) / (x₁ x₂²)`. -/
noncomputable def g2ConcreteLaurent : LaurentPoly2 :=
  lmon (-1) 2 + lmon 0 1 + lmon (-1) 1 + lmon 1 (-1) + 2 * lmon 0 (-1) + lmon 1 (-2) +
    lmon (-1) (-1) + 2 * lmon 0 (-2) + lmon (-1) (-2)

theorem a1a1ConcreteLaurent_def :
    a1a1ConcreteLaurent = lmon 1 0 + lmon 0 1 + 2 * lmon (-1) 0 + 2 * lmon 0 (-1) := by rfl

theorem a2ConcreteLaurent_def :
    a2ConcreteLaurent =
      lmon 1 0 + lmon 0 1 + lmon 1 (-1) + lmon (-1) 1 + 2 * lmon 0 (-1) + 2 * lmon (-1) 0 +
        lmon (-1) (-1) := by rfl

theorem b2ConcreteLaurent_def :
    b2ConcreteLaurent =
      lmon (-1) 2 + lmon 1 0 + 2 * lmon (-1) 0 + lmon 1 (-2) + 2 * lmon 0 (-2) +
        lmon (-1) (-2) := by rfl

theorem g2ConcreteLaurent_def :
    g2ConcreteLaurent =
      lmon (-1) 2 + lmon 0 1 + lmon (-1) 1 + lmon 1 (-1) + 2 * lmon 0 (-1) + lmon 1 (-2) +
        lmon (-1) (-1) + 2 * lmon 0 (-2) + lmon (-1) (-2) := by rfl

private lemma zpow_two_ratFun (x : RatFun 2) : x ^ (2 : ℤ) = x ^ 2 := by norm_cast
private lemma zpow_neg_one_ratFun (x : RatFun 2) : x ^ (-1 : ℤ) = x⁻¹ := zpow_neg_one x
private lemma zpow_neg_two_ratFun (x : RatFun 2) : x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by
  norm_num [zpow_neg]

theorem laurentToRatFun_a1a1ConcreteLaurent :
    laurentToRatFun a1a1ConcreteLaurent =
      (ratVar 0 ^ 2 * ratVar 1 + ratVar 0 * ratVar 1 ^ 2 + 2 * ratVar 0 + 2 * ratVar 1) /
        (ratVar 0 * ratVar 1) := by
  have hx0 := ratVar_ne_zero (n := 2) 0
  have hx1 := ratVar_ne_zero (n := 2) 1
  rw [a1a1ConcreteLaurent_def]
  simp only [map_add, map_mul, map_ofNat, laurentToRatFun_lmon, zpow_zero, zpow_one,
    zpow_neg_one_ratFun]
  field_simp; ring

theorem laurentToRatFun_a2ConcreteLaurent :
    laurentToRatFun a2ConcreteLaurent =
      (ratVar 0 ^ 2 * ratVar 1 + ratVar 0 * ratVar 1 ^ 2 + ratVar 0 ^ 2 + ratVar 1 ^ 2 +
          2 * ratVar 0 + 2 * ratVar 1 + 1) /
        (ratVar 0 * ratVar 1) := by
  have hx0 := ratVar_ne_zero (n := 2) 0
  have hx1 := ratVar_ne_zero (n := 2) 1
  rw [a2ConcreteLaurent_def]
  simp only [map_add, map_mul, map_ofNat, laurentToRatFun_lmon, zpow_zero, zpow_one,
    zpow_neg_one_ratFun]
  field_simp

theorem laurentToRatFun_b2ConcreteLaurent :
    laurentToRatFun b2ConcreteLaurent =
      (ratVar 1 ^ 4 + ratVar 0 ^ 2 * ratVar 1 ^ 2 + 2 * ratVar 1 ^ 2 + ratVar 0 ^ 2 +
          2 * ratVar 0 + 1) /
        (ratVar 0 * ratVar 1 ^ 2) := by
  have hx0 := ratVar_ne_zero (n := 2) 0
  have hx1 := ratVar_ne_zero (n := 2) 1
  rw [b2ConcreteLaurent_def]
  simp only [map_add, map_mul, map_ofNat, laurentToRatFun_lmon, zpow_zero, zpow_one,
    zpow_two_ratFun, zpow_neg_one_ratFun, zpow_neg_two_ratFun]
  field_simp

theorem laurentToRatFun_g2ConcreteLaurent :
    laurentToRatFun g2ConcreteLaurent =
      (ratVar 1 ^ 4 + ratVar 0 * ratVar 1 ^ 3 + ratVar 1 ^ 3 + ratVar 0 ^ 2 * ratVar 1 +
          2 * ratVar 0 * ratVar 1 + ratVar 0 ^ 2 + ratVar 1 + 2 * ratVar 0 + 1) /
        (ratVar 0 * ratVar 1 ^ 2) := by
  have hx0 := ratVar_ne_zero (n := 2) 0
  have hx1 := ratVar_ne_zero (n := 2) 1
  rw [g2ConcreteLaurent_def]
  simp only [map_add, map_mul, map_ofNat, laurentToRatFun_lmon, zpow_zero, zpow_one,
    zpow_two_ratFun, zpow_neg_one_ratFun, zpow_neg_two_ratFun]
  field_simp

private lemma isNonneg_two_mul_lmon (a b : ℤ) :
    IsNonnegLaurent ((2 : LaurentPoly2) * lmon a b) := by
  simpa using isNonnegLaurent_natCast_mul_lmon 2 a b

private lemma coeff_two_mul_lmon (a b : ℤ) (p : ℤ × ℤ) :
    ((2 : LaurentPoly2) * lmon a b).coeff p = if (a, b) = p then 2 else 0 := by
  simpa using coeff_natCast_mul_lmon 2 a b p

private lemma isReductiveLaurent_lmon_add_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hne : (a, b) ≠ (0, 0)) {R : LaurentPoly2} (hR : IsNonnegLaurent R) :
    IsReductiveLaurent (lmon a b + R) :=
  ⟨(isNonnegLaurent_lmon a b).add hR, (a, b),
    (isNonnegLaurent_lmon a b).mem_support_add_left hR (mem_support_lmon.mpr rfl), ha, hb, hne⟩

/-- **Example 4.3 (concrete parts)**: the four Section 4 Laurent polynomials are reductive and
depend on both `x₁` and `x₂`. -/
theorem concreteLaurent_isReductive :
    (IsReductiveLaurent a1a1ConcreteLaurent ∧ DependsOnX a1a1ConcreteLaurent ∧
      DependsOnY a1a1ConcreteLaurent) ∧
    (IsReductiveLaurent a2ConcreteLaurent ∧ DependsOnX a2ConcreteLaurent ∧
      DependsOnY a2ConcreteLaurent) ∧
    (IsReductiveLaurent b2ConcreteLaurent ∧ DependsOnX b2ConcreteLaurent ∧
      DependsOnY b2ConcreteLaurent) ∧
    (IsReductiveLaurent g2ConcreteLaurent ∧ DependsOnX g2ConcreteLaurent ∧
      DependsOnY g2ConcreteLaurent) := by
  have hl := isNonnegLaurent_lmon
  have hm := isNonneg_two_mul_lmon
  have h10 : ∀ R, IsNonnegLaurent R → IsReductiveLaurent (lmon 1 0 + R) := fun R hR ↦
    isReductiveLaurent_lmon_add_nonneg zero_le_one le_rfl (by decide) hR
  have h01 : ∀ R, IsNonnegLaurent R → IsReductiveLaurent (lmon 0 1 + R) := fun R hR ↦
    isReductiveLaurent_lmon_add_nonneg le_rfl zero_le_one (by decide) hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hred : IsReductiveLaurent a1a1ConcreteLaurent := by
      rw [a1a1ConcreteLaurent_def, show lmon 1 0 + lmon 0 1 + 2 * lmon (-1) 0 + 2 * lmon 0 (-1) =
          lmon 1 0 + (lmon 0 1 + 2 * lmon (-1) 0 + 2 * lmon 0 (-1)) by ring]
      exact h10 _ (((hl 0 1).add (hm (-1) 0)).add (hm 0 (-1)))
    refine ⟨hred, ⟨(1, 0), ?_, by decide⟩, ⟨(0, 1), ?_, by decide⟩⟩
    · rw [a1a1ConcreteLaurent_def, Finsupp.mem_support_iff]
      simp [coeff_two_mul_lmon]
    · rw [a1a1ConcreteLaurent_def, Finsupp.mem_support_iff]
      simp [coeff_two_mul_lmon]
  · have hred : IsReductiveLaurent a2ConcreteLaurent := by
      rw [a2ConcreteLaurent_def, show lmon 1 0 + lmon 0 1 + lmon 1 (-1) + lmon (-1) 1 +
            2 * lmon 0 (-1) + 2 * lmon (-1) 0 + lmon (-1) (-1) =
          lmon 1 0 + (lmon 0 1 + lmon 1 (-1) + lmon (-1) 1 +
            2 * lmon 0 (-1) + 2 * lmon (-1) 0 + lmon (-1) (-1)) by ring]
      exact h10 _ ((((((hl 0 1).add (hl 1 (-1))).add (hl (-1) 1)).add (hm 0 (-1))).add
        (hm (-1) 0)).add (hl (-1) (-1)))
    refine ⟨hred, ⟨(1, 0), ?_, by decide⟩, ⟨(0, 1), ?_, by decide⟩⟩
    · rw [a2ConcreteLaurent_def, Finsupp.mem_support_iff]
      simp [coeff_two_mul_lmon]
    · rw [a2ConcreteLaurent_def, Finsupp.mem_support_iff]
      simp [coeff_two_mul_lmon]
  · have hred : IsReductiveLaurent b2ConcreteLaurent := by
      rw [b2ConcreteLaurent_def, show lmon (-1) 2 + lmon 1 0 + 2 * lmon (-1) 0 + lmon 1 (-2) +
          2 * lmon 0 (-2) + lmon (-1) (-2) =
        lmon 1 0 + (lmon (-1) 2 + 2 * lmon (-1) 0 + lmon 1 (-2) + 2 * lmon 0 (-2) +
          lmon (-1) (-2)) by ring]
      exact h10 _ (((((hl (-1) 2).add (hm (-1) 0)).add (hl 1 (-2))).add
        (hm 0 (-2))).add (hl (-1) (-2)))
    refine ⟨hred, ⟨(1, 0), ?_, by decide⟩, ⟨(-1, 2), ?_, by decide⟩⟩
    · rw [b2ConcreteLaurent_def, Finsupp.mem_support_iff]
      simp [coeff_two_mul_lmon]
    · rw [b2ConcreteLaurent_def, Finsupp.mem_support_iff]
      simp [coeff_two_mul_lmon]
  · have hred : IsReductiveLaurent g2ConcreteLaurent := by
      rw [g2ConcreteLaurent_def, show lmon (-1) 2 + lmon 0 1 + lmon (-1) 1 + lmon 1 (-1) +
          2 * lmon 0 (-1) + lmon 1 (-2) + lmon (-1) (-1) + 2 * lmon 0 (-2) + lmon (-1) (-2) =
        lmon 0 1 + (lmon (-1) 2 + lmon (-1) 1 + lmon 1 (-1) + 2 * lmon 0 (-1) + lmon 1 (-2) +
          lmon (-1) (-1) + 2 * lmon 0 (-2) + lmon (-1) (-2)) by ring]
      exact h01 _ ((((((((hl (-1) 2).add (hl (-1) 1)).add (hl 1 (-1))).add
        (hm 0 (-1))).add (hl 1 (-2))).add (hl (-1) (-1))).add (hm 0 (-2))).add
        (hl (-1) (-2)))
    refine ⟨hred, ⟨(1, -1), ?_, by decide⟩, ⟨(0, 1), ?_, by decide⟩⟩
    · rw [g2ConcreteLaurent_def, Finsupp.mem_support_iff]
      simp [coeff_two_mul_lmon]
    · rw [g2ConcreteLaurent_def, Finsupp.mem_support_iff]
      simp [coeff_two_mul_lmon]

end Reductivity

/-! ### 2. Step 1: Bivariately Bounded Positive Integer Solutions & Sharp Bounds -/

section StepOne

/-- A reductive term with positive `x₁`-exponent bounds `x₁ ≤ ⌊C / c⌋` on positive integer
solutions `L(x₁, x₂) = C`. -/
theorem x₁_le_floor_of_hasPosXTerm {L : LaurentPoly2} (hnn : IsNonnegLaurent L)
    {p : ℤ × ℤ} (hp : p ∈ L.coeff.support) (hp1 : 0 < p.1) (hp2 : 0 ≤ p.2)
    {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) {C : ℚ}
    (heq : laurentEval (x₁ : ℚ) (x₂ : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
      (Nat.cast_ne_zero.mpr hx₂.ne') L = C) :
    x₁ ≤ Nat.floor (C / L.coeff p) := by
  have hc : 0 < L.coeff p :=
    lt_of_le_of_ne ((isNonnegLaurent_iff _).mp hnn p) (Finsupp.mem_support_iff.mp hp).symm
  have hx1q : (1 : ℚ) ≤ (x₁ : ℚ) := by exact_mod_cast hx₁
  have hx2q : (1 : ℚ) ≤ (x₂ : ℚ) := by exact_mod_cast hx₂
  have hpow1 : (x₁ : ℚ) ≤ (x₁ : ℚ) ^ p.1 := by
    have hk : 1 ≤ p.1.toNat := by omega
    have hp1eq : (p.1.toNat : ℤ) = p.1 := Int.toNat_of_nonneg hp1.le
    rw [← hp1eq, zpow_natCast]
    exact le_self_pow₀ hx1q (by omega)
  have hpow2 : (1 : ℚ) ≤ (x₂ : ℚ) ^ p.2 := by
    have hp2eq : (p.2.toNat : ℤ) = p.2 := Int.toNat_of_nonneg hp2
    rw [← hp2eq, zpow_natCast]
    exact one_le_pow₀ hx2q
  have hterm := laurentEval_term_le (a := (x₁ : ℚ)) (b := (x₂ : ℚ))
    (by positivity) (by positivity) hnn p
  have hle : L.coeff p * (x₁ : ℚ) ≤ C := by
    have h1 : (x₁ : ℚ) ≤ (x₁ : ℚ) ^ p.1 * (x₂ : ℚ) ^ p.2 := by
      calc (x₁ : ℚ) = (x₁ : ℚ) * 1 := (mul_one _).symm
        _ ≤ (x₁ : ℚ) ^ p.1 * (x₂ : ℚ) ^ p.2 :=
            mul_le_mul hpow1 hpow2 zero_le_one (zpow_nonneg (Nat.cast_nonneg x₁) _)
    calc L.coeff p * (x₁ : ℚ) ≤ L.coeff p * ((x₁ : ℚ) ^ p.1 * (x₂ : ℚ) ^ p.2) :=
          mul_le_mul_of_nonneg_left h1 hc.le
      _ ≤ C := heq ▸ hterm
  have hx1_div : (x₁ : ℚ) ≤ C / L.coeff p := (le_div_iff₀ hc).mpr (by linarith [hle])
  exact Nat.le_floor hx1_div

/-- Symmetric bound on `x₂` from a reductive term with positive `x₂`-exponent. -/
theorem x₂_le_floor_of_hasPosYTerm {L : LaurentPoly2} (hnn : IsNonnegLaurent L)
    {p : ℤ × ℤ} (hp : p ∈ L.coeff.support) (hp1 : 0 ≤ p.1) (hp2 : 0 < p.2)
    {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) {C : ℚ}
    (heq : laurentEval (x₁ : ℚ) (x₂ : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
      (Nat.cast_ne_zero.mpr hx₂.ne') L = C) :
    x₂ ≤ Nat.floor (C / L.coeff p) := by
  have hp' : (p.2, p.1) ∈ (swapVars L).coeff.support := by
    simpa [Finsupp.mem_support_iff] using Finsupp.mem_support_iff.mp hp
  have hnn' : IsNonnegLaurent (swapVars L) := IsNonnegLaurent.swapVars_iff.mpr hnn
  have heq' : laurentEval (x₂ : ℚ) (x₁ : ℚ) (Nat.cast_ne_zero.mpr hx₂.ne')
      (Nat.cast_ne_zero.mpr hx₁.ne') (swapVars L) = C := by
    rw [laurentEval_swapVars]; exact heq
  have hbound := x₁_le_floor_of_hasPosXTerm hnn' hp' hp2 hp1 hx₂ hx₁ heq'
  simpa using hbound

/-- Sharp bound lemma (for Corollary 4.6): any positive integer solution `(x₁, x₂)` to
`L(x₁, x₂) = C` satisfies `min x₁ x₂ ≤ ⌊C / c⌋` for the coefficient `c > 0` of any reductive
term. -/
theorem min_le_floor_of_isReductiveLaurent {L : LaurentPoly2} (hnn : IsNonnegLaurent L)
    {p : ℤ × ℤ} (hp : p ∈ L.coeff.support) (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) (hne : p ≠ (0, 0))
    {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) {C : ℚ}
    (heq : laurentEval (x₁ : ℚ) (x₂ : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
      (Nat.cast_ne_zero.mpr hx₂.ne') L = C) :
    min x₁ x₂ ≤ Nat.floor (C / L.coeff p) := by
  by_cases h1 : 0 < p.1
  · exact le_trans (min_le_left _ _) (x₁_le_floor_of_hasPosXTerm hnn hp h1 hp2 hx₁ hx₂ heq)
  · have h2 : 0 < p.2 := by
      rcases p with ⟨i, j⟩
      by_contra hj
      apply hne
      ext <;> simp at hp1 hp2 h1 hj ⊢ <;> omega
    exact le_trans (min_le_right _ _) (x₂_le_floor_of_hasPosYTerm hnn hp hp1 h2 hx₁ hx₂ heq)

/-- If the reductive term has coefficient `≥ 1` (e.g. integer coefficients),
`min x₁ x₂ ≤ ⌊C⌋`. -/
theorem min_le_floor_of_isReductiveLaurent_of_one_le {L : LaurentPoly2} (hnn : IsNonnegLaurent L)
    {p : ℤ × ℤ} (hp : p ∈ L.coeff.support) (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) (hne : p ≠ (0, 0))
    (hc1 : 1 ≤ L.coeff p) {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) {C : ℚ}
    (heq : laurentEval (x₁ : ℚ) (x₂ : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
      (Nat.cast_ne_zero.mpr hx₂.ne') L = C) :
    min x₁ x₂ ≤ Nat.floor C := by
  have hC : 0 ≤ C := heq ▸ laurentEval_nonneg (by positivity) (by positivity) hnn
  have hdiv : C / L.coeff p ≤ C := div_le_self hC hc1
  exact le_trans (min_le_floor_of_isReductiveLaurent hnn hp hp1 hp2 hne hx₁ hx₂ heq)
    (Nat.floor_mono hdiv)

/-- For fixed `a > 0`, a non-negative Laurent polynomial depending on `x₂` takes any value `C`
only finitely many times on `y ∈ ℕ_{>0}`. -/
theorem finite_pos_y_of_dependsOnY {L : LaurentPoly2} (hnn : IsNonnegLaurent L)
    (hy : DependsOnY L) {a : ℚ} (ha : 0 < a) (C : ℚ) :
    {y : ℕ | ∃ hy₀ : 0 < y,
      laurentEval a (y : ℚ) ha.ne' (Nat.cast_ne_zero.mpr hy₀.ne') L = C}.Finite := by
  classical
  let M : ℕ := L.coeff.support.sup fun p ↦ (-p.2).toNat
  let S_poly : Polynomial ℚ :=
    ∑ p ∈ L.coeff.support, Polynomial.C (L.coeff p * a ^ p.1) * Polynomial.X ^ (p.2 + M).toNat
  let P : Polynomial ℚ := S_poly - Polynomial.C C * Polynomial.X ^ M
  obtain ⟨p₀, hp₀, hp₀2⟩ := hy
  have hM : ∀ p ∈ L.coeff.support, 0 ≤ p.2 + (M : ℤ) := fun p hp ↦ by
    have hle : (-p.2).toNat ≤ M := Finset.le_sup (f := fun q : ℤ × ℤ ↦ (-q.2).toNat) hp
    omega
  let d : ℕ := (p₀.2 + M).toNat
  have hd_ne : d ≠ M := by
    have h0 := hM p₀ hp₀
    intro heq
    have : p₀.2 + (M : ℤ) = (M : ℤ) := by
      have : ((p₀.2 + M).toNat : ℤ) = (M : ℤ) := by exact_mod_cast heq
      rwa [Int.toNat_of_nonneg h0] at this
    omega
  have hP_coeff : 0 < P.coeff d := by
    have hsub_c : P.coeff d = S_poly.coeff d := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr fun h ↦ (hd_ne h).elim, sub_zero]
    rw [hsub_c]
    have hS_coeff : S_poly.coeff d =
        ∑ q ∈ L.coeff.support, if d = (q.2 + M).toNat then L.coeff q * a ^ q.1 else 0 := by
      change (Polynomial.lcoeff ℚ d) S_poly = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [hS_coeff]
    have hc₀ : 0 < L.coeff p₀ :=
      lt_of_le_of_ne ((isNonnegLaurent_iff _).mp hnn p₀) (Finsupp.mem_support_iff.mp hp₀).symm
    refine lt_of_lt_of_le (mul_pos hc₀ (zpow_pos ha p₀.1)) ?_
    have hsingle : L.coeff p₀ * a ^ p₀.1 =
        if d = (p₀.2 + M).toNat then L.coeff p₀ * a ^ p₀.1 else 0 := by simp [d]
    rw [hsingle]
    refine Finset.single_le_sum (f := fun q : ℤ × ℤ ↦
        if d = (q.2 + M).toNat then L.coeff q * a ^ q.1 else 0) (fun q _ ↦ ?_) hp₀
    split_ifs
    · exact mul_nonneg ((isNonnegLaurent_iff _).mp hnn q) (zpow_nonneg ha.le _)
    · exact le_rfl
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.coeff_zero] at hP_coeff
    exact lt_irrefl 0 hP_coeff
  have hsub : {y : ℕ | ∃ hy₀ : 0 < y,
      laurentEval a (y : ℚ) ha.ne' (Nat.cast_ne_zero.mpr hy₀.ne') L = C} ⊆
      (Nat.cast : ℕ → ℚ) ⁻¹' {r : ℚ | P.IsRoot r} := by
    rintro y ⟨hy₀, hev⟩
    change P.eval (y : ℚ) = 0
    have hyq : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy₀.ne'
    have hS_eval : S_poly.eval (y : ℚ) = laurentEval a (y : ℚ) ha.ne' hyq L * (y : ℚ) ^ M := by
      change (Polynomial.evalRingHom (y : ℚ)) S_poly = _
      rw [map_sum, laurentEval_apply_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
      have hpM : ((p.2 + M).toNat : ℤ) = p.2 + (M : ℤ) := Int.toNat_of_nonneg (hM p hp)
      rw [← zpow_natCast (y : ℚ) (p.2 + M).toNat, hpM, zpow_add₀ hyq, zpow_natCast]
      ring
    rw [Polynomial.eval_sub, hS_eval, hev, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, sub_self]
  exact (Polynomial.finite_setOfPred_isRoot hP_ne).preimage Nat.cast_injective.injOn |>.subset hsub

private lemma finite_pos_solutions_of_hasPosXTerm {L : LaurentPoly2} (hnn : IsNonnegLaurent L)
    (hx : HasPosXTerm L) (hy : DependsOnY L) (C : ℚ) :
    {p : ℕ × ℕ | ∃ (hx₁ : 0 < p.1) (hx₂ : 0 < p.2),
      laurentEval (p.1 : ℚ) (p.2 : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
        (Nat.cast_ne_zero.mpr hx₂.ne') L = C}.Finite := by
  obtain ⟨q, hq, hq1, hq2⟩ := hx
  let B : ℕ := Nat.floor (C / L.coeff q)
  have hsub : {p : ℕ × ℕ | ∃ (hx₁ : 0 < p.1) (hx₂ : 0 < p.2),
      laurentEval (p.1 : ℚ) (p.2 : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
        (Nat.cast_ne_zero.mpr hx₂.ne') L = C} ⊆
      ⋃ x₁ ∈ {n : ℕ | 0 < n ∧ n ≤ B},
        (fun x₂ ↦ (x₁, x₂)) '' {x₂ : ℕ | ∃ hx₂ : 0 < x₂,
          ∀ hx₁ : 0 < x₁, laurentEval (x₁ : ℚ) (x₂ : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
            (Nat.cast_ne_zero.mpr hx₂.ne') L = C} := by
    rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂, hev⟩
    refine Set.mem_iUnion₂.mpr ⟨x₁, ⟨hx₁, x₁_le_floor_of_hasPosXTerm hnn hq hq1 hq2 hx₁ hx₂ hev⟩,
      x₂, ⟨hx₂, fun _ ↦ hev⟩, rfl⟩
  refine Set.Finite.subset ?_ hsub
  have hfinB : ({n : ℕ | 0 < n ∧ n ≤ B}).Finite := (Set.finite_le_nat B).subset fun _ h ↦ h.2
  refine hfinB.biUnion fun x₁ hx₁ ↦ ?_
  rw [Set.mem_ofPred_eq] at hx₁
  have hx₁_pos : 0 < x₁ := hx₁.1
  refine Set.Finite.image _ ?_
  have hfy := finite_pos_y_of_dependsOnY hnn hy (a := (x₁ : ℚ)) (by exact_mod_cast hx₁_pos) C
  exact hfy.subset fun x₂ ⟨hx₂, hfor⟩ ↦ ⟨hx₂, hfor hx₁_pos⟩

/-- **Theorem 4.5 Step 1**: Every reductive bivariate Laurent polynomial depending on both `x₁`
and `x₂` has only finitely many positive integer solutions to `L(x₁, x₂) = C`. -/
theorem finite_pos_solutions_of_isReductiveLaurent {L : LaurentPoly2}
    (hred : IsReductiveLaurent L) (hx : DependsOnX L) (hy : DependsOnY L) (C : ℚ) :
    {p : ℕ × ℕ | ∃ (hx₁ : 0 < p.1) (hx₂ : 0 < p.2),
      laurentEval (p.1 : ℚ) (p.2 : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
        (Nat.cast_ne_zero.mpr hx₂.ne') L = C}.Finite := by
  rcases hred.hasPosXTerm_or_hasPosYTerm with hposX | hposY
  · exact finite_pos_solutions_of_hasPosXTerm hred.isNonnegLaurent hposX hy C
  · have hfin := finite_pos_solutions_of_hasPosXTerm
      (IsNonnegLaurent.swapVars_iff.mpr hred.isNonnegLaurent)
      (hasPosYTerm_iff_swapVars.mp hposY) (dependsOnX_iff_swapVars.mp hx) C
    refine (hfin.image Prod.swap).subset ?_
    rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂, hev⟩
    refine ⟨(x₂, x₁), ⟨hx₂, hx₁, ?_⟩, rfl⟩
    rw [laurentEval_swapVars]; exact hev

end StepOne

end Papers.arxiv_2501_09435
