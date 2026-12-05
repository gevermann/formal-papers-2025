module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Invariant-Based
   Cryptography: Toward a General Framework", arXiv:2505.08115,
   https://arxiv.org/abs/2505.08115. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Symmetric Discriminant-Based Scheme and Session Modes

This module formalizes Section 1 ("Symmetric Discriminant-Based Scheme", `main.tex:76-174`) and
Section 2 ("Session Modes with Invariant Reuse", `main.tex:175-256`) of Stanislav Semenov,
*Invariant-Based Cryptography: Toward a General Framework* (`arXiv:2505.08115`), formulated over
arbitrary commutative rings and integral domains (covering prime fields `ZMod M`, composite modular
rings, and finite field extensions as discussed in Section 4, `main.tex:400-460`).

## Main definitions

* `Papers.arxiv_2505_08115.cubicFromRoots`: the monic cubic polynomial
  `P(x) = (x - a₁)(x - a₂)(x - a₃)` as a `Cubic R`.
* `Papers.arxiv_2505_08115.discriminantCandidates`: the set of candidate hidden roots `x`
  satisfying `Δ(x, a₂, a₃) = D`.
* `Papers.arxiv_2505_08115.shiftedCubicPoly`: the shifted cubic `(x + t - a₁)(x + t - a₂)(x + t -
  a₃) - y` whose roots are candidate secret offsets `h`.
* `Papers.arxiv_2505_08115.DiscriminantScheme`: the Section 1 symmetric discriminant scheme,
  together with Alice's generation and Bob's integrity verification and candidate recovery.
* `Papers.arxiv_2505_08115.DerivedInvariantScheme`: the Section 2.1 derived-invariant session
  mode (`D = H_inv(S, z)`).
* `Papers.arxiv_2505_08115.sharedRootStreamEval`: the Section 2.2 shared-root streaming phase.

## Main results

* `Papers.arxiv_2505_08115.cubicFromRoots_discr`: explicit formula
  `Δ(P) = ((a₁ - a₂)(a₁ - a₃)(a₂ - a₃))²`, together with vanishing iff repeated roots, full `S₃`
  permutation invariance, and translation invariance (`main.tex:78`).
* `Papers.arxiv_2505_08115.mem_discriminantCandidates_iff` and
  `Papers.arxiv_2505_08115.ncard_discriminantCandidates_le_four`: exact algebraic
  characterization of the discriminant recovery equation `Δ(x, a₂, a₃) = D`, yielding at most 4
  candidates in any integral domain (plus a concrete 4-candidate witness over `ZMod 13`, refining
  the informal remark "typically yields up to two valid candidates" at `main.tex:145`).
* `Papers.arxiv_2505_08115.ncard_shiftedRoots_le_three` and
  `Papers.arxiv_2505_08115.DiscriminantScheme.completeness`: completeness of Bob's recovery and
  unique authenticated recovery when `H_auth` has no collision on recovered candidates.
* `Papers.arxiv_2505_08115.DerivedInvariantScheme.completeness` and
  `Papers.arxiv_2505_08115.sharedRootMode_correctness`: correctness of the Section 2 session
  modes.
-/

public section

namespace Papers.arxiv_2505_08115

open Polynomial

section CubicDiscriminant

variable {R : Type*} [CommRing R]

/-- The monic cubic polynomial `P(x) = (x - a₁)(x - a₂)(x - a₃)` encoded as a `Cubic R`
(`main.tex:110-113`). -/
def cubicFromRoots (a₁ a₂ a₃ : R) : Cubic R :=
  ⟨1, -(a₁ + a₂ + a₃), a₁ * a₂ + a₁ * a₃ + a₂ * a₃, -(a₁ * a₂ * a₃)⟩

/-- Converting `cubicFromRoots a₁ a₂ a₃` to a polynomial yields `(X - C a₁)(X - C a₂)(X - C a₃)`. -/
theorem cubicFromRoots_toPoly (a₁ a₂ a₃ : R) :
    (cubicFromRoots a₁ a₂ a₃).toPoly = (X - C a₁) * (X - C a₂) * (X - C a₃) := by
  have h := Cubic.C_mul_prod_X_sub_C_eq (w := (1 : R)) (x := a₁) (y := a₂) (z := a₃)
  simpa [cubicFromRoots] using h.symm

/-- Evaluating `cubicFromRoots a₁ a₂ a₃` at `x` gives `(x - a₁)(x - a₂)(x - a₃)`. -/
theorem cubicFromRoots_eval (a₁ a₂ a₃ x : R) :
    (cubicFromRoots a₁ a₂ a₃).toPoly.eval x = (x - a₁) * (x - a₂) * (x - a₃) := by
  rw [cubicFromRoots_toPoly]
  simp

/-- The polynomial `cubicFromRoots a₁ a₂ a₃` is monic. -/
theorem cubicFromRoots_monic (a₁ a₂ a₃ : R) :
    (cubicFromRoots a₁ a₂ a₃).toPoly.Monic := by
  rw [cubicFromRoots_toPoly]
  exact ((monic_X_sub_C a₁).mul (monic_X_sub_C a₂)).mul (monic_X_sub_C a₃)

/-- The discriminant of `P(x) = (x - a₁)(x - a₂)(x - a₃)` equals
`((a₁ - a₂)(a₁ - a₃)(a₂ - a₃))²` over any commutative ring (`main.tex:78, 117`). -/
theorem cubicFromRoots_discr (a₁ a₂ a₃ : R) :
    (cubicFromRoots a₁ a₂ a₃).discr = ((a₁ - a₂) * (a₁ - a₃) * (a₂ - a₃)) ^ 2 := by
  simp only [cubicFromRoots, Cubic.discr]
  ring

/-- Over an integral domain, the discriminant of `cubicFromRoots a₁ a₂ a₃` vanishes if and only if
two roots coincide (`main.tex:78`). -/
theorem cubicFromRoots_discr_eq_zero_iff [IsDomain R] (a₁ a₂ a₃ : R) :
    (cubicFromRoots a₁ a₂ a₃).discr = 0 ↔ a₁ = a₂ ∨ a₁ = a₃ ∨ a₂ = a₃ := by
  rw [cubicFromRoots_discr, sq_eq_zero_iff, mul_eq_zero, mul_eq_zero,
    sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]

/-- Over an integral domain, the discriminant is nonzero if and only if the three roots are
pairwise distinct (`main.tex:78, 107`). -/
theorem cubicFromRoots_discr_ne_zero_iff [IsDomain R] (a₁ a₂ a₃ : R) :
    (cubicFromRoots a₁ a₂ a₃).discr ≠ 0 ↔ a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ := by
  rw [ne_eq, cubicFromRoots_discr_eq_zero_iff]
  push Not
  rfl

/-- The cubic discriminant is invariant under swapping the first two roots. -/
theorem cubicFromRoots_discr_swap₁₂ (a₁ a₂ a₃ : R) :
    (cubicFromRoots a₂ a₁ a₃).discr = (cubicFromRoots a₁ a₂ a₃).discr := by
  rw [cubicFromRoots_discr, cubicFromRoots_discr]
  ring

/-- The cubic discriminant is invariant under swapping the last two roots. -/
theorem cubicFromRoots_discr_swap₂₃ (a₁ a₂ a₃ : R) :
    (cubicFromRoots a₁ a₃ a₂).discr = (cubicFromRoots a₁ a₂ a₃).discr := by
  rw [cubicFromRoots_discr, cubicFromRoots_discr]
  ring

/-- The cubic discriminant is invariant under all permutations of the three roots
(`main.tex:78`). -/
theorem cubicFromRoots_discr_perm (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → R) :
    (cubicFromRoots (a (σ 0)) (a (σ 1)) (a (σ 2))).discr =
      (cubicFromRoots (a 0) (a 1) (a 2)).discr := by
  have hmem : ∀ i j : Fin 3, i ≠ j → σ i ≠ σ j := fun _ _ h ↦ σ.injective.ne h
  have h01 := hmem 0 1 (by decide)
  have h02 := hmem 0 2 (by decide)
  have h12 := hmem 1 2 (by decide)
  generalize σ 0 = i0, σ 1 = i1, σ 2 = i2 at h01 h02 h12
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
    simp_all [cubicFromRoots_discr] <;> ring

/-- The cubic discriminant is invariant under simultaneous root translations
`(a₁, a₂, a₃) ↦ (a₁ + c, a₂ + c, a₃ + c)` (`main.tex:78`). -/
theorem cubicFromRoots_discr_translate (a₁ a₂ a₃ c : R) :
    (cubicFromRoots (a₁ + c) (a₂ + c) (a₃ + c)).discr =
      (cubicFromRoots a₁ a₂ a₃).discr := by
  rw [cubicFromRoots_discr, cubicFromRoots_discr]
  ring

/-- The cubic discriminant scales by `u ^ 6` under root dilation
`(a₁, a₂, a₃) ↦ (u a₁, u a₂, u a₃)`. -/
theorem cubicFromRoots_discr_scale (a₁ a₂ a₃ u : R) :
    (cubicFromRoots (u * a₁) (u * a₂) (u * a₃)).discr =
      u ^ 6 * (cubicFromRoots a₁ a₂ a₃).discr := by
  rw [cubicFromRoots_discr, cubicFromRoots_discr]
  ring

/-! ### Discriminant root recovery (`main.tex:141-145`) -/

/-- The set of candidate values for the hidden root `a₁` satisfying `Δ(x, a₂, a₃) = D`
(`main.tex:141-145`). -/
def discriminantCandidates (a₂ a₃ D : R) : Set R :=
  { x : R | (cubicFromRoots x a₂ a₃).discr = D }

/-- The true root `a₁` always belongs to `discriminantCandidates a₂ a₃ (Δ(a₁, a₂, a₃))`. -/
theorem mem_discriminantCandidates_self (a₁ a₂ a₃ : R) :
    a₁ ∈ discriminantCandidates a₂ a₃ (cubicFromRoots a₁ a₂ a₃).discr :=
  Set.mem_ofPred_eq.mpr rfl

/-- The reflection `a₂ + a₃ - a₁` of `a₁` across the midpoint of `a₂` and `a₃` always yields the
same discriminant. -/
theorem mem_discriminantCandidates_reflect (a₁ a₂ a₃ : R) :
    a₂ + a₃ - a₁ ∈ discriminantCandidates a₂ a₃ (cubicFromRoots a₁ a₂ a₃).discr := by
  change (cubicFromRoots (a₂ + a₃ - a₁) a₂ a₃).discr = (cubicFromRoots a₁ a₂ a₃).discr
  rw [cubicFromRoots_discr, cubicFromRoots_discr]
  ring

/-- Exact algebraic characterization of candidate hidden roots `x` satisfying
`Δ(x, a₂, a₃) = Δ(a₁, a₂, a₃)` over an integral domain with `a₂ ≠ a₃`: either `x = a₁`,
`x = a₂ + a₃ - a₁`, or `(x - a₂)(x - a₃) = -(a₁ - a₂)(a₁ - a₃)`. -/
theorem mem_discriminantCandidates_iff [IsDomain R] {a₁ a₂ a₃ x : R} (h23 : a₂ ≠ a₃) :
    x ∈ discriminantCandidates a₂ a₃ (cubicFromRoots a₁ a₂ a₃).discr ↔
      x = a₁ ∨ x = a₂ + a₃ - a₁ ∨ (x - a₂) * (x - a₃) = -((a₁ - a₂) * (a₁ - a₃)) := by
  change (cubicFromRoots x a₂ a₃).discr = (cubicFromRoots a₁ a₂ a₃).discr ↔ _
  rw [cubicFromRoots_discr, cubicFromRoots_discr, sq_eq_sq_iff_eq_or_eq_neg]
  have hsub : a₂ - a₃ ≠ 0 := sub_ne_zero.mpr h23
  constructor
  · rintro (hpos | hneg)
    · have hmul : (x - a₂) * (x - a₃) = (a₁ - a₂) * (a₁ - a₃) :=
        mul_right_cancel₀ hsub hpos
      have hfac : (x - a₁) * (x - (a₂ + a₃ - a₁)) = 0 := by
        linear_combination hmul
      rcases mul_eq_zero.mp hfac with hx1 | hx2
      · exact Or.inl (sub_eq_zero.mp hx1)
      · exact Or.inr (Or.inl (sub_eq_zero.mp hx2))
    · have hmul : (x - a₂) * (x - a₃) = -((a₁ - a₂) * (a₁ - a₃)) := by
        apply mul_right_cancel₀ hsub
        linear_combination hneg
      exact Or.inr (Or.inr hmul)
  · rintro (rfl | rfl | hneg)
    · exact Or.inl rfl
    · left
      ring
    · right
      linear_combination (a₂ - a₃) * hneg

/-- The degree-4 polynomial in `x` whose roots are precisely `discriminantCandidates a₂ a₃ D`. -/
noncomputable def discriminantRecoveryPoly (a₂ a₃ D : R) : R[X] :=
  C ((a₂ - a₃) ^ 2) * ((X - C a₂) ^ 2 * (X - C a₃) ^ 2) - C D

/-- Evaluating `discriminantRecoveryPoly a₂ a₃ D` at `x` gives `Δ(x, a₂, a₃) - D`. -/
theorem discriminantRecoveryPoly_eval (a₂ a₃ D x : R) :
    (discriminantRecoveryPoly a₂ a₃ D).eval x = (cubicFromRoots x a₂ a₃).discr - D := by
  simp only [discriminantRecoveryPoly, cubicFromRoots_discr, eval_sub, eval_mul, eval_pow,
    eval_C, eval_X]
  ring

/-- A point `x` lies in `discriminantCandidates a₂ a₃ D` if and only if it is a root of
`discriminantRecoveryPoly a₂ a₃ D`. -/
theorem mem_discriminantCandidates_iff_isRoot (a₂ a₃ D x : R) :
    x ∈ discriminantCandidates a₂ a₃ D ↔ (discriminantRecoveryPoly a₂ a₃ D).IsRoot x := by
  simp [discriminantCandidates, IsRoot, discriminantRecoveryPoly_eval, sub_eq_zero]

/-- When `a₂ ≠ a₃` in an integral domain, `discriminantRecoveryPoly a₂ a₃ D` is nonzero and has
degree 4. -/
theorem discriminantRecoveryPoly_natDegree [IsDomain R] {a₂ a₃ : R} (D : R) (h23 : a₂ ≠ a₃) :
    (discriminantRecoveryPoly a₂ a₃ D).natDegree = 4 ∧
      discriminantRecoveryPoly a₂ a₃ D ≠ 0 := by
  have h23sq : (a₂ - a₃) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr h23)
  have hmon₂ : ((X - C a₂) ^ 2).Monic := (monic_X_sub_C a₂).pow 2
  have hmon₃ : ((X - C a₃) ^ 2).Monic := (monic_X_sub_C a₃).pow 2
  have hdeg_mon : ((X - C a₂) ^ 2 * (X - C a₃) ^ 2).natDegree = 4 := by
    rw [hmon₂.natDegree_mul' hmon₃.ne_zero,
      (monic_X_sub_C a₂).natDegree_pow, (monic_X_sub_C a₃).natDegree_pow,
      natDegree_X_sub_C, natDegree_X_sub_C]
  have hdeg_lead : (C ((a₂ - a₃) ^ 2) * ((X - C a₂) ^ 2 * (X - C a₃) ^ 2)).natDegree = 4 := by
    rw [natDegree_C_mul h23sq, hdeg_mon]
  have hdeg_lt : (C D).natDegree <
      (C ((a₂ - a₃) ^ 2) * ((X - C a₂) ^ 2 * (X - C a₃) ^ 2)).natDegree := by
    rw [natDegree_C, hdeg_lead]
    decide
  have hdeg : (discriminantRecoveryPoly a₂ a₃ D).natDegree = 4 := by
    unfold discriminantRecoveryPoly
    rw [natDegree_sub_eq_left_of_natDegree_lt hdeg_lt, hdeg_lead]
  refine ⟨hdeg, ?_⟩
  intro h0
  rw [h0, natDegree_zero] at hdeg
  omega

/-- Over any integral domain (including any prime field `ZMod M` or finite field `𝔽_{p^n}`), the
discriminant recovery equation `Δ(x, a₂, a₃) = D` with `a₂ ≠ a₃` has finitely many solutions, and
at most 4 solutions. -/
theorem finite_and_ncard_discriminantCandidates_le_four [IsDomain R]
    {a₂ a₃ : R} (D : R) (h23 : a₂ ≠ a₃) :
    (discriminantCandidates a₂ a₃ D).Finite ∧
      (discriminantCandidates a₂ a₃ D).ncard ≤ 4 := by
  classical
  have ⟨hdeg, hne⟩ := discriminantRecoveryPoly_natDegree D h23
  have hsub : discriminantCandidates a₂ a₃ D ⊆
      ((discriminantRecoveryPoly a₂ a₃ D).roots.toFinset : Set R) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne]
    exact (mem_discriminantCandidates_iff_isRoot a₂ a₃ D x).mp hx
  have hfin : (discriminantCandidates a₂ a₃ D).Finite :=
    (Finset.finite_toSet _).subset hsub
  refine ⟨hfin, ?_⟩
  calc
    (discriminantCandidates a₂ a₃ D).ncard
      ≤ (((discriminantRecoveryPoly a₂ a₃ D).roots.toFinset : Set R)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (discriminantRecoveryPoly a₂ a₃ D).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ (discriminantRecoveryPoly a₂ a₃ D).roots.card := Multiset.toFinset_card_le _
    _ ≤ (discriminantRecoveryPoly a₂ a₃ D).natDegree := Polynomial.card_roots' _
    _ = 4 := hdeg

/-- Concrete sharpness witness over the prime field `ZMod 13`: for `a₂ = 0`, `a₃ = 2`, and
`D = Δ(5, 0, 2) = 3 ≠ 0`, all four distinct elements `5, 6, 9, 10 : ZMod 13` (each distinct from
`0` and `2`) satisfy `Δ(a₁, 0, 2) = 3`. This refines the informal remark at `main.tex:145` that
solving `Δ(a₁, a₂, a₃) = D` "typically yields up to two valid candidates": the exact algebraic
upper bound is 4. -/
theorem exists_four_discriminantCandidates_zmod13 :
    let a₂ : ZMod 13 := 0
    let a₃ : ZMod 13 := 2
    let D : ZMod 13 := (cubicFromRoots (5 : ZMod 13) a₂ a₃).discr
    D ≠ 0 ∧
      ({(5 : ZMod 13), 6, 9, 10} : Finset (ZMod 13)).card = 4 ∧
      ∀ a₁ ∈ ({(5 : ZMod 13), 6, 9, 10} : Finset (ZMod 13)),
        a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₁ ∈ discriminantCandidates a₂ a₃ D := by
  dsimp only [discriminantCandidates, Set.mem_ofPred_eq]
  decide

/-! ### Shifted cubic recovery (`main.tex:152-165`) -/

/-- The monic cubic polynomial `P(t + X) - y` whose roots are Bob's candidate offsets `h`
(`main.tex:152-158`). -/
noncomputable def shiftedCubicPoly (a₁ a₂ a₃ t y : R) : R[X] :=
  (X + C t - C a₁) * (X + C t - C a₂) * (X + C t - C a₃) - C y

/-- Evaluating `shiftedCubicPoly a₁ a₂ a₃ t y` at `h` gives `P(t + h) - y`. -/
theorem shiftedCubicPoly_eval (a₁ a₂ a₃ t y h : R) :
    (shiftedCubicPoly a₁ a₂ a₃ t y).eval h =
      (cubicFromRoots a₁ a₂ a₃).toPoly.eval (t + h) - y := by
  simp only [shiftedCubicPoly, cubicFromRoots_eval, eval_sub, eval_mul, eval_add, eval_X, eval_C]
  ring

/-- `shiftedCubicPoly a₁ a₂ a₃ t y` is monic of degree 3 over any nontrivial commutative ring. -/
theorem shiftedCubicPoly_monic_and_natDegree [Nontrivial R] (a₁ a₂ a₃ t y : R) :
    (shiftedCubicPoly a₁ a₂ a₃ t y).Monic ∧ (shiftedCubicPoly a₁ a₂ a₃ t y).natDegree = 3 := by
  have hlin (a : R) : (X + C t - C a).Monic ∧ (X + C t - C a).natDegree = 1 := by
    have heq : X + C t - C a = X - C (a - t) := by
      simp [map_sub]
      ring
    rw [heq]
    exact ⟨monic_X_sub_C _, natDegree_X_sub_C _⟩
  have hprod_mon : ((X + C t - C a₁) * (X + C t - C a₂) * (X + C t - C a₃)).Monic :=
    ((hlin a₁).1.mul (hlin a₂).1).mul (hlin a₃).1
  have hprod_deg : ((X + C t - C a₁) * (X + C t - C a₂) * (X + C t - C a₃)).natDegree = 3 := by
    rw [((hlin a₁).1.mul (hlin a₂).1).natDegree_mul' (hlin a₃).1.ne_zero,
      (hlin a₁).1.natDegree_mul' (hlin a₂).1.ne_zero,
      (hlin a₁).2, (hlin a₂).2, (hlin a₃).2]
  have hlt : (C y).natDegree <
      ((X + C t - C a₁) * (X + C t - C a₂) * (X + C t - C a₃)).natDegree := by
    rw [natDegree_C, hprod_deg]
    decide
  refine ⟨?_, ?_⟩
  · unfold shiftedCubicPoly
    exact hprod_mon.sub_of_left (degree_lt_degree hlt)
  · unfold shiftedCubicPoly
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hprod_deg]

/-- For fixed `a₁, a₂, a₃, t, y` in an integral domain, the shifted cubic equation `P(t + h) = y`
has finitely many solutions `h`, and at most 3 solutions (`main.tex:152-158`). -/
theorem finite_and_ncard_shiftedRoots_le_three [IsDomain R] (a₁ a₂ a₃ t y : R) :
    { h : R | (cubicFromRoots a₁ a₂ a₃).toPoly.eval (t + h) = y }.Finite ∧
      { h : R | (cubicFromRoots a₁ a₂ a₃).toPoly.eval (t + h) = y }.ncard ≤ 3 := by
  classical
  have ⟨hmon, hdeg⟩ := shiftedCubicPoly_monic_and_natDegree a₁ a₂ a₃ t y
  have hsub : { h : R | (cubicFromRoots a₁ a₂ a₃).toPoly.eval (t + h) = y } ⊆
      ((shiftedCubicPoly a₁ a₂ a₃ t y).roots.toFinset : Set R) := by
    intro h hh
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hmon.ne_zero, IsRoot,
      shiftedCubicPoly_eval, Set.mem_ofPred_eq.mp hh, sub_self]
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  calc
    { h : R | (cubicFromRoots a₁ a₂ a₃).toPoly.eval (t + h) = y }.ncard
      ≤ (((shiftedCubicPoly a₁ a₂ a₃ t y).roots.toFinset : Set R)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (shiftedCubicPoly a₁ a₂ a₃ t y).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ (shiftedCubicPoly a₁ a₂ a₃ t y).roots.card := Multiset.toFinset_card_le _
    _ ≤ (shiftedCubicPoly a₁ a₂ a₃ t y).natDegree := Polynomial.card_roots' _
    _ = 3 := hdeg

/-- Rational-to-field conversion used to interpret `t(S, z) ∈ ℚ` in `ZMod M` or any field `K`
(`main.tex:90, 102`). -/
def ratEvalPoint {K : Type*} [Field K] (q : ℚ) : K :=
  (q.num : K) / (q.den : K)

/-- `ratEvalPoint q` agrees with the canonical rational cast `(q : K)`. -/
theorem ratEvalPoint_eq_cast {K : Type*} [Field K] (q : ℚ) :
    ratEvalPoint (K := K) q = (q : K) := by
  rw [ratEvalPoint, Rat.cast_def]

end CubicDiscriminant

/-! ### Section 1: Symmetric Discriminant-Based Scheme (`main.tex:84-165`) -/

section Protocol

/-- Public parameters of the Section 1 symmetric discriminant-based scheme over a commutative ring
`R` (`main.tex:84-95`). In the prime-field instantiation, `R = ZMod M`, `Secret = Fin 256 → Bool`,
and `Nonce = Fin 256 → Bool`. -/
@[ext]
structure DiscriminantScheme (Secret Nonce R : Type*) [CommRing R] where
  /-- Shared evaluation point derivation `t = t(S, z)` (`main.tex:90, 102`). -/
  evalPoint : Secret → Nonce → R
  /-- Integrity binding hash `H_check = H(S, z, a₂, a₃, D, y)` (`main.tex:119`). -/
  hashCheck : Secret → Nonce → R → R → R → R → R
  /-- Optional second-level authentication hash `H_auth = H(S, z, h)` (`main.tex:120`). -/
  hashAuth : Secret → Nonce → R → R

/-- A message transmitted from Alice to Bob in the Section 1 discriminant scheme
(`main.tex:123-127`). -/
@[ext]
structure DiscriminantMessage (Nonce R : Type*) where
  /-- First transmitted cubic root `a₂`. -/
  a₂ : R
  /-- Second transmitted cubic root `a₃`. -/
  a₃ : R
  /-- Cubic discriminant `D = Δ(P)`. -/
  D : R
  /-- Shifted cubic evaluation `y = P(t + h)`. -/
  y : R
  /-- Session nonce `z`. -/
  z : Nonce
  /-- Integrity binding tag `H_check`. -/
  hCheck : R
  /-- Optional authentication tag `H_auth` for disambiguating candidate offsets `h`. -/
  hAuth : Option R

variable {Secret Nonce R : Type*} [CommRing R]

/-- Alice's generation procedure (`main.tex:97-128`): constructs `P(x) = (x - a₁)(x - a₂)(x - a₃)`,
computes `D = Δ(P)`, `y = P(t + h)`, `H_check`, and optional `H_auth`. -/
def DiscriminantScheme.aliceGenerate (scheme : DiscriminantScheme Secret Nonce R)
    (S : Secret) (z : Nonce) (h a₁ a₂ a₃ : R) (includeAuth : Bool) :
    DiscriminantMessage Nonce R :=
  let t := scheme.evalPoint S z
  let D := (cubicFromRoots a₁ a₂ a₃).discr
  let y := (t + h - a₁) * (t + h - a₂) * (t + h - a₃)
  { a₂ := a₂
    a₃ := a₃
    D := D
    y := y
    z := z
    hCheck := scheme.hashCheck S z a₂ a₃ D y
    hAuth := if includeAuth then some (scheme.hashAuth S z h) else none }

/-- The transmitted shifted evaluation `msg.y` in `aliceGenerate` equals `P(t + h)`. -/
theorem DiscriminantScheme.aliceGenerate_y_eq_eval (scheme : DiscriminantScheme Secret Nonce R)
    (S : Secret) (z : Nonce) (h a₁ a₂ a₃ : R) (includeAuth : Bool) :
    (scheme.aliceGenerate S z h a₁ a₂ a₃ includeAuth).y =
      (cubicFromRoots a₁ a₂ a₃).toPoly.eval (scheme.evalPoint S z + h) :=
  (cubicFromRoots_eval a₁ a₂ a₃ (scheme.evalPoint S z + h)).symm

/-- Bob's integrity check `H(S, z, a₂, a₃, D, y) = H_check` (`main.tex:135-139`). -/
def DiscriminantScheme.bobIntegrityValid (scheme : DiscriminantScheme Secret Nonce R)
    (S : Secret) (msg : DiscriminantMessage Nonce R) : Prop :=
  scheme.hashCheck S msg.z msg.a₂ msg.a₃ msg.D msg.y = msg.hCheck

/-- Bob's set of algebraically valid recovered offsets `h` before optional `H_auth` filtering
(`main.tex:141-164`). -/
def DiscriminantScheme.bobRecoverCandidates (scheme : DiscriminantScheme Secret Nonce R)
    (S : Secret) (msg : DiscriminantMessage Nonce R) : Set R :=
  { h : R | scheme.bobIntegrityValid S msg ∧
      ∃ a₁ ∈ discriminantCandidates msg.a₂ msg.a₃ msg.D,
        (cubicFromRoots a₁ msg.a₂ msg.a₃).toPoly.eval (scheme.evalPoint S msg.z + h) = msg.y }

/-- Bob's set of authenticated candidate offsets `h`, applying `H(S, z, h) = H_auth` when `H_auth`
is present (`main.tex:159-164`). -/
def DiscriminantScheme.bobRecoverAuthCandidates (scheme : DiscriminantScheme Secret Nonce R)
    (S : Secret) (msg : DiscriminantMessage Nonce R) : Set R :=
  { h ∈ scheme.bobRecoverCandidates S msg |
      match msg.hAuth with
      | none => True
      | some tag => scheme.hashAuth S msg.z h = tag }

/-- **Completeness of the Section 1 discriminant scheme (`main.tex:97-165`)**: an honestly generated
message passes Bob's integrity check and recovers Alice's hidden root `a₁` and secret offset `h`
among the valid authenticated candidates. -/
theorem DiscriminantScheme.completeness (scheme : DiscriminantScheme Secret Nonce R)
    (S : Secret) (z : Nonce) (h a₁ a₂ a₃ : R) (includeAuth : Bool) :
    let msg := scheme.aliceGenerate S z h a₁ a₂ a₃ includeAuth
    scheme.bobIntegrityValid S msg ∧
      a₁ ∈ discriminantCandidates msg.a₂ msg.a₃ msg.D ∧
      h ∈ scheme.bobRecoverCandidates S msg ∧
      h ∈ scheme.bobRecoverAuthCandidates S msg := by
  have heval : (cubicFromRoots a₁ a₂ a₃).toPoly.eval (scheme.evalPoint S z + h) =
      (scheme.aliceGenerate S z h a₁ a₂ a₃ includeAuth).y :=
    (scheme.aliceGenerate_y_eq_eval S z h a₁ a₂ a₃ includeAuth).symm
  dsimp only [aliceGenerate, bobIntegrityValid, bobRecoverCandidates,
    bobRecoverAuthCandidates] at heval ⊢
  refine ⟨rfl, rfl, ⟨rfl, a₁, rfl, heval⟩, ⟨⟨rfl, a₁, rfl, heval⟩, ?_⟩⟩
  cases includeAuth <;> simp

/-- **Unique disambiguation with `H_auth` (`main.tex:159-163`)**: when `H_auth` is included and
has no collision with `h` on the algebraic candidate set, Bob's authenticated recovery set is
the singleton `{h}`. -/
theorem DiscriminantScheme.unique_auth_recovery (scheme : DiscriminantScheme Secret Nonce R)
    (S : Secret) (z : Nonce) (h a₁ a₂ a₃ : R)
    (hNoColl : ∀ h' ∈ scheme.bobRecoverCandidates S (scheme.aliceGenerate S z h a₁ a₂ a₃ true),
      scheme.hashAuth S z h' = scheme.hashAuth S z h → h' = h) :
    scheme.bobRecoverAuthCandidates S (scheme.aliceGenerate S z h a₁ a₂ a₃ true) = {h} := by
  ext h'
  constructor
  · rintro ⟨hh', htag⟩
    exact hNoColl h' hh' htag
  · intro heq
    rw [Set.mem_singleton_iff] at heq
    subst heq
    exact (scheme.completeness S z h' a₁ a₂ a₃ true).2.2.2

/-- Over any integral domain, Bob's unauthenticated recovery set is finite and has cardinality at
most 12 whenever `a₂ ≠ a₃` (at most 4 discriminant root candidates `a₁`, each yielding at most 3
cubic offset roots `h`). -/
theorem DiscriminantScheme.finite_and_ncard_bobRecoverCandidates_le_twelve [IsDomain R]
    (scheme : DiscriminantScheme Secret Nonce R)
    (S : Secret) (msg : DiscriminantMessage Nonce R) (h23 : msg.a₂ ≠ msg.a₃) :
    (scheme.bobRecoverCandidates S msg).Finite ∧
      (scheme.bobRecoverCandidates S msg).ncard ≤ 12 := by
  classical
  have ⟨hrootFin, hrootCard⟩ := finite_and_ncard_discriminantCandidates_le_four msg.D h23
  let rootFinset : Finset R := hrootFin.toFinset
  let offsetFinset : R → Finset R := fun a₁ ↦
    (finite_and_ncard_shiftedRoots_le_three a₁ msg.a₂ msg.a₃
      (scheme.evalPoint S msg.z) msg.y).1.toFinset
  have hsub : scheme.bobRecoverCandidates S msg ⊆
      ((rootFinset.biUnion offsetFinset : Finset R) : Set R) := by
    intro h hh
    obtain ⟨_, a₁, ha₁, heval⟩ := hh
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨a₁, hrootFin.mem_toFinset.mpr ha₁,
      (finite_and_ncard_shiftedRoots_le_three a₁ msg.a₂ msg.a₃
        (scheme.evalPoint S msg.z) msg.y).1.mem_toFinset.mpr heval⟩
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  have hrootFinsetCard : rootFinset.card ≤ 4 := by
    simpa [rootFinset, Set.ncard_eq_toFinset_card _ hrootFin] using hrootCard
  calc
    (scheme.bobRecoverCandidates S msg).ncard
      ≤ (((rootFinset.biUnion offsetFinset : Finset R) : Set R)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (rootFinset.biUnion offsetFinset).card := Set.ncard_coe_finset _
    _ ≤ ∑ a₁ ∈ rootFinset, (offsetFinset a₁).card := Finset.card_biUnion_le
    _ ≤ ∑ _a₁ ∈ rootFinset, 3 := by
      refine Finset.sum_le_sum fun a₁ _ ↦ ?_
      have ⟨hfin3, hcard3⟩ := finite_and_ncard_shiftedRoots_le_three a₁ msg.a₂ msg.a₃
        (scheme.evalPoint S msg.z) msg.y
      rw [← Set.ncard_eq_toFinset_card _ hfin3]
      exact hcard3
    _ = rootFinset.card * 3 := by simp
    _ ≤ 4 * 3 := Nat.mul_le_mul_right 3 hrootFinsetCard
    _ = 12 := rfl

end Protocol

/-! ### Section 2.1: Derived Invariant Mode (`main.tex:179-219`) -/

section SessionModes

/-- Public parameters for Section 2.1 Derived Invariant Mode (`main.tex:179-219`), where both
parties derive `D = H_inv(S, z)` deterministically and Alice transmits only `⟨a₂, a₃, y⟩`. -/
@[ext]
structure DerivedInvariantScheme (Secret Nonce R : Type*) [CommRing R] where
  /-- Shared evaluation point derivation `t = t(S, z)`. -/
  evalPoint : Secret → Nonce → R
  /-- Domain-separated invariant hash `D = H_inv(S, z)` (`main.tex:183`). -/
  hashInv : Secret → Nonce → R

/-- Compact message `⟨a₂, a₃, y⟩` transmitted in Derived Invariant Mode (`main.tex:205`). -/
@[ext]
structure DerivedInvariantMessage (R : Type*) where
  /-- First transmitted cubic root `a₂`. -/
  a₂ : R
  /-- Second transmitted cubic root `a₃`. -/
  a₃ : R
  /-- Shifted evaluation `y = P(t + h)`. -/
  y : R

variable {Secret Nonce R : Type*} [CommRing R]

/-- Alice's generation in Derived Invariant Mode (`main.tex:187-206`). -/
def DerivedInvariantScheme.aliceGenerate (scheme : DerivedInvariantScheme Secret Nonce R)
    (S : Secret) (z : Nonce) (h a₁ a₂ a₃ : R) : DerivedInvariantMessage R :=
  let t := scheme.evalPoint S z
  { a₂ := a₂
    a₃ := a₃
    y := (t + h - a₁) * (t + h - a₂) * (t + h - a₃) }

/-- Bob's candidate offset recovery in Derived Invariant Mode (`main.tex:208-216`): recomputes
`t = t(S, z)` and `D = H_inv(S, z)` without receiving `D`, solves `Δ(a₁, a₂, a₃) = D`, and solves
`P(t + h) = y`. -/
def DerivedInvariantScheme.bobRecoverCandidates (scheme : DerivedInvariantScheme Secret Nonce R)
    (S : Secret) (z : Nonce) (msg : DerivedInvariantMessage R) : Set R :=
  { h : R | ∃ a₁ ∈ discriminantCandidates msg.a₂ msg.a₃ (scheme.hashInv S z),
      (cubicFromRoots a₁ msg.a₂ msg.a₃).toPoly.eval (scheme.evalPoint S z + h) = msg.y }

/-- **Completeness of Section 2.1 Derived Invariant Mode (`main.tex:187-218`)**: whenever Alice's
root triple satisfies `Δ(a₁, a₂, a₃) = H_inv(S, z)`, Bob recovers `a₁` and `h` from `⟨a₂, a₃, y⟩`
alone without `D` being transmitted. -/
theorem DerivedInvariantScheme.completeness (scheme : DerivedInvariantScheme Secret Nonce R)
    (S : Secret) (z : Nonce) (h a₁ a₂ a₃ : R)
    (hInv : (cubicFromRoots a₁ a₂ a₃).discr = scheme.hashInv S z) :
    let msg := scheme.aliceGenerate S z h a₁ a₂ a₃
    a₁ ∈ discriminantCandidates msg.a₂ msg.a₃ (scheme.hashInv S z) ∧
      h ∈ scheme.bobRecoverCandidates S z msg :=
  ⟨hInv, ⟨a₁, hInv, cubicFromRoots_eval a₁ a₂ a₃ (scheme.evalPoint S z + h)⟩⟩

/-! ### Section 2.2: Shared Root Mode (`main.tex:220-256`) -/

/-- A streaming message `⟨a₂, a₃, h⟩` sent in Section 2.2 Shared Root Mode (`main.tex:233-242`). -/
@[ext]
structure SharedRootStreamMessage (R : Type*) where
  /-- Fresh open root `a₂`. -/
  a₂ : R
  /-- Fresh open root `a₃`. -/
  a₃ : R
  /-- Fresh offset `h`. -/
  h : R

/-- Shared ephemeral evaluation `y = P(t + h)` computed from the agreed hidden root `a₁`, shared
evaluation point `t`, and streamed tuple `⟨a₂, a₃, h⟩` (`main.tex:234-252`). -/
def sharedRootStreamEval (a₁ t : R) (msg : SharedRootStreamMessage R) : R :=
  (t + msg.h - a₁) * (t + msg.h - msg.a₂) * (t + msg.h - msg.a₃)

/-- **Correctness of Section 2.2 Shared Root Mode (`main.tex:224-252`)**: once `a₁` is agreed upon
in initialization, Alice and Bob compute the identical shared value
`y = P(t + h) = (t + h - a₁)(t + h - a₂)(t + h - a₃)` for every streaming tuple `⟨a₂, a₃, h⟩`. -/
theorem sharedRootMode_correctness (a₁ t : R) (msg : SharedRootStreamMessage R) :
    sharedRootStreamEval a₁ t msg =
      (cubicFromRoots a₁ msg.a₂ msg.a₃).toPoly.eval (t + msg.h) :=
  (cubicFromRoots_eval a₁ msg.a₂ msg.a₃ (t + msg.h)).symm

/-! ### Non-vacuity witness on a prime field -/

/-- Concrete non-degenerate witness of the Section 1 discriminant scheme over the prime field
`ZMod 13` with three distinct roots `a₁ = 5, a₂ = 0, a₃ = 2` (`Δ = 3 ≠ 0`), secret offset `h = 4`,
and injective authentication tag yielding unique recovery `{4}`. -/
theorem discriminantScheme_nonvacuity_zmod13 :
    ∃ (scheme : DiscriminantScheme (ZMod 13) (ZMod 13) (ZMod 13))
      (S z h a₁ a₂ a₃ : ZMod 13),
      a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
      (cubicFromRoots a₁ a₂ a₃).discr ≠ 0 ∧
      scheme.bobIntegrityValid S (scheme.aliceGenerate S z h a₁ a₂ a₃ true) ∧
      scheme.bobRecoverAuthCandidates S (scheme.aliceGenerate S z h a₁ a₂ a₃ true) = {h} := by
  let scheme : DiscriminantScheme (ZMod 13) (ZMod 13) (ZMod 13) :=
    { evalPoint := fun S z ↦ S + z
      hashCheck := fun S z a₂ a₃ D y ↦ S + z + a₂ + a₃ + D + y
      hashAuth := fun S z h ↦ S + z + h }
  refine ⟨scheme, 1, 2, 4, 5, 0, 2, by decide, by decide, by decide, by decide, rfl, ?_⟩
  apply scheme.unique_auth_recovery
  intro h' _ htag
  change (1 : ZMod 13) + 2 + h' = 1 + 2 + 4 at htag
  exact add_left_cancel htag

end SessionModes

end Papers.arxiv_2505_08115
