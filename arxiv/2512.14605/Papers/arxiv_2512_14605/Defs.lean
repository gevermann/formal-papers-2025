module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Yu. Bunkova, "Polynomial vector fields
   in $\mathbb{C}^\infty$ determining differentiation of hyperelliptic functions of any genus",
   arXiv:2512.14605, https://arxiv.org/abs/2512.14605. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Attach
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Coordinate Ring and Polynomial Vector Field Derivations $\mathcal{D}_k$

This module defines the infinite-variable polynomial coordinate ring
`CoordPoly R = MvPolynomial (Fin 3 × ℕ) R` and the hierarchy of polynomial vector field
derivations $\mathcal{D}_k$ (for odd $k \ge 1$) determining differentiation of hyperelliptic
functions of arbitrary genus.

## Main declarations

* `Coord`, `CoordPoly`, `bGen`, `bOdd`: coordinate indices `(i, n) : Fin 3 × ℕ` corresponding to
  generators $b_{i+1, 2n+1}$, and odd-subscripted generators `bOdd R i j hj` for $b_{i+1, j}$.
* `derivOne`: the base derivation $\mathcal{D}_1$ on `CoordPoly R`.
* `derivMode`: the mode derivation $\mathcal{D}_{2r+1}$ on `CoordPoly R` for $r \in \mathbb{N}$.
* `derivOp`, `derivOpLie`: the odd-indexed derivation $\mathcal{D}_k$ on `CoordPoly R` and its
  image in `TauCeti.derivationLieAlgebra R (CoordPoly R)`.
* `derivOne_bGen_*`, `derivOne_bOdd_*`, `derivMode_bGen_*`, `derivMode_bOdd_*`, `derivOp_bGen_*`,
  `derivOp_bOdd_*`: `@[simp]` evaluation rules and explicit paper formulas.
* `stageIdeal`, `eval_derivOp_bGen_eq_zero_of_ge`: ideal preservation and vanishing of
  $\mathcal{D}_k(b_{i+1, 2m+1})$ under finite-stage truncation $b_{i, p} = 0$ for $p \ge g$.
* `derivOp_one_bGen_zero_zero_complex`, `derivOp_three_bGen_zero_zero_complex`,
  `derivOp_complex_ne_zero`: concrete non-triviality witnesses over `ℂ`.

## Source correspondence

Formalizes the definitions and explicit operator formulas from
`PolyVecFields.tex` (`arXiv:2512.14605`):
* Section 1: coordinates $b_{i, 2j-1}$ (`Coord`, `bGen`, `bOdd`) and formulas
  `\eqref{D1}` (`derivOne_bGen_*`, `derivOne_bOdd_*`), `\eqref{D2}` (`derivMode_bGen_zero`,
  `derivOp_bOdd_zero`), and `\eqref{D3}` (`derivMode_bGen_one_eq_derivOne`,
  `derivMode_bGen_two_eq_derivOne`, `derivOp_bOdd_one_eq_derivOne`, `derivOp_bOdd_two_eq_derivOne`).
* Section 2: explicit expanded formulas `\eqref{D4}` (`derivMode_bGen_one`,
  `derivOp_bOdd_one`) and `\eqref{D5}` (`derivMode_bGen_two`, `derivOp_bOdd_two`), as well as
  the $j = 1$ identities $\mathcal{D}_k(b_{1,1}) = b_{2,k}$ and
  $\mathcal{D}_k(b_{2,1}) = b_{3,k}$ (`derivOp_bOdd_zero_one`, `derivOp_bOdd_one_one`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_14605

noncomputable section

/-! ### Coordinate ring and generators -/

/-- Coordinate index `(i, n)` where `i : Fin 3` indexes `b₁, b₂, b₃` and `n : ℕ` indexes `2*n+1`. -/
abbrev Coord := Fin 3 × ℕ

/-- The multivariate polynomial ring in infinitely many generators `b_{i+1, 2*n+1}` over `R`. -/
abbrev CoordPoly (R : Type*) [CommSemiring R] := MvPolynomial Coord R

/-- The coordinate generator `b_{i+1, 2*n+1}` in `CoordPoly R`. -/
def bGen (R : Type*) [CommSemiring R] (i : Fin 3) (n : ℕ) : CoordPoly R :=
  MvPolynomial.X (i, n)

/-- Unfolding lemma for `bGen`. -/
theorem bGen_def (R : Type*) [CommSemiring R] (i : Fin 3) (n : ℕ) :
    bGen R i n = MvPolynomial.X (i, n) :=
  rfl

/-- Every coordinate generator `bGen R i n` is nonzero over a nontrivial ring. -/
theorem bGen_ne_zero (R : Type*) [CommSemiring R] [Nontrivial R] (i : Fin 3) (n : ℕ) :
    bGen R i n ≠ 0 :=
  MvPolynomial.X_ne_zero (i, n)

/-- The coordinate generator `b_{i+1, j}` indexed by an odd natural number `j`. -/
def bOdd (R : Type*) [CommSemiring R] (i : Fin 3) (j : ℕ) (hj : Odd j) : CoordPoly R :=
  bGen R i (Classical.choose hj)

/-- Unfolding lemma for `bOdd`. -/
theorem bOdd_def (R : Type*) [CommSemiring R] (i : Fin 3) (j : ℕ) (hj : Odd j) :
    bOdd R i j hj = bGen R i ((j - 1) / 2) := by
  have h := Classical.choose_spec hj
  exact congrArg (bGen R i) (by omega)

/-- Rewriting `bOdd` at `2 * m + 1` to `bGen` at `m`. -/
theorem bOdd_two_mul_add_one (R : Type*) [CommSemiring R] (i : Fin 3) (m : ℕ)
    (hm : Odd (2 * m + 1)) :
    bOdd R i (2 * m + 1) hm = bGen R i m := by
  rw [bOdd_def, Nat.add_sub_cancel, Nat.mul_div_right m (by decide)]

/-- Proof irrelevance in the oddness witness for `bOdd`. -/
theorem bOdd_eq_of_eq {R : Type*} [CommSemiring R] (i : Fin 3) {j₁ j₂ : ℕ}
    (h₁ : Odd j₁) (h₂ : Odd j₂) (h : j₁ = j₂) :
    bOdd R i j₁ h₁ = bOdd R i j₂ h₂ := by
  subst h
  rfl

private lemma bOdd_eq_bGen {R : Type*} [CommSemiring R] (i : Fin 3) {n : ℕ} (hn : Odd n)
    (m : ℕ) (hm : (n - 1) / 2 = m) :
    bOdd R i n hn = bGen R i m := by
  rw [bOdd_def, hm]

private lemma odd_eq_two_mul_add_one {n : ℕ} (hn : Odd n) :
    n = 2 * ((n - 1) / 2) + 1 := by
  obtain ⟨m, rfl⟩ := hn
  omega

/-! ### Parity witnesses for odd subscripts -/

/-- Adding `2` preserves oddness. -/
theorem odd_add_two {j : ℕ} (hj : Odd j) : Odd (j + 2) :=
  ⟨(j - 1) / 2 + 1, by have := odd_eq_two_mul_add_one hj; omega⟩

/-- For odd `j` and `k`, `j + k - 1` is odd. -/
theorem odd_add_sub_one {j k : ℕ} (hj : Odd j) (hk : Odd k) : Odd (j + k - 1) :=
  ⟨(j - 1) / 2 + (k - 1) / 2,
    by have := odd_eq_two_mul_add_one hj; have := odd_eq_two_mul_add_one hk; omega⟩

/-- For odd `j` and `k`, `j + k + 1` is odd. -/
theorem odd_add_add_one {j k : ℕ} (hj : Odd j) (hk : Odd k) : Odd (j + k + 1) :=
  ⟨(j - 1) / 2 + (k - 1) / 2 + 1,
    by have := odd_eq_two_mul_add_one hj; have := odd_eq_two_mul_add_one hk; omega⟩

/-- For `s` in `Finset.Icc 1 r`, `2 * s - 1` is odd. -/
theorem odd_two_mul_sub_one {s r : ℕ} (hs : s ∈ Finset.Icc 1 r) : Odd (2 * s - 1) :=
  ⟨s - 1, by obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hs; omega⟩

/-- For odd `j`, `k` and `s ∈ Finset.Icc 1 ((k - 1) / 2)`, `j + k - 2 * s - 1` is odd. -/
theorem odd_add_sub_two_mul_sub_one {j k s : ℕ} (hj : Odd j) (hk : Odd k)
    (hs : s ∈ Finset.Icc 1 ((k - 1) / 2)) : Odd (j + k - 2 * s - 1) :=
  ⟨(j - 1) / 2 + (k - 1) / 2 - s, by
    have := odd_eq_two_mul_add_one hj
    have := odd_eq_two_mul_add_one hk
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hs
    omega⟩

/-- For odd `j`, `k` and `s ∈ Finset.Icc 1 ((k - 1) / 2)`, `j + k - 2 * s + 1` is odd. -/
theorem odd_add_sub_two_mul_add_one {j k s : ℕ} (hj : Odd j) (hk : Odd k)
    (hs : s ∈ Finset.Icc 1 ((k - 1) / 2)) : Odd (j + k - 2 * s + 1) :=
  ⟨(j - 1) / 2 + (k - 1) / 2 + 1 - s, by
    have := odd_eq_two_mul_add_one hj
    have := odd_eq_two_mul_add_one hk
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hs
    omega⟩

/-- Adding `2 * r` preserves oddness. -/
theorem odd_add_two_mul {j : ℕ} (hj : Odd j) (r : ℕ) : Odd (j + 2 * r) :=
  ⟨(j - 1) / 2 + r, by have := odd_eq_two_mul_add_one hj; omega⟩

/-- Adding `2 * r + 2` preserves oddness. -/
theorem odd_add_two_mul_add_two {j : ℕ} (hj : Odd j) (r : ℕ) : Odd (j + 2 * r + 2) :=
  ⟨(j - 1) / 2 + r + 1, by have := odd_eq_two_mul_add_one hj; omega⟩

/-- For odd `j` and `s ∈ Finset.Icc 1 r`, `j + 2 * r - 2 * s` is odd. -/
theorem odd_add_two_mul_sub_two_mul {j r s : ℕ} (hj : Odd j) (hs : s ∈ Finset.Icc 1 r) :
    Odd (j + 2 * r - 2 * s) :=
  ⟨(j - 1) / 2 + r - s, by
    have := odd_eq_two_mul_add_one hj
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hs
    omega⟩

/-- For odd `j` and `s ∈ Finset.Icc 1 r`, `j + 2 * r - 2 * s + 2` is odd. -/
theorem odd_add_two_mul_sub_two_mul_add_two {j r s : ℕ} (hj : Odd j) (hs : s ∈ Finset.Icc 1 r) :
    Odd (j + 2 * r - 2 * s + 2) :=
  ⟨(j - 1) / 2 + r + 1 - s, by
    have := odd_eq_two_mul_add_one hj
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hs
    omega⟩

private lemma sum_range_eq_sum_Icc_attach {R : Type*} [CommSemiring R] {r : ℕ}
    {g : ℕ → CoordPoly R} {f : {s : ℕ // s ∈ Finset.Icc 1 r} → CoordPoly R}
    (hgf : ∀ (t : ℕ) (ht : t < r),
      g t = f ⟨t + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos t, ht⟩⟩) :
    ∑ t ∈ Finset.range r, g t = ∑ s ∈ (Finset.Icc 1 r).attach, f s := by
  refine Finset.sum_bij (fun t ht =>
      ⟨t + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos t, Finset.mem_range.mp ht⟩⟩)
    (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
  · intro t₁ _ t₂ _ h
    exact Nat.succ.inj (Subtype.mk.inj h)
  · intro s _
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp s.2
    refine ⟨s.1 - 1, Finset.mem_range.mpr (by omega), Subtype.ext (by dsimp only; omega)⟩
  · intro t ht
    exact hgf t (Finset.mem_range.mp ht)

private lemma bOdd_two_mul_sub_one_eq (R : Type*) [CommSemiring R] (i : Fin 3)
    {r t : ℕ} (ht : t < r) :
    bOdd R i (2 * (t + 1) - 1)
      (odd_two_mul_sub_one (Finset.mem_Icc.mpr ⟨Nat.succ_pos t, ht⟩)) = bGen R i t :=
  bOdd_eq_bGen i _ t (by omega)

private lemma bOdd_two_mul_add_one_eq (R : Type*) [CommSemiring R] (i : Fin 3) (s : ℕ) :
    bOdd R i (2 * s + 1) (odd_two_mul_add_one s) = bGen R i s :=
  bOdd_two_mul_add_one R i s (odd_two_mul_add_one s)

private lemma bOdd_add_two_mul_sub_two_mul_eq (R : Type*) [CommSemiring R] (i : Fin 3)
    {j r t : ℕ} (hj : Odd j) (ht : t < r) :
    bOdd R i (j + 2 * r - 2 * (t + 1))
      (odd_add_two_mul_sub_two_mul hj (Finset.mem_Icc.mpr ⟨Nat.succ_pos t, ht⟩)) =
      bGen R i ((j - 1) / 2 + r - 1 - t) :=
  bOdd_eq_bGen i _ _ (by have := odd_eq_two_mul_add_one hj; omega)

private lemma bOdd_add_two_mul_sub_two_mul_add_two_eq (R : Type*) [CommSemiring R] (i : Fin 3)
    {j r t : ℕ} (hj : Odd j) (ht : t < r) :
    bOdd R i (j + 2 * r - 2 * (t + 1) + 2)
      (odd_add_two_mul_sub_two_mul_add_two hj (Finset.mem_Icc.mpr ⟨Nat.succ_pos t, ht⟩)) =
      bGen R i ((j - 1) / 2 + r - t) :=
  bOdd_eq_bGen i _ _ (by have := odd_eq_two_mul_add_one hj; omega)

private lemma bOdd_mode_add_eq (R : Type*) [CommSemiring R] {j k : ℕ}
    (hj : Odd j) (hk : Odd k) (i : Fin 3) :
    bOdd R i (j + 2 * ((k - 1) / 2)) (odd_add_two_mul hj ((k - 1) / 2)) =
      bOdd R i (j + k - 1) (odd_add_sub_one hj hk) :=
  bOdd_eq_of_eq i _ _ (by have := odd_eq_two_mul_add_one hk; omega)

private lemma bOdd_mode_add_two_eq (R : Type*) [CommSemiring R] {j k : ℕ}
    (hj : Odd j) (hk : Odd k) (i : Fin 3) :
    bOdd R i (j + 2 * ((k - 1) / 2) + 2) (odd_add_two_mul_add_two hj ((k - 1) / 2)) =
      bOdd R i (j + k + 1) (odd_add_add_one hj hk) :=
  bOdd_eq_of_eq i _ _ (by have := odd_eq_two_mul_add_one hk; omega)

private lemma bOdd_mode_sub_eq (R : Type*) [CommSemiring R] {j k : ℕ}
    (hj : Odd j) (hk : Odd k) (i : Fin 3)
    (s : {s : ℕ // s ∈ Finset.Icc 1 ((k - 1) / 2)}) :
    bOdd R i (j + 2 * ((k - 1) / 2) - 2 * s.1) (odd_add_two_mul_sub_two_mul hj s.2) =
      bOdd R i (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) :=
  bOdd_eq_of_eq i _ _ (by have := odd_eq_two_mul_add_one hk; omega)

private lemma bOdd_mode_sub_add_two_eq (R : Type*) [CommSemiring R] {j k : ℕ}
    (hj : Odd j) (hk : Odd k) (i : Fin 3)
    (s : {s : ℕ // s ∈ Finset.Icc 1 ((k - 1) / 2)}) :
    bOdd R i (j + 2 * ((k - 1) / 2) - 2 * s.1 + 2)
      (odd_add_two_mul_sub_two_mul_add_two hj s.2) =
      bOdd R i (j + k - 2 * s.1 + 1) (odd_add_sub_two_mul_add_one hj hk s.2) :=
  bOdd_eq_of_eq i _ _ (by
    have := odd_eq_two_mul_add_one hk; obtain ⟨_, _⟩ := Finset.mem_Icc.mp s.2; omega)

/-! ### Polynomial vector field derivations -/

section Derivations

variable (R : Type*) [CommRing R]

/-- The fundamental polynomial vector field derivation `𝒟₁` on `CoordPoly R`. -/
def derivOne : Derivation R (CoordPoly R) (CoordPoly R) :=
  MvPolynomial.mkDerivation R fun
    | (0, m) => bGen R 1 m
    | (1, m) => bGen R 2 m
    | (2, m) =>
      4 * (2 * (bGen R 0 0 * bGen R 1 m) + bGen R 1 0 * bGen R 0 m + bGen R 1 (m + 1))

/-- The generator image `𝒟_{2r+1}(b_{1, 2m+1})` defining the `r`-th mode derivation. -/
def derivModeGen1 (r m : ℕ) : CoordPoly R :=
  bGen R 1 (m + r) +
    ∑ t ∈ Finset.range r,
      (bGen R 1 t * bGen R 0 (m + r - 1 - t) - bGen R 0 t * bGen R 1 (m + r - 1 - t))

/-- The `r`-th polynomial vector field derivation `𝒟_{2r+1}` on `CoordPoly R`. -/
def derivMode (r : ℕ) : Derivation R (CoordPoly R) (CoordPoly R) :=
  MvPolynomial.mkDerivation R fun
    | (0, m) => derivModeGen1 R r m
    | (1, m) => derivOne R (derivModeGen1 R r m)
    | (2, m) => derivOne R (derivOne R (derivModeGen1 R r m))

/-- The polynomial vector field derivation `𝒟_k` for odd `k` on `CoordPoly R`. -/
def derivOp (k : ℕ) (hk : Odd k) : Derivation R (CoordPoly R) (CoordPoly R) :=
  derivMode R (Classical.choose hk)

/-- The polynomial vector field `𝒟_k` as an element of `TauCeti.derivationLieAlgebra`. -/
def derivOpLie (k : ℕ) (hk : Odd k) : TauCeti.derivationLieAlgebra R (CoordPoly R) :=
  TauCeti.derivationEquivDerivationLieAlgebra (derivOp R k hk)

variable {R}

/-- Unfolding lemma for `derivOp` in terms of `derivMode`. -/
theorem derivOp_def (k : ℕ) (hk : Odd k) :
    derivOp R k hk = derivMode R ((k - 1) / 2) := by
  have h := Classical.choose_spec hk
  exact congrArg (derivMode R) (by omega)

/-- Evaluation of `derivOpLie` as an endomorphism of `CoordPoly R`. -/
@[simp]
theorem coe_derivOpLie (k : ℕ) (hk : Odd k) (p : CoordPoly R) :
    (derivOpLie R k hk : Module.End R (CoordPoly R)) p = derivOp R k hk p :=
  TauCeti.derivationEquivDerivationLieAlgebra_apply (derivOp R k hk) p

/-- Lie bracket compatibility between `derivOpLie` and `derivOp`. -/
theorem derivOpLie_bracket (k l : ℕ) (hk : Odd k) (hl : Odd l) :
    ⁅derivOpLie R k hk, derivOpLie R l hl⁆ =
      TauCeti.derivationEquivDerivationLieAlgebra ⁅derivOp R k hk, derivOp R l hl⁆ :=
  (LieHom.map_lie TauCeti.derivationEquivDerivationLieAlgebra.toLieHom
    (derivOp R k hk) (derivOp R l hl)).symm

/-- Vanishing equivalence between the Lie brackets of `derivOpLie` and `derivOp`. -/
theorem derivOpLie_bracket_eq_zero_iff (k l : ℕ) (hk : Odd k) (hl : Odd l) :
    ⁅derivOpLie R k hk, derivOpLie R l hl⁆ = 0 ↔ ⁅derivOp R k hk, derivOp R l hl⁆ = 0 := by
  rw [derivOpLie_bracket]
  exact map_eq_zero_iff _ TauCeti.derivationEquivDerivationLieAlgebra.injective

end Derivations

/-! ### Evaluation formulas for `derivOne` -/

section EvalOne

variable (R : Type*) [CommRing R]

/-- Action of `𝒟₁` on `b_{1, 2m+1}`. -/
@[simp]
theorem derivOne_bGen_zero (m : ℕ) :
    derivOne R (bGen R 0 m) = bGen R 1 m := by
  change derivOne R (MvPolynomial.X (0, m)) = _
  rw [derivOne, MvPolynomial.mkDerivation_X]

/-- Action of `𝒟₁` on `b_{2, 2m+1}`. -/
@[simp]
theorem derivOne_bGen_one (m : ℕ) :
    derivOne R (bGen R 1 m) = bGen R 2 m := by
  change derivOne R (MvPolynomial.X (1, m)) = _
  rw [derivOne, MvPolynomial.mkDerivation_X]

/-- Action of `𝒟₁` on `b_{3, 2m+1}`. -/
@[simp]
theorem derivOne_bGen_two (m : ℕ) :
    derivOne R (bGen R 2 m) =
      4 * (2 * (bGen R 0 0 * bGen R 1 m) + bGen R 1 0 * bGen R 0 m + bGen R 1 (m + 1)) := by
  change derivOne R (MvPolynomial.X (2, m)) = _
  rw [derivOne, MvPolynomial.mkDerivation_X]

/-- Action of `𝒟₁` on `b_{1, j}` for odd `j`. -/
@[simp]
theorem derivOne_bOdd_zero (j : ℕ) (hj : Odd j) :
    derivOne R (bOdd R 0 j hj) = bOdd R 1 j hj := by
  rw [bOdd_def, bOdd_def, derivOne_bGen_zero]

/-- Action of `𝒟₁` on `b_{2, j}` for odd `j`. -/
@[simp]
theorem derivOne_bOdd_one (j : ℕ) (hj : Odd j) :
    derivOne R (bOdd R 1 j hj) = bOdd R 2 j hj := by
  rw [bOdd_def, bOdd_def, derivOne_bGen_one]

/-- Action of `𝒟₁` on `b_{3, j}` for odd `j`. -/
@[simp]
theorem derivOne_bOdd_two (j : ℕ) (hj : Odd j) :
    derivOne R (bOdd R 2 j hj) =
      4 * (2 * (bOdd R 0 1 odd_one * bOdd R 1 j hj) +
        bOdd R 1 1 odd_one * bOdd R 0 j hj + bOdd R 1 (j + 2) (odd_add_two hj)) := by
  have hj_eq := odd_eq_two_mul_add_one hj
  rw [bOdd_eq_bGen 2 hj ((j - 1) / 2) rfl, bOdd_eq_bGen 0 odd_one 0 (by omega),
    bOdd_eq_bGen 1 hj ((j - 1) / 2) rfl, bOdd_eq_bGen 1 odd_one 0 (by omega),
    bOdd_eq_bGen 0 hj ((j - 1) / 2) rfl,
    bOdd_eq_bGen 1 (odd_add_two hj) ((j - 1) / 2 + 1) (by omega),
    derivOne_bGen_two]

end EvalOne

/-! ### Evaluation formulas for `derivMode` -/

section EvalMode

variable (R : Type*) [CommRing R]

/-- Action of `𝒟_{2r+1}` on `b_{1, 2m+1}`. -/
@[simp]
theorem derivMode_bGen_zero (r m : ℕ) :
    derivMode R r (bGen R 0 m) =
      bGen R 1 (m + r) +
        ∑ t ∈ Finset.range r,
          (bGen R 1 t * bGen R 0 (m + r - 1 - t) - bGen R 0 t * bGen R 1 (m + r - 1 - t)) := by
  change derivMode R r (MvPolynomial.X (0, m)) = _
  rw [derivMode, MvPolynomial.mkDerivation_X]
  rfl

/-- Split-sum form of the action of `𝒟_{2r+1}` on `b_{1, 2m+1}`. -/
theorem derivMode_bGen_zero_eq_sub (r m : ℕ) :
    derivMode R r (bGen R 0 m) =
      bGen R 1 (m + r) +
        ∑ t ∈ Finset.range r, bGen R 1 t * bGen R 0 (m + r - 1 - t) -
        ∑ t ∈ Finset.range r, bGen R 0 t * bGen R 1 (m + r - 1 - t) := by
  rw [derivMode_bGen_zero, Finset.sum_sub_distrib, add_sub_assoc]

/-- Recursive relation `𝒟_{2r+1}(b_{2, 2m+1}) = 𝒟₁(𝒟_{2r+1}(b_{1, 2m+1}))`. -/
theorem derivMode_bGen_one_eq_derivOne (r m : ℕ) :
    derivMode R r (bGen R 1 m) = derivOne R (derivMode R r (bGen R 0 m)) := by
  change derivMode R r (MvPolynomial.X (1, m)) = derivOne R (derivMode R r (MvPolynomial.X (0, m)))
  rw [derivMode, MvPolynomial.mkDerivation_X, MvPolynomial.mkDerivation_X]

/-- Recursive relation `𝒟_{2r+1}(b_{3, 2m+1}) = 𝒟₁(𝒟_{2r+1}(b_{2, 2m+1}))`. -/
theorem derivMode_bGen_two_eq_derivOne (r m : ℕ) :
    derivMode R r (bGen R 2 m) = derivOne R (derivMode R r (bGen R 1 m)) := by
  change derivMode R r (MvPolynomial.X (2, m)) = derivOne R (derivMode R r (MvPolynomial.X (1, m)))
  rw [derivMode, MvPolynomial.mkDerivation_X, MvPolynomial.mkDerivation_X]

/-- Action of `𝒟_{2r+1}` on `b_{2, 2m+1}`. -/
@[simp]
theorem derivMode_bGen_one (r m : ℕ) :
    derivMode R r (bGen R 1 m) =
      bGen R 2 (m + r) +
        ∑ t ∈ Finset.range r,
          (bGen R 2 t * bGen R 0 (m + r - 1 - t) - bGen R 0 t * bGen R 2 (m + r - 1 - t)) := by
  rw [derivMode_bGen_one_eq_derivOne, derivMode_bGen_zero, map_add, map_sum, derivOne_bGen_one]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, derivOne_bGen_zero, derivOne_bGen_one]
  ring

/-- Split-sum form of the action of `𝒟_{2r+1}` on `b_{2, 2m+1}`. -/
theorem derivMode_bGen_one_eq_sub (r m : ℕ) :
    derivMode R r (bGen R 1 m) =
      bGen R 2 (m + r) +
        ∑ t ∈ Finset.range r, bGen R 2 t * bGen R 0 (m + r - 1 - t) -
        ∑ t ∈ Finset.range r, bGen R 0 t * bGen R 2 (m + r - 1 - t) := by
  rw [derivMode_bGen_one, Finset.sum_sub_distrib, add_sub_assoc]

private lemma derivOne_mode1_term (r m t : ℕ) (ht : t < r) :
    derivOne R (bGen R 2 t * bGen R 0 (m + r - 1 - t) - bGen R 0 t * bGen R 2 (m + r - 1 - t)) =
      4 * ((2 * (bGen R 0 0 * bGen R 1 t) + bGen R 1 0 * bGen R 0 t + bGen R 1 (t + 1)) *
        bGen R 0 (m + r - 1 - t)) +
      bGen R 2 t * bGen R 1 (m + r - 1 - t) -
      bGen R 1 t * bGen R 2 (m + r - 1 - t) -
      4 * (bGen R 0 t * (2 * (bGen R 0 0 * bGen R 1 (m + r - 1 - t)) +
        bGen R 1 0 * bGen R 0 (m + r - 1 - t) + bGen R 1 (m + r - t))) := by
  have hidx : m + r - 1 - t + 1 = m + r - t := by omega
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, derivOne_bGen_zero, derivOne_bGen_two, hidx]
  ring

/-- Action of `𝒟_{2r+1}` on `b_{3, 2m+1}`. -/
@[simp]
theorem derivMode_bGen_two (r m : ℕ) :
    derivMode R r (bGen R 2 m) =
      4 * (2 * (bGen R 0 0 * bGen R 1 (m + r)) + bGen R 1 0 * bGen R 0 (m + r) +
        bGen R 1 (m + r + 1)) +
      4 * ∑ t ∈ Finset.range r,
        (2 * (bGen R 0 0 * bGen R 1 t) + bGen R 1 0 * bGen R 0 t + bGen R 1 (t + 1)) *
          bGen R 0 (m + r - 1 - t) +
      ∑ t ∈ Finset.range r, bGen R 2 t * bGen R 1 (m + r - 1 - t) -
      ∑ t ∈ Finset.range r, bGen R 1 t * bGen R 2 (m + r - 1 - t) -
      4 * ∑ t ∈ Finset.range r,
        bGen R 0 t * (2 * (bGen R 0 0 * bGen R 1 (m + r - 1 - t)) +
          bGen R 1 0 * bGen R 0 (m + r - 1 - t) + bGen R 1 (m + r - t)) := by
  rw [derivMode_bGen_two_eq_derivOne, derivMode_bGen_one, map_add, map_sum, derivOne_bGen_two]
  rw [Finset.sum_congr rfl fun t ht => derivOne_mode1_term R r m t (Finset.mem_range.mp ht)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  ring

/-- Action of `𝒟_{2r+1}` on `b_{1, j}` for odd `j`. -/
@[simp]
theorem derivMode_bOdd_zero (r j : ℕ) (hj : Odd j) :
    derivMode R r (bOdd R 0 j hj) =
      bOdd R 1 (j + 2 * r) (odd_add_two_mul hj r) +
        ∑ s ∈ (Finset.Icc 1 r).attach,
          bOdd R 1 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 0 (j + 2 * r - 2 * s.1) (odd_add_two_mul_sub_two_mul hj s.2) -
        ∑ s ∈ (Finset.Icc 1 r).attach,
          bOdd R 0 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 1 (j + 2 * r - 2 * s.1) (odd_add_two_mul_sub_two_mul hj s.2) := by
  have hj_eq := odd_eq_two_mul_add_one hj
  rw [bOdd_eq_bGen 0 hj ((j - 1) / 2) rfl,
    bOdd_eq_bGen 1 (odd_add_two_mul hj r) ((j - 1) / 2 + r) (by omega),
    derivMode_bGen_zero_eq_sub]
  congr 1
  · congr 1
    apply sum_range_eq_sum_Icc_attach
    intro t ht; dsimp only
    rw [bOdd_two_mul_sub_one_eq R 1 ht, bOdd_add_two_mul_sub_two_mul_eq R 0 hj ht]
  · apply sum_range_eq_sum_Icc_attach
    intro t ht; dsimp only
    rw [bOdd_two_mul_sub_one_eq R 0 ht, bOdd_add_two_mul_sub_two_mul_eq R 1 hj ht]

/-- Action of `𝒟_{2r+1}` on `b_{2, j}` for odd `j`. -/
@[simp]
theorem derivMode_bOdd_one (r j : ℕ) (hj : Odd j) :
    derivMode R r (bOdd R 1 j hj) =
      bOdd R 2 (j + 2 * r) (odd_add_two_mul hj r) +
        ∑ s ∈ (Finset.Icc 1 r).attach,
          bOdd R 2 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 0 (j + 2 * r - 2 * s.1) (odd_add_two_mul_sub_two_mul hj s.2) -
        ∑ s ∈ (Finset.Icc 1 r).attach,
          bOdd R 0 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 2 (j + 2 * r - 2 * s.1) (odd_add_two_mul_sub_two_mul hj s.2) := by
  have hj_eq := odd_eq_two_mul_add_one hj
  rw [bOdd_eq_bGen 1 hj ((j - 1) / 2) rfl,
    bOdd_eq_bGen 2 (odd_add_two_mul hj r) ((j - 1) / 2 + r) (by omega),
    derivMode_bGen_one_eq_sub]
  congr 1
  · congr 1
    apply sum_range_eq_sum_Icc_attach
    intro t ht; dsimp only
    rw [bOdd_two_mul_sub_one_eq R 2 ht, bOdd_add_two_mul_sub_two_mul_eq R 0 hj ht]
  · apply sum_range_eq_sum_Icc_attach
    intro t ht; dsimp only
    rw [bOdd_two_mul_sub_one_eq R 0 ht, bOdd_add_two_mul_sub_two_mul_eq R 2 hj ht]

/-- Action of `𝒟_{2r+1}` on `b_{3, j}` for odd `j`. -/
@[simp]
theorem derivMode_bOdd_two (r j : ℕ) (hj : Odd j) :
    derivMode R r (bOdd R 2 j hj) =
      4 * (2 * (bOdd R 0 1 odd_one * bOdd R 1 (j + 2 * r) (odd_add_two_mul hj r)) +
        bOdd R 1 1 odd_one * bOdd R 0 (j + 2 * r) (odd_add_two_mul hj r) +
        bOdd R 1 (j + 2 * r + 2) (odd_add_two_mul_add_two hj r)) +
      4 * ∑ s ∈ (Finset.Icc 1 r).attach,
        (2 * (bOdd R 0 1 odd_one * bOdd R 1 (2 * s.1 - 1) (odd_two_mul_sub_one s.2)) +
          bOdd R 1 1 odd_one * bOdd R 0 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) +
          bOdd R 1 (2 * s.1 + 1) (odd_two_mul_add_one s.1)) *
          bOdd R 0 (j + 2 * r - 2 * s.1) (odd_add_two_mul_sub_two_mul hj s.2) +
      ∑ s ∈ (Finset.Icc 1 r).attach,
        bOdd R 2 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
          bOdd R 1 (j + 2 * r - 2 * s.1) (odd_add_two_mul_sub_two_mul hj s.2) -
      ∑ s ∈ (Finset.Icc 1 r).attach,
        bOdd R 1 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
          bOdd R 2 (j + 2 * r - 2 * s.1) (odd_add_two_mul_sub_two_mul hj s.2) -
      4 * ∑ s ∈ (Finset.Icc 1 r).attach,
        bOdd R 0 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
          (2 * (bOdd R 0 1 odd_one *
            bOdd R 1 (j + 2 * r - 2 * s.1) (odd_add_two_mul_sub_two_mul hj s.2)) +
            bOdd R 1 1 odd_one *
              bOdd R 0 (j + 2 * r - 2 * s.1) (odd_add_two_mul_sub_two_mul hj s.2) +
            bOdd R 1 (j + 2 * r - 2 * s.1 + 2)
              (odd_add_two_mul_sub_two_mul_add_two hj s.2)) := by
  have hj_eq := odd_eq_two_mul_add_one hj
  rw [bOdd_eq_bGen 2 hj ((j - 1) / 2) rfl, bOdd_eq_bGen 0 odd_one 0 (by omega),
    bOdd_eq_bGen 1 (odd_add_two_mul hj r) ((j - 1) / 2 + r) (by omega),
    bOdd_eq_bGen 1 odd_one 0 (by omega),
    bOdd_eq_bGen 0 (odd_add_two_mul hj r) ((j - 1) / 2 + r) (by omega),
    bOdd_eq_bGen 1 (odd_add_two_mul_add_two hj r) ((j - 1) / 2 + r + 1) (by omega),
    derivMode_bGen_two]
  congr 1
  · congr 1
    · congr 1
      · congr 2
        apply sum_range_eq_sum_Icc_attach
        intro t ht; dsimp only
        rw [bOdd_two_mul_sub_one_eq R 1 ht, bOdd_two_mul_sub_one_eq R 0 ht,
          bOdd_two_mul_add_one_eq, bOdd_add_two_mul_sub_two_mul_eq R 0 hj ht]
      · apply sum_range_eq_sum_Icc_attach
        intro t ht; dsimp only
        rw [bOdd_two_mul_sub_one_eq R 2 ht, bOdd_add_two_mul_sub_two_mul_eq R 1 hj ht]
    · apply sum_range_eq_sum_Icc_attach
      intro t ht; dsimp only
      rw [bOdd_two_mul_sub_one_eq R 1 ht, bOdd_add_two_mul_sub_two_mul_eq R 2 hj ht]
  · congr 1
    apply sum_range_eq_sum_Icc_attach
    intro t ht; dsimp only
    rw [bOdd_two_mul_sub_one_eq R 0 ht, bOdd_add_two_mul_sub_two_mul_eq R 1 hj ht,
      bOdd_add_two_mul_sub_two_mul_eq R 0 hj ht,
      bOdd_add_two_mul_sub_two_mul_add_two_eq R 1 hj ht]

end EvalMode

/-! ### Evaluation formulas for `derivOp` -/

section EvalOp

variable (R : Type*) [CommRing R]

/-- Action of `𝒟_k` on `b_{1, 2m+1}` for odd `k`. -/
@[simp]
theorem derivOp_bGen_zero (k : ℕ) (hk : Odd k) (m : ℕ) :
    derivOp R k hk (bGen R 0 m) =
      bGen R 1 (m + (k - 1) / 2) +
        ∑ t ∈ Finset.range ((k - 1) / 2),
          (bGen R 1 t * bGen R 0 (m + (k - 1) / 2 - 1 - t) -
            bGen R 0 t * bGen R 1 (m + (k - 1) / 2 - 1 - t)) := by
  rw [derivOp_def, derivMode_bGen_zero]

/-- Action of `𝒟_k` on `b_{2, 2m+1}` for odd `k`. -/
@[simp]
theorem derivOp_bGen_one (k : ℕ) (hk : Odd k) (m : ℕ) :
    derivOp R k hk (bGen R 1 m) =
      bGen R 2 (m + (k - 1) / 2) +
        ∑ t ∈ Finset.range ((k - 1) / 2),
          (bGen R 2 t * bGen R 0 (m + (k - 1) / 2 - 1 - t) -
            bGen R 0 t * bGen R 2 (m + (k - 1) / 2 - 1 - t)) := by
  rw [derivOp_def, derivMode_bGen_one]

/-- Action of `𝒟_k` on `b_{3, 2m+1}` for odd `k`. -/
@[simp]
theorem derivOp_bGen_two (k : ℕ) (hk : Odd k) (m : ℕ) :
    derivOp R k hk (bGen R 2 m) =
      4 * (2 * (bGen R 0 0 * bGen R 1 (m + (k - 1) / 2)) +
        bGen R 1 0 * bGen R 0 (m + (k - 1) / 2) +
        bGen R 1 (m + (k - 1) / 2 + 1)) +
      4 * ∑ t ∈ Finset.range ((k - 1) / 2),
        (2 * (bGen R 0 0 * bGen R 1 t) + bGen R 1 0 * bGen R 0 t + bGen R 1 (t + 1)) *
          bGen R 0 (m + (k - 1) / 2 - 1 - t) +
      ∑ t ∈ Finset.range ((k - 1) / 2), bGen R 2 t * bGen R 1 (m + (k - 1) / 2 - 1 - t) -
      ∑ t ∈ Finset.range ((k - 1) / 2), bGen R 1 t * bGen R 2 (m + (k - 1) / 2 - 1 - t) -
      4 * ∑ t ∈ Finset.range ((k - 1) / 2),
        bGen R 0 t * (2 * (bGen R 0 0 * bGen R 1 (m + (k - 1) / 2 - 1 - t)) +
          bGen R 1 0 * bGen R 0 (m + (k - 1) / 2 - 1 - t) +
          bGen R 1 (m + (k - 1) / 2 - t)) := by
  rw [derivOp_def, derivMode_bGen_two]

/-- Recursive relation `𝒟_k(b_{2, 2m+1}) = 𝒟₁(𝒟_k(b_{1, 2m+1}))` for odd `k`. -/
theorem derivOp_bGen_one_eq_derivOne (k : ℕ) (hk : Odd k) (m : ℕ) :
    derivOp R k hk (bGen R 1 m) = derivOne R (derivOp R k hk (bGen R 0 m)) := by
  rw [derivOp_def, derivMode_bGen_one_eq_derivOne]

/-- Recursive relation `𝒟_k(b_{3, 2m+1}) = 𝒟₁(𝒟_k(b_{2, 2m+1}))` for odd `k`. -/
theorem derivOp_bGen_two_eq_derivOne (k : ℕ) (hk : Odd k) (m : ℕ) :
    derivOp R k hk (bGen R 2 m) = derivOne R (derivOp R k hk (bGen R 1 m)) := by
  rw [derivOp_def, derivMode_bGen_two_eq_derivOne]

/-- Recursive relation `𝒟_k(b_{2, j}) = 𝒟₁(𝒟_k(b_{1, j}))` for odd `j, k`. -/
theorem derivOp_bOdd_one_eq_derivOne (k : ℕ) (hk : Odd k) (j : ℕ) (hj : Odd j) :
    derivOp R k hk (bOdd R 1 j hj) = derivOne R (derivOp R k hk (bOdd R 0 j hj)) := by
  rw [derivOp_def, bOdd_def, bOdd_def, derivMode_bGen_one_eq_derivOne]

/-- Recursive relation `𝒟_k(b_{3, j}) = 𝒟₁(𝒟_k(b_{2, j}))` for odd `j, k`. -/
theorem derivOp_bOdd_two_eq_derivOne (k : ℕ) (hk : Odd k) (j : ℕ) (hj : Odd j) :
    derivOp R k hk (bOdd R 2 j hj) = derivOne R (derivOp R k hk (bOdd R 1 j hj)) := by
  rw [derivOp_def, bOdd_def, bOdd_def, derivMode_bGen_two_eq_derivOne]

/-- Action of `𝒟_k` on `b_{1, j}` for odd `j, k`. -/
@[simp]
theorem derivOp_bOdd_zero (k : ℕ) (hk : Odd k) (j : ℕ) (hj : Odd j) :
    derivOp R k hk (bOdd R 0 j hj) =
      bOdd R 1 (j + k - 1) (odd_add_sub_one hj hk) +
        ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
          bOdd R 1 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 0 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) -
        ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
          bOdd R 0 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 1 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) := by
  rw [derivOp_def, derivMode_bOdd_zero]
  simp only [bOdd_mode_add_eq R hj hk, bOdd_mode_sub_eq R hj hk]

/-- Action of `𝒟_k` on `b_{2, j}` for odd `j, k`. -/
@[simp]
theorem derivOp_bOdd_one (k : ℕ) (hk : Odd k) (j : ℕ) (hj : Odd j) :
    derivOp R k hk (bOdd R 1 j hj) =
      bOdd R 2 (j + k - 1) (odd_add_sub_one hj hk) +
        ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
          bOdd R 2 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 0 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) -
        ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
          bOdd R 0 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 2 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) := by
  rw [derivOp_def, derivMode_bOdd_one]
  simp only [bOdd_mode_add_eq R hj hk, bOdd_mode_sub_eq R hj hk]

/-- Action of `𝒟_k` on `b_{3, j}` for odd `j, k`. -/
@[simp]
theorem derivOp_bOdd_two (k : ℕ) (hk : Odd k) (j : ℕ) (hj : Odd j) :
    derivOp R k hk (bOdd R 2 j hj) =
      4 * (2 * (bOdd R 0 1 odd_one * bOdd R 1 (j + k - 1) (odd_add_sub_one hj hk)) +
        bOdd R 1 1 odd_one * bOdd R 0 (j + k - 1) (odd_add_sub_one hj hk) +
        bOdd R 1 (j + k + 1) (odd_add_add_one hj hk)) +
      4 * ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
        (2 * (bOdd R 0 1 odd_one * bOdd R 1 (2 * s.1 - 1) (odd_two_mul_sub_one s.2)) +
          bOdd R 1 1 odd_one * bOdd R 0 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) +
          bOdd R 1 (2 * s.1 + 1) (odd_two_mul_add_one s.1)) *
          bOdd R 0 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) +
      ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
        bOdd R 2 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
          bOdd R 1 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) -
      ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
        bOdd R 1 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
          bOdd R 2 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) -
      4 * ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
        bOdd R 0 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
          (2 * (bOdd R 0 1 odd_one *
            bOdd R 1 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2)) +
            bOdd R 1 1 odd_one *
              bOdd R 0 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) +
            bOdd R 1 (j + k - 2 * s.1 + 1) (odd_add_sub_two_mul_add_one hj hk s.2)) := by
  rw [derivOp_def, derivMode_bOdd_two]
  simp only [bOdd_mode_add_eq R hj hk, bOdd_mode_add_two_eq R hj hk,
    bOdd_mode_sub_eq R hj hk, bOdd_mode_sub_add_two_eq R hj hk]

end EvalOp

/-! ### Base cases and low-index identities -/

section BaseCases

variable (R : Type*) [CommRing R]

/-- The mode-zero derivation `𝒟₁` coincides with `derivOne`. -/
theorem derivMode_zero : derivMode R 0 = derivOne R := by
  refine MvPolynomial.derivation_ext fun ⟨i, m⟩ => ?_
  fin_cases i
  · change derivMode R 0 (bGen R 0 m) = derivOne R (bGen R 0 m); simp
  · change derivMode R 0 (bGen R 1 m) = derivOne R (bGen R 1 m); simp
  · change derivMode R 0 (bGen R 2 m) = derivOne R (bGen R 2 m); simp

/-- The odd-index derivation `𝒟₁` coincides with `derivOne`. -/
theorem derivOp_one : derivOp R 1 odd_one = derivOne R := by
  rw [derivOp_def]; exact derivMode_zero R

private lemma sum_range_antisymm_bGen (a b : Fin 3) (r : ℕ) :
    ∑ t ∈ Finset.range r,
      (bGen R a t * bGen R b (r - 1 - t) - bGen R b t * bGen R a (r - 1 - t)) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  refine (Finset.sum_range_reflect (fun t => bGen R a t * bGen R b (r - 1 - t)) r).symm.trans ?_
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Finset.mem_range.mp ht
  rw [show r - 1 - (r - 1 - t) = t from by omega, mul_comm]

/-- Action of `𝒟_{2r+1}` on `b_{1, 1}` is `b_{2, 2r+1}`. -/
theorem derivMode_bGen_zero_zero (r : ℕ) : derivMode R r (bGen R 0 0) = bGen R 1 r := by
  rw [derivMode_bGen_zero, zero_add, sum_range_antisymm_bGen R 1 0 r, add_zero]

/-- Action of `𝒟_{2r+1}` on `b_{2, 1}` is `b_{3, 2r+1}`. -/
theorem derivMode_bGen_one_zero (r : ℕ) : derivMode R r (bGen R 1 0) = bGen R 2 r := by
  rw [derivMode_bGen_one, zero_add, sum_range_antisymm_bGen R 2 0 r, add_zero]

/-- Action of `𝒟_k` on `b_{1, 1}` is `b_{2, k}` for all odd `k`. -/
theorem derivOp_bGen_zero_zero (k : ℕ) (hk : Odd k) :
    derivOp R k hk (bGen R 0 0) = bGen R 1 ((k - 1) / 2) := by
  rw [derivOp_def, derivMode_bGen_zero_zero]

/-- Action of `𝒟_k` on `b_{2, 1}` is `b_{3, k}` for all odd `k`. -/
theorem derivOp_bGen_one_zero (k : ℕ) (hk : Odd k) :
    derivOp R k hk (bGen R 1 0) = bGen R 2 ((k - 1) / 2) := by
  rw [derivOp_def, derivMode_bGen_one_zero]

/-- Action of `𝒟_k` on `b_{1, 1}` in odd-subscript notation. -/
theorem derivOp_bOdd_zero_one (k : ℕ) (hk : Odd k) :
    derivOp R k hk (bOdd R 0 1 odd_one) = bOdd R 1 k hk := by
  rw [bOdd_def, bOdd_def, Nat.sub_self, Nat.zero_div, derivOp_bGen_zero_zero]

/-- Action of `𝒟_k` on `b_{2, 1}` in odd-subscript notation. -/
theorem derivOp_bOdd_one_one (k : ℕ) (hk : Odd k) :
    derivOp R k hk (bOdd R 1 1 odd_one) = bOdd R 2 k hk := by
  rw [bOdd_def, bOdd_def, Nat.sub_self, Nat.zero_div, derivOp_bGen_one_zero]

end BaseCases

/-! ### Finite-stage truncation and ideal preservation -/

section StagePreservation

variable (R : Type*) [CommRing R]

/-- The ideal of `CoordPoly R` generated by all coordinate variables `b_{i+1, 2p+1}` with
`g ≤ p`, corresponding to the kernel of projection onto the `g`-th finite stage. -/
def stageIdeal (g : ℕ) : Ideal (CoordPoly R) :=
  Ideal.span {bGen R i p | (i : Fin 3) (p : ℕ) (_ : g ≤ p)}

variable {R}

/-- Every generator `b_{i+1, 2p+1}` with `g ≤ p` belongs to `stageIdeal R g`. -/
theorem bGen_mem_stageIdeal {g : ℕ} (i : Fin 3) {p : ℕ} (hp : g ≤ p) :
    bGen R i p ∈ stageIdeal R g :=
  Ideal.subset_span ⟨i, p, hp, rfl⟩

private lemma deriv_mem_ideal_span {S : Set (CoordPoly R)}
    (D : Derivation R (CoordPoly R) (CoordPoly R))
    (hS : ∀ x ∈ S, D x ∈ Ideal.span S) {P : CoordPoly R} (hP : P ∈ Ideal.span S) :
    D P ∈ Ideal.span S := by
  induction hP using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul c x hx hDx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ c hDx) (Ideal.mul_mem_right (D c) _ hx)

/-- The derivation `𝒟₁` preserves `stageIdeal R g`. -/
theorem derivOne_mem_stageIdeal {g : ℕ} {P : CoordPoly R} (hP : P ∈ stageIdeal R g) :
    derivOne R P ∈ stageIdeal R g := by
  refine deriv_mem_ideal_span (derivOne R) ?_ hP
  rintro _ ⟨i, p, hp, rfl⟩
  fin_cases i
  · dsimp; rw [derivOne_bGen_zero]; exact bGen_mem_stageIdeal 1 hp
  · dsimp; rw [derivOne_bGen_one]; exact bGen_mem_stageIdeal 2 hp
  · dsimp; rw [derivOne_bGen_two]
    exact Ideal.mul_mem_left _ 4 (Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_left _ 2 (Ideal.mul_mem_left _ _ (bGen_mem_stageIdeal 1 hp)))
      (Ideal.mul_mem_left _ _ (bGen_mem_stageIdeal 0 hp))) (bGen_mem_stageIdeal 1 (by omega)))

/-- Every mode derivation `𝒟_{2r+1}` preserves `stageIdeal R g`. -/
theorem derivMode_mem_stageIdeal (r : ℕ) {g : ℕ} {P : CoordPoly R} (hP : P ∈ stageIdeal R g) :
    derivMode R r P ∈ stageIdeal R g := by
  refine deriv_mem_ideal_span (derivMode R r) ?_ hP
  rintro _ ⟨i, m, hm, rfl⟩
  have hzero : derivMode R r (bGen R 0 m) ∈ stageIdeal R g := by
    rw [derivMode_bGen_zero]
    refine Ideal.add_mem _ (bGen_mem_stageIdeal 1 (by omega)) ?_
    refine Submodule.sum_mem _ fun t ht => ?_
    have ht' : t < r := Finset.mem_range.mp ht
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (bGen_mem_stageIdeal 0 (by omega)))
      (Ideal.mul_mem_left _ _ (bGen_mem_stageIdeal 1 (by omega)))
  fin_cases i
  · exact hzero
  · dsimp; rw [derivMode_bGen_one_eq_derivOne]; exact derivOne_mem_stageIdeal hzero
  · dsimp; rw [derivMode_bGen_two_eq_derivOne, derivMode_bGen_one_eq_derivOne]
    exact derivOne_mem_stageIdeal (derivOne_mem_stageIdeal hzero)

/-- Every odd-indexed derivation `𝒟_k` preserves `stageIdeal R g`. -/
theorem derivOp_mem_stageIdeal (k : ℕ) (hk : Odd k) {g : ℕ} {P : CoordPoly R}
    (hP : P ∈ stageIdeal R g) :
    derivOp R k hk P ∈ stageIdeal R g := by
  rw [derivOp_def]
  exact derivMode_mem_stageIdeal ((k - 1) / 2) hP

/-- Every `derivOpLie R k hk` stabilizes the `g`-th stage ideal `stageIdeal R g`. -/
theorem derivOpLie_mem_stableDerivations (k : ℕ) (hk : Odd k) (g : ℕ) :
    derivOpLie R k hk ∈ TauCeti.stableDerivations R ((stageIdeal R g).restrictScalars R) := by
  rw [TauCeti.mem_stableDerivations]
  intro P hP
  rw [Submodule.restrictScalars_mem, coe_derivOpLie]
  exact derivOp_mem_stageIdeal k hk hP

/-- If a valuation `v` vanishes on all coordinates `(i, p)` with `g ≤ p`, then it vanishes on
the entire stage ideal `stageIdeal R g`. -/
theorem eval_eq_zero_of_mem_stageIdeal {g : ℕ} (v : Fin 3 × ℕ → R)
    (hv : ∀ i p, g ≤ p → v (i, p) = 0) {P : CoordPoly R} (hP : P ∈ stageIdeal R g) :
    MvPolynomial.eval v P = 0 := by
  change P ∈ RingHom.ker (MvPolynomial.eval v)
  refine Ideal.span_le.mpr ?_ hP
  rintro _ ⟨i, p, hp, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, bGen_def, MvPolynomial.eval_X]
  exact hv i p hp

/-- Stage preservation: if a valuation `v` vanishes on all coordinates `(i, p)` with `g ≤ p`,
then `v` vanishes on `𝒟_k(b_{i+1, 2m+1})` whenever `g ≤ m`. -/
theorem eval_derivOp_bGen_eq_zero_of_ge {g : ℕ} (v : Fin 3 × ℕ → R)
    (hv : ∀ i p, g ≤ p → v (i, p) = 0) (k : ℕ) (hk : Odd k) (i : Fin 3) (m : ℕ) (hm : g ≤ m) :
    MvPolynomial.eval v (derivOp R k hk (bGen R i m)) = 0 :=
  eval_eq_zero_of_mem_stageIdeal v hv
    (derivOp_mem_stageIdeal k hk (bGen_mem_stageIdeal i hm))

end StagePreservation

/-! ### Concrete non-triviality witnesses over `ℂ` -/

section ConcreteWitnesses

/-- Concrete evaluation witness over `ℂ`: `𝒟₁(b_{1, 1}) = b_{2, 1}`. -/
theorem derivOp_one_bGen_zero_zero_complex :
    derivOp ℂ 1 odd_one (bGen ℂ 0 0) = bGen ℂ 1 0 :=
  derivOp_bGen_zero_zero ℂ 1 odd_one

/-- Concrete evaluation witness over `ℂ`: `𝒟₃(b_{1, 1}) = b_{2, 3}`. -/
theorem derivOp_three_bGen_zero_zero_complex :
    derivOp ℂ 3 (by decide) (bGen ℂ 0 0) = bGen ℂ 1 1 :=
  derivOp_bGen_zero_zero ℂ 3 (by decide)

/-- Concrete odd-subscript evaluation witness over `ℂ`: `𝒟₃(b_{1, 1}) = b_{2, 3}`. -/
theorem derivOp_three_bOdd_zero_one_complex :
    derivOp ℂ 3 (by decide) (bOdd ℂ 0 1 odd_one) = bOdd ℂ 1 3 (by decide) :=
  derivOp_bOdd_zero_one ℂ 3 (by decide)

/-- Non-triviality over `ℂ`: for every odd `k`, the derivation `𝒟_k` on `CoordPoly ℂ` is
nonzero. -/
theorem derivOp_complex_ne_zero (k : ℕ) (hk : Odd k) :
    derivOp ℂ k hk ≠ 0 := by
  intro h
  have happ : derivOp ℂ k hk (bGen ℂ 0 0) = 0 := by rw [h]; rfl
  rw [derivOp_bGen_zero_zero] at happ
  exact bGen_ne_zero ℂ 1 ((k - 1) / 2) happ

/-- Non-triviality of `𝒟₁` over `ℂ`: `derivOne ℂ ≠ 0`. -/
theorem derivOne_complex_ne_zero : derivOne ℂ ≠ 0 := by
  rw [← derivOp_one ℂ]
  exact derivOp_complex_ne_zero 1 odd_one

/-- Non-triviality over `ℂ` in the derivation Lie algebra: for every odd `k`, `derivOpLie ℂ k hk`
is nonzero. -/
theorem derivOpLie_complex_ne_zero (k : ℕ) (hk : Odd k) :
    derivOpLie ℂ k hk ≠ 0 := by
  intro h
  apply derivOp_complex_ne_zero k hk
  ext1 x
  have happ : (derivOpLie ℂ k hk : Module.End ℂ (CoordPoly ℂ)) (MvPolynomial.X x) = 0 := by
    rw [h]; rfl
  simpa using happ

end ConcreteWitnesses

end

end Papers.arxiv_2512_14605
