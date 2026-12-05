module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gurninder Singh Sandhu, Nadeem Ur Rehman,
   "On derivations and semiprime ideal of rings", arXiv:2502.17965,
   https://arxiv.org/abs/2502.17965. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gurninder Singh Sandhu and Nadeem Ur Rehman,
"On derivations and semiprime ideal of rings", arXiv:2502.17965 (2025-11-26),
https://arxiv.org/abs/2502.17965. Original paper copyright (c) 2025 Gurninder Singh Sandhu and
Nadeem Ur Rehman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied.
See Papers/arxiv_2502_17965/README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2502_17965.ProductIdentities

import PaperLib.RingTheory.Derivation.RingDerivation.Constructions
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Bell–Martindale Corollary, Sharpness Counterexamples, and Joint Witnesses

This module formalizes the semiprime-ring Bell--Martindale corollary from Section 2 of Sandhu and
Rehman (`arXiv:2502.17965`, 2025-11-26), together with hypothesis-sharpness counterexamples and
joint non-degenerate witnesses on noncommutative semiprime rings and non-prime semiprime quotients.

Specializing `T = ⊥` in the semiprime-ideal multiplicative differential identity theorems of
`Papers.arxiv_2502_17965.ProductIdentities` on a $2$-torsion-free semiprime ring $R$ yields
that $d$ commutes on $I$ under $\lbrack d(x), x \rbrack d(x) = 0$ or
$d(x) \lbrack d(x), x \rbrack = 0$ on $I$, and produces a nonzero central two-sided ideal of $R$
whenever $d(I) \neq \{0\}$.

## Main declarations

All paper declarations below reside in `namespace Papers.arxiv_2502_17965`:

- `isCommutingOn_of_forall_lie_mul_apply_eq_zero_or_apply_mul_lie_eq_zero`,
  `isCommutingOn_and_exists_central_ideal_of_lie_mul_apply_eq_zero_or`:
  semiprime commuting and Bell--Martindale central-ideal corollaries.
- `exists_ringChar_ne_two_forall_lie_apply_apply_mul_mem_not_isIdealCommutingOn`:
  counterexample on $M_2(\mathbb{Z} / 2\mathbb{Z}) \times \mathbb{Q}$ showing literal
  $\mathrm{ringChar}(R / T) \neq 2$ without $2$-torsion-freeness is insufficient.
- `exists_ne_zero_lie_mul_apply_eq_zero_no_central_ideal`: sharpness witness on
  $M_2(\mathbb{Q}) \times M_2(\mathbb{Q})$ showing $d(I) \neq \{0\}$ cannot be relaxed to
  $I \neq \bot \land d \neq 0$.
- `exists_intended_domain_semiprime_central_ideal_witness`: joint non-degenerate witness on the
  noncommutative semiprime ring $\mathbb{Q}[X] \times M_2(\mathbb{Q})$ with $\bot < I < \top$ and
  $d(I) \neq \{0\}$.
- `exists_intended_domain_semiprime_ideal_witness`: joint non-degenerate witness on
  $M_2(\mathbb{Q}) \times (M_2(\mathbb{Q}) \times \mathbb{Q}[X])$ with $\bot < T < I < \top$ and
  non-prime semiprime $T$.

## Source correspondence

- `arXiv:2502.17965`, `\label{lem-2}` (`arXiv.tex`, lines 327--370, sharpness witness):
  `exists_ringChar_ne_two_forall_lie_apply_apply_mul_mem_not_isIdealCommutingOn`.
- `arXiv:2502.17965`, `\label{Cor-A}` (`arXiv.tex`, lines 537--539):
  `isCommutingOn_of_forall_lie_mul_apply_eq_zero_or_apply_mul_lie_eq_zero`,
  `isCommutingOn_and_exists_central_ideal_of_lie_mul_apply_eq_zero_or`,
  `exists_ne_zero_lie_mul_apply_eq_zero_no_central_ideal`,
  `exists_intended_domain_semiprime_central_ideal_witness`.

## Formalization Notes

- **Statement discrepancy on $\mathrm{char}(R / T) \neq 2$ in `\label{lem-2}`**: Literal
  $\mathrm{ringChar}(R / T) \neq 2$ fails on $R = M_2(\mathbb{Z} / 2\mathbb{Z}) \times \mathbb{Q}$
  with $T = \bot$, $I = \top$, and $d = (\mathrm{ad}_{E_{0,1}}, 0)$: here $d^2 = 0$, so
  $\lbrack d^2(x), x \rbrack x = 0 \in T$ on $I$, yet $d$ is not $T$-commuting at
  $(E_{0,0} + E_{1,0}, 0)$
  (`exists_ringChar_ne_two_forall_lie_apply_apply_mul_mem_not_isIdealCommutingOn`).
- **Statement discrepancy on the central-ideal conclusion in `\label{Cor-A}`**: At `arXiv.tex`
  lines 537--539, `\label{Cor-A}` invokes Bell and Martindale to conclude that $R$ contains a
  nonzero central ideal without assuming $d(I) \neq \{0\}$. On
  $R = M_2(\mathbb{Q}) \times M_2(\mathbb{Q})$ with $I = M_2(\mathbb{Q}) \times \{0\} \neq \bot$
  and $d = \mathrm{ad}_{(0, E_{0,1})} \neq 0$, $d$ vanishes on $I$ while $R$ has no nonzero central
  ideal (`exists_ne_zero_lie_mul_apply_eq_zero_no_central_ideal`). We provide both the
  unconditional commuting part and the central-ideal conclusion under `∃ x ∈ I, d x ≠ 0`.
-/

public section

namespace Papers.arxiv_2502_17965

open RingDerivation

/-! ### 1. Semiprime-ring commuting and Bell–Martindale central-ideal corollaries -/

section SemiprimeCorollaries

/-- On a possibly non-unital $2$-torsion-free semiprime associative ring $R$, if a derivation
$d : R \to R$ satisfies either $\lbrack d(x), x \rbrack d(x) = 0$ for all $x$ in a two-sided ideal
$I$ or $d(x) \lbrack d(x), x \rbrack = 0$ for all $x \in I$, then $d$ is commuting on $I$. -/
theorem isCommutingOn_of_forall_lie_mul_apply_eq_zero_or_apply_mul_lie_eq_zero
    {R : Type*} [NonUnitalRing R] [IsSemiprimeRing R] (I : TwoSidedIdeal R)
    (d : RingDerivation R) (hchar : ∀ x : R, (2 : ℕ) • x = 0 → x = 0)
    (h : (∀ x ∈ I, ⁅d x, x⁆ * d x = 0) ∨ ∀ x ∈ I, d x * ⁅d x, x⁆ = 0) :
    Ring.IsCommutingOn d I := by
  have hchar' : ∀ x : R, (2 : ℕ) • x ∈ (⊥ : TwoSidedIdeal R) → x ∈ (⊥ : TwoSidedIdeal R) :=
    fun x hx ↦ (TwoSidedIdeal.mem_bot R).mpr (hchar x ((TwoSidedIdeal.mem_bot R).mp hx))
  rcases h with h1 | h2
  · exact Ring.isIdealCommutingOn_bot_iff.mp <|
      isIdealCommutingOn_of_forall_lie_mul_apply_mem' I ⊥ d hchar'
        fun x hx ↦ (TwoSidedIdeal.mem_bot R).mpr (h1 x hx)
  · exact Ring.isIdealCommutingOn_bot_iff.mp <|
      isIdealCommutingOn_of_forall_apply_mul_lie_mem' I ⊥ d hchar'
        fun x hx ↦ (TwoSidedIdeal.mem_bot R).mpr (h2 x hx)

/-- On a possibly non-unital $2$-torsion-free semiprime associative ring $R$, if a derivation
$d : R \to R$ satisfies $d(I) \neq \{0\}$ on a two-sided ideal $I$ together with either
$\lbrack d(x), x \rbrack d(x) = 0$ for all $x \in I$ or $d(x) \lbrack d(x), x \rbrack = 0$ for all
$x \in I$, then $d$ is commuting on $I$ and $R$ contains a nonzero central two-sided ideal. -/
theorem isCommutingOn_and_exists_central_ideal_of_lie_mul_apply_eq_zero_or
    {R : Type*} [NonUnitalRing R] [IsSemiprimeRing R] (I : TwoSidedIdeal R)
    (d : RingDerivation R) (hchar : ∀ x : R, (2 : ℕ) • x = 0 → x = 0) (hdI : ∃ x ∈ I, d x ≠ 0)
    (h : (∀ x ∈ I, ⁅d x, x⁆ * d x = 0) ∨ ∀ x ∈ I, d x * ⁅d x, x⁆ = 0) :
    Ring.IsCommutingOn d I ∧ ∃ J : TwoSidedIdeal R, J ≠ ⊥ ∧ (J : Set R) ⊆ Set.center R := by
  have hcomm := isCommutingOn_of_forall_lie_mul_apply_eq_zero_or_apply_mul_lie_eq_zero I d hchar h
  exact ⟨hcomm, exists_central_twoSidedIdeal_ne_bot_of_isCommutingOn_ideal d hcomm hdI⟩

end SemiprimeCorollaries

/-! ### 2. Hypothesis-sharpness counterexamples and intended-domain non-vacuity witness -/

section CounterexamplesAndWitnesses

private lemma two_nsmul_eq_zero_of_rat_module {V : Type*} [AddCommGroup V] [Module ℚ V] {v : V}
    (hv : (2 : ℕ) • v = 0) : v = 0 := by
  have h2 : (2 : ℚ) • v = 0 := by rw [two_smul, ← two_nsmul, hv]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Counterexample on $R = M_2(\mathbb{Z} / 2\mathbb{Z}) \times \mathbb{Q}$ showing that in a ring
with a semiprime two-sided ideal $T$, the literal condition $\mathrm{ringChar}(R / T) \neq 2$
(without $2$-torsion-freeness of $R / T$) does not suffice to deduce that a derivation satisfying
$\lbrack d(d(x)), x \rbrack x \in T$ on $I$ is $T$-commuting on $I$. -/
theorem exists_ringChar_ne_two_forall_lie_apply_apply_mul_mem_not_isIdealCommutingOn :
    ∃ (I T : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ))
      (d : RingDerivation (Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ)),
      T.IsSemiprime ∧ I ≠ ⊥ ∧ T < I ∧
      ringChar ((Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ) ⧸ T) ≠ 2 ∧
      (∀ x ∈ I, ⁅d (d x), x⁆ * x ∈ T) ∧ ¬ Ring.IsIdealCommutingOn d T I := by
  obtain ⟨hsp, -, -, -⟩ := TwoSidedIdeal.isSemiprimeRing_matrix_zmod_two_prod_rat
  let e₀₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
  let d : RingDerivation (Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ) := prodEquiv (inner e₀₁, 0)
  have htop_ne : (⊤ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ)) ≠ ⊥ := fun hEq ↦
    one_ne_zero <| congrArg Prod.snd <|
      (TwoSidedIdeal.mem_bot _).mp (hEq ▸ TwoSidedIdeal.mem_top (x := (0, (1 : ℚ))) _)
  have hcz : CharZero ((Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ) ⧸
      (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ))) := ⟨fun m n hmn ↦ by
    let q := TwoSidedIdeal.Quotient.mkRingHom
      (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ))
    rw [← _root_.map_natCast q m, ← _root_.map_natCast q n,
      TwoSidedIdeal.Quotient.coe_mkRingHom] at hmn
    have heq : (m : Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ) = n :=
      sub_eq_zero.mp ((TwoSidedIdeal.mem_bot _).mp (TwoSidedIdeal.Quotient.eq.mp hmn))
    exact Nat.cast_injective (R := ℚ) (congrArg Prod.snd heq)⟩
  have he01_sq : e₀₁ * e₀₁ = 0 := by simp [e₀₁, (by decide : (1 : Fin 2) ≠ 0)]
  have hadd_self : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), M + M = 0 := fun M ↦ by
    ext i j; simp only [Matrix.add_apply, Matrix.zero_apply]
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc M i j + M i j = (2 : ZMod 2) * M i j := (two_mul (M i j)).symm
      _ = 0 := by rw [h2, zero_mul]
  have hd_sq : ∀ x : Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ, d (d x) = 0 := fun x ↦ by
    refine Prod.ext ?_ rfl
    change (d (d x)).1 = (0 : Matrix (Fin 2) (Fin 2) (ZMod 2))
    simp only [d, prodEquiv_apply, inner_def]
    have hexp : (x.1 * e₀₁ - e₀₁ * x.1) * e₀₁ - e₀₁ * (x.1 * e₀₁ - e₀₁ * x.1) =
        x.1 * (e₀₁ * e₀₁) + (e₀₁ * e₀₁) * x.1 - (e₀₁ * x.1 * e₀₁ + e₀₁ * x.1 * e₀₁) := by
      noncomm_ring
    rw [hexp, he01_sq, hadd_self (e₀₁ * x.1 * e₀₁), mul_zero, zero_mul, add_zero, sub_self]
  refine ⟨⊤, ⊥, d, hsp.isSemiprime_bot, htop_ne, bot_lt_iff_ne_bot.mpr htop_ne,
    by rw [ringChar.eq_zero]; decide, fun x _ ↦ ?_, fun hcomm ↦ ?_⟩
  · rw [hd_sq x, Ring.lie_def, zero_mul, mul_zero, sub_self, zero_mul]
    exact (⊥ : TwoSidedIdeal _).zero_mem
  · let X : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 0 1 + Matrix.single 1 0 1
    have hX := (TwoSidedIdeal.mem_bot _).mp
      (Ring.isIdealCommutingOn_iff.mp hcomm (X, 0) (TwoSidedIdeal.mem_top _))
    have hentry := congrArg (fun z : Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ ↦ z.1 0 0) hX
    simp only [d, prodEquiv_apply, inner_def, Ring.lie_def, Prod.mk_mul_mk, Prod.mk_sub_mk,
      Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, X, e₀₁, Matrix.add_apply,
      Matrix.single_apply, Prod.fst_zero, Matrix.zero_apply] at hentry
    exact absurd hentry (by decide)

/-- Counterexample on $R = M_2(\mathbb{Q}) \times M_2(\mathbb{Q})$ showing that on a characteristic
$0$, $2$-torsion-free semiprime ring $R$, the conditions $I \neq \bot$, $d \neq 0$,
$\lbrack d(x), x \rbrack d(x) = 0$ on $I$, and $d(x) \lbrack d(x), x \rbrack = 0$ on $I$ do not
imply the existence of a nonzero central two-sided ideal of $R$ without $d(I) \neq \{0\}$. -/
theorem exists_ne_zero_lie_mul_apply_eq_zero_no_central_ideal :
    ∃ (I : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ))
      (d : RingDerivation (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ)),
      IsSemiprimeRing (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) ∧
      ringChar (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) ≠ 2 ∧
      (∀ x : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ,
        (2 : ℕ) • x = 0 → x = 0) ∧
      I ≠ ⊥ ∧ d ≠ 0 ∧ (∀ x ∈ I, ⁅d x, x⁆ * d x = 0) ∧ (∀ x ∈ I, d x * ⁅d x, x⁆ = 0) ∧
      ¬ ∃ J : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ),
        J ≠ ⊥ ∧ (J : Set (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ)) ⊆
          Set.center (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) := by
  obtain ⟨hsp, ⟨I, d, hI_ne, hd_ne, -, hdI⟩, hnoJ⟩ :=
    exists_isCommutingOn_ideal_ne_zero_no_central_ideal_matrix_prod
  have hcz : CharZero (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) :=
    ⟨fun m n hmn ↦ Nat.cast_injective (R := ℚ)
      (congrArg (fun z : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ ↦ z.1 0 0) hmn)⟩
  exact ⟨I, d, hsp, by rw [ringChar.eq_zero]; decide,
    fun _ hx ↦ two_nsmul_eq_zero_of_rat_module hx, hI_ne, hd_ne,
    fun x hx ↦ by rw [hdI x hx, mul_zero], fun x hx ↦ by rw [hdI x hx, zero_mul], hnoJ⟩

/-- Joint non-degenerate intended-domain witness on the noncommutative $2$-torsion-free semiprime
ring $R = \mathbb{Q}[X] \times M_2(\mathbb{Q})$: there exist a proper nonzero two-sided ideal
$\bot < I < \top$ and a derivation $d : R \to R$ not commuting on `Set.univ` such that
$d(I) \neq \{0\}$, $\lbrack d(x), x \rbrack d(x) = 0$ and $d(x) \lbrack d(x), x \rbrack = 0$ on
$I$, $d$ commutes on $I$, and $R$ contains a nonzero central two-sided ideal. -/
theorem exists_intended_domain_semiprime_central_ideal_witness :
    IsSemiprimeRing (Polynomial ℚ × Matrix (Fin 2) (Fin 2) ℚ) ∧
      (∃ u v : Polynomial ℚ × Matrix (Fin 2) (Fin 2) ℚ, u * v ≠ v * u) ∧
      (∀ z : Polynomial ℚ × Matrix (Fin 2) (Fin 2) ℚ, (2 : ℕ) • z = 0 → z = 0) ∧
      ∃ (I : TwoSidedIdeal (Polynomial ℚ × Matrix (Fin 2) (Fin 2) ℚ))
        (d : RingDerivation (Polynomial ℚ × Matrix (Fin 2) (Fin 2) ℚ)),
        ⊥ < I ∧ I < ⊤ ∧ (∃ x ∈ I, d x ≠ 0) ∧ ¬ Ring.IsCommutingOn d Set.univ ∧
        (∀ x ∈ I, ⁅d x, x⁆ * d x = 0) ∧ (∀ x ∈ I, d x * ⁅d x, x⁆ = 0) ∧
        Ring.IsCommutingOn d I ∧
        ∃ J : TwoSidedIdeal (Polynomial ℚ × Matrix (Fin 2) (Fin 2) ℚ),
          J ≠ ⊥ ∧
          (J : Set (Polynomial ℚ × Matrix (Fin 2) (Fin 2) ℚ)) ⊆
            Set.center (Polynomial ℚ × Matrix (Fin 2) (Fin 2) ℚ) := by
  have hM_prime : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℚ) :=
    matrix_isPrimeRing_iff.mpr inferInstance
  have hP_sp : IsSemiprimeRing (Polynomial ℚ) :=
    isSemiprimeRing_iff_forall_mul_mul_eq_zero.mpr fun p hp ↦
      mul_self_eq_zero.mp (by simpa only [mul_one] using hp 1)
  have hchar : ∀ z : Polynomial ℚ × Matrix (Fin 2) (Fin 2) ℚ, (2 : ℕ) • z = 0 → z = 0 :=
    fun _ hz ↦ Prod.ext (two_nsmul_eq_zero_of_rat_module (congrArg Prod.fst hz))
      (two_nsmul_eq_zero_of_rat_module (congrArg Prod.snd hz))
  let e₀₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  let e₁₀ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
  let I := TwoSidedIdeal.ker (NonUnitalRingHom.snd (Polynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ))
  let d : RingDerivation (Polynomial ℚ × Matrix (Fin 2) (Fin 2) ℚ) :=
    prodEquiv (polynomialDerivative ℚ, inner e₀₁)
  have hdI_ne : ∃ x ∈ I, d x ≠ 0 := by
    refine ⟨(Polynomial.X, 0), (TwoSidedIdeal.mem_ker _).mpr rfl, fun h0 ↦ ?_⟩
    have hp : Polynomial.derivative (Polynomial.X : Polynomial ℚ) = 0 := congrArg Prod.fst h0
    rw [Polynomial.derivative_X] at hp
    exact one_ne_zero hp
  have hlie0 : ∀ x ∈ I, ⁅d x, x⁆ = 0 := fun x hx ↦ by
    have hx2 : x.2 = 0 := (TwoSidedIdeal.mem_ker _).mp hx
    exact Prod.ext (by simp [d, Ring.lie_def, mul_comm]) (by simp [d, hx2, Ring.lie_def])
  have hmul0 : ∀ x ∈ I, ⁅d x, x⁆ * d x = 0 := fun x hx ↦ by rw [hlie0 x hx, zero_mul]
  obtain ⟨hcomm, hJ⟩ := isCommutingOn_and_exists_central_ideal_of_lie_mul_apply_eq_zero_or I d
    hchar hdI_ne (Or.inl hmul0)
  have ⟨A₀, hA₀⟩ : ∃ A : Matrix (Fin 2) (Fin 2) ℚ, ⁅inner e₀₁ A, A⁆ ≠ 0 := by
    by_contra! hall
    exact not_isCommutingOn_inner_single_rat (Ring.isCommutingOn_iff.mpr fun A _ ↦ hall A)
  refine ⟨inferInstance, ⟨(0, e₀₁), (0, e₁₀), fun heq ↦ ?_⟩, hchar, I, d, ?_, ?_, hdI_ne, ?_,
    hmul0, fun x hx ↦ by rw [hlie0 x hx, mul_zero], hcomm, hJ⟩
  · have hmat := congrArg (fun z : Polynomial ℚ × Matrix (Fin 2) (Fin 2) ℚ ↦ z.2 0 0) heq
    simp only [Prod.mk_mul_mk, e₀₁, e₁₀, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.single_apply] at hmat
    norm_num at hmat
  · refine lt_of_le_not_ge bot_le fun hle ↦ ?_
    have h0 : ((1 : Polynomial ℚ), (0 : Matrix (Fin 2) (Fin 2) ℚ)) = 0 :=
      (TwoSidedIdeal.mem_bot _).mp (hle ((TwoSidedIdeal.mem_ker _).mpr rfl))
    exact one_ne_zero (congrArg Prod.fst h0)
  · refine lt_of_le_not_ge le_top fun hle ↦ ?_
    have hmem : ((0 : Polynomial ℚ), (1 : Matrix (Fin 2) (Fin 2) ℚ)) ∈ I :=
      hle (TwoSidedIdeal.mem_top _)
    exact one_ne_zero (congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ ↦ A 0 0)
      ((TwoSidedIdeal.mem_ker _).mp hmem))
  · exact fun huniv ↦ hA₀ (congrArg Prod.snd
      (Ring.isCommutingOn_iff.mp huniv (0, A₀) (Set.mem_univ _)))

/-- Joint non-degenerate intended-domain witness on
$R = M_2(\mathbb{Q}) \times (M_2(\mathbb{Q}) \times \mathbb{Q}[X])$: there exist two-sided ideals
$\bot < T < I < \top$ and a derivation $d : R \to R$ such that $T$ is semiprime but not prime,
$R / T$ is noncommutative and $2$-torsion-free, $d(I) \not\subseteq T$, $d$ is not commuting on
$I$ in $R$ itself ($\exists x \in I,\; \lbrack d(x), x \rbrack \neq 0$), $d$ is not $T$-commuting
on `Set.univ`, and all six semiprime-ideal differential hypotheses hold on $I$ together with
`Ring.IsIdealCommutingOn d T I`. -/
theorem exists_intended_domain_semiprime_ideal_witness :
    ∃ (I T : TwoSidedIdeal
        (Matrix (Fin 2) (Fin 2) ℚ × (Matrix (Fin 2) (Fin 2) ℚ × Polynomial ℚ)))
      (d : RingDerivation
        (Matrix (Fin 2) (Fin 2) ℚ × (Matrix (Fin 2) (Fin 2) ℚ × Polynomial ℚ))),
      ⊥ < T ∧ T < I ∧ I < ⊤ ∧ T.IsSemiprime ∧ ¬ T.IsPrime ∧
      (∃ u v : (Matrix (Fin 2) (Fin 2) ℚ × (Matrix (Fin 2) (Fin 2) ℚ × Polynomial ℚ)) ⧸ T,
        u * v ≠ v * u) ∧
      (∀ z : (Matrix (Fin 2) (Fin 2) ℚ × (Matrix (Fin 2) (Fin 2) ℚ × Polynomial ℚ)) ⧸ T,
        (2 : ℕ) • z = 0 → z = 0) ∧
      (∃ x ∈ I, d x ∉ T) ∧ (∃ x ∈ I, ⁅d x, x⁆ ≠ 0) ∧
      ¬ Ring.IsIdealCommutingOn d T Set.univ ∧
      (∀ x ∈ I, ⁅⁅d x, x⁆, x⁆ ∈ T) ∧
      (∀ x ∈ I, TwoSidedIdeal.Quotient.mk T ⁅⁅d x, x⁆, x⁆ ∈
        Set.center ((Matrix (Fin 2) (Fin 2) ℚ ×
          (Matrix (Fin 2) (Fin 2) ℚ × Polynomial ℚ)) ⧸ T)) ∧
      (∀ x ∈ I, ⁅d x, x⁆ * x ∈ T) ∧ (∀ x ∈ I, ⁅d (d x), x⁆ * x ∈ T) ∧
      (∀ x ∈ I, ⁅d x, x⁆ * d x ∈ T) ∧ (∀ x ∈ I, d x * ⁅d x, x⁆ ∈ T) ∧
      Ring.IsIdealCommutingOn d T I := by
  have hM_prime : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℚ) :=
    matrix_isPrimeRing_iff.mpr inferInstance
  have hP_sp : IsSemiprimeRing (Polynomial ℚ) :=
    isSemiprimeRing_iff_forall_mul_mul_eq_zero.mpr fun p hp ↦
      mul_self_eq_zero.mp (by simpa only [mul_one] using hp 1)
  let πT : (Matrix (Fin 2) (Fin 2) ℚ × (Matrix (Fin 2) (Fin 2) ℚ × Polynomial ℚ)) →ₙ+*
      Matrix (Fin 2) (Fin 2) ℚ × Polynomial ℚ :=
    { toFun := fun x ↦ (x.1, x.2.2), map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hπT_surj : Function.Surjective πT := fun y ↦ ⟨(y.1, (0, y.2)), rfl⟩
  let T := TwoSidedIdeal.ker πT
  let I := TwoSidedIdeal.ker
    (NonUnitalRingHom.fst (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ × Polynomial ℚ))
  let e₀₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  let e₁₀ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
  let d : RingDerivation (Matrix (Fin 2) (Fin 2) ℚ × (Matrix (Fin 2) (Fin 2) ℚ × Polynomial ℚ)) :=
    prodEquiv (inner e₀₁, prodEquiv (inner e₀₁, polynomialDerivative ℚ))
  have hmemT : ∀ x, x ∈ T ↔ x.1 = 0 ∧ x.2.2 = 0 := fun x ↦ by
    rw [TwoSidedIdeal.mem_ker]; exact Prod.ext_iff
  have hmemI : ∀ x, x ∈ I ↔ x.1 = 0 := fun _ ↦ TwoSidedIdeal.mem_ker _
  have hT_sp : T.IsSemiprime := by
    have hbot : (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ × Polynomial ℚ)).IsSemiprime :=
      (inferInstance : IsSemiprimeRing (Matrix (Fin 2) (Fin 2) ℚ × Polynomial ℚ)).isSemiprime_bot
    have hcomap :=
      (TwoSidedIdeal.comap_isSemiprime_iff_of_surjective πT hπT_surj (Q := ⊥)).mpr hbot
    rwa [TwoSidedIdeal.comap_bot_eq_ker] at hcomap
  have hd_comm : Ring.IsIdealCommutingOn d T I := Ring.isIdealCommutingOn_iff.mpr fun x hx ↦
    (hmemT _).mpr ⟨by simp [d, (hmemI x).mp hx, Ring.lie_def], by simp [d, Ring.lie_def, mul_comm]⟩
  have ⟨A₀, hA₀⟩ : ∃ A : Matrix (Fin 2) (Fin 2) ℚ, ⁅inner e₀₁ A, A⁆ ≠ 0 := by
    by_contra! hall
    exact not_isCommutingOn_inner_single_rat (Ring.isCommutingOn_iff.mpr fun A _ ↦ hall A)
  refine ⟨I, T, d, ?_, ?_, ?_, hT_sp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hd_comm⟩
  · refine lt_of_le_not_ge bot_le fun hle ↦ ?_
    have h0 := (TwoSidedIdeal.mem_bot _).mp (hle ((hmemT (0, (1, 0))).mpr ⟨rfl, rfl⟩))
    exact one_ne_zero (congrArg (fun z : Matrix (Fin 2) (Fin 2) ℚ ×
      (Matrix (Fin 2) (Fin 2) ℚ × Polynomial ℚ) ↦ z.2.1 0 0) h0)
  · refine lt_of_le_not_ge (fun x hx ↦ (hmemI x).mpr ((hmemT x).mp hx).1) fun hle ↦
      one_ne_zero ((hmemT (0, (0, 1))).mp (hle ((hmemI _).mpr rfl))).2
  · refine lt_of_le_not_ge le_top fun hle ↦
      one_ne_zero (congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ ↦ A 0 0)
        ((hmemI (1, (0, 0))).mp (hle (TwoSidedIdeal.mem_top _))))
  · intro hP
    rcases hP.mem_or_mem_of_forall_mul_mul_mem (a := (1, (0, 0))) (b := (0, (0, 1)))
      (fun _ ↦ (hmemT _).mpr ⟨by simp, by simp⟩) with ha | hb
    · exact one_ne_zero (congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ ↦ A 0 0) ((hmemT _).mp ha).1)
    · exact one_ne_zero ((hmemT _).mp hb).2
  · refine ⟨TwoSidedIdeal.Quotient.mk T (e₀₁, (0, 0)),
      TwoSidedIdeal.Quotient.mk T (e₁₀, (0, 0)), fun heq ↦ ?_⟩
    rw [← map_mul, ← map_mul, TwoSidedIdeal.Quotient.eq] at heq
    have hmat : e₀₁ * e₁₀ - e₁₀ * e₀₁ = 0 := ((hmemT _).mp heq).1
    have he01 : e₀₁ * e₁₀ = Matrix.single 0 0 1 := by simp [e₀₁, e₁₀]
    have he10 : e₁₀ * e₀₁ = Matrix.single 1 1 1 := by simp [e₀₁, e₁₀]
    rw [he01, he10] at hmat
    have hentry := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ ↦ A 0 0) hmat
    simp only [Matrix.sub_apply, Matrix.single_apply, Matrix.zero_apply] at hentry
    norm_num at hentry
  · intro z hz
    obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective T z
    rw [← map_nsmul, TwoSidedIdeal.Quotient.eq_zero_iff_mem, hmemT] at hz
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr ((hmemT x).mpr
      ⟨two_nsmul_eq_zero_of_rat_module hz.1, two_nsmul_eq_zero_of_rat_module hz.2⟩)
  · refine ⟨(0, (0, Polynomial.X)), (hmemI _).mpr rfl, fun hmem ↦ ?_⟩
    have hderiv : Polynomial.derivative (Polynomial.X : Polynomial ℚ) = 0 := ((hmemT _).mp hmem).2
    rw [Polynomial.derivative_X] at hderiv; exact one_ne_zero hderiv
  · exact ⟨(0, (A₀, 0)), (hmemI _).mpr rfl, fun h0 ↦ hA₀ (congrArg (fun z ↦ z.2.1) h0)⟩
  · exact fun huniv ↦ hA₀
      ((hmemT _).mp (Ring.isIdealCommutingOn_iff.mp huniv (A₀, (0, 0)) (Set.mem_univ _))).1
  · exact fun x hx ↦ by
      have hcommx := Ring.isIdealCommutingOn_iff.mp hd_comm x hx
      rw [Ring.lie_def]
      exact T.sub_mem (T.mul_mem_right _ x hcommx) (T.mul_mem_left x _ hcommx)
  · intro x hx
    have hlie : ⁅⁅d x, x⁆, x⁆ ∈ T := by
      have hcommx := Ring.isIdealCommutingOn_iff.mp hd_comm x hx
      rw [Ring.lie_def]
      exact T.sub_mem (T.mul_mem_right _ x hcommx) (T.mul_mem_left x _ hcommx)
    rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hlie, Semigroup.mem_center_iff]
    intro y; simp
  · exact fun x hx ↦ T.mul_mem_right _ x (Ring.isIdealCommutingOn_iff.mp hd_comm x hx)
  · exact fun x hx ↦ T.mul_mem_right _ x ((hmemT _).mpr
      ⟨by simp [d, (hmemI x).mp hx, Ring.lie_def], by simp [d, Ring.lie_def, mul_comm]⟩)
  · exact fun x hx ↦ T.mul_mem_right _ (d x) (Ring.isIdealCommutingOn_iff.mp hd_comm x hx)
  · exact fun x hx ↦ T.mul_mem_left (d x) _ (Ring.isIdealCommutingOn_iff.mp hd_comm x hx)

end CounterexamplesAndWitnesses

end Papers.arxiv_2502_17965
