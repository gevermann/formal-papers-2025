module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcom Mohamed, "Protocols for Univariate
   Sumcheck", arXiv:2505.00554, https://arxiv.org/abs/2505.00554. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00554.Defs

import CslibFrontier.Crypto.Protocols.FRI.Folding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 4.1 & 4.2 (Algebra): DGM Line Expansion, Degree Check, and Shift-Quotient Identities

Algebraic foundation for Sections 4.1 and 4.2 of Malcom Mohamed, *Protocols for Univariate
Sumcheck* (`arXiv:2505.00554`, `main.tex:526-646`):

- Even-odd domain agreement equivalence (`eval_eq_on_roots_iff_even_odd`, `main.tex:536-557`).
- Polynomial composition `composePoly` and affine-line expansion `lineExpansionCoeff g j`
  (`main.tex:559-574`), its degree bounds, `composePoly_foldPoly` (`eq:g_j`, `main.tex:601-603`),
  and `evenPart_oddPart_composePoly` (`main.tex:571-574`).
- Confirmation of the flaw in the original DGM check Eq. (3) (`dgm_original_flaw_witness`,
  `eq:dgmFlaw`, `main.tex:589-595`).
- Degree-check polynomial `reversePoly` / `degCheckPoly` (`degree_lt_of_degCheckPoly_eq_zero`,
  `main.tex:643`), shift-quotient identity Eq. (6) (`dgm_shift_quotient_identity`, `eq:q_j`,
  `main.tex:635-637`), and degree-corrected identity Eq. (5) (`dgm_degree_corrected_identity`,
  `eq:dgmFix`, `main.tex:624`).
-/

public section

namespace Papers.arxiv_2505_00554

open Polynomial MvPolynomial Cslib.Crypto.Protocols.FRI
open scoped BigOperators

/-! ### Even-odd domain equivalence and affine-line expansion (`main.tex:536-575`) -/

section EvenOddAndLineExpansion

variable {F : Type*} [Field F]

/-- **Even-odd domain agreement equivalence** (`main.tex:536-557`): for a primitive `2^(k+1)`-th
root of unity `ω`, two polynomials `p, p'` agree on `{ω^i | i < 2^(k+1)}` iff their even and odd
parts agree on `{(ω^2)^i | i < 2^k}`. -/
theorem eval_eq_on_roots_iff_even_odd {ω : F} {k : ℕ}
    (hω : IsPrimitiveRoot ω (2 ^ (k + 1))) (p p' : Polynomial F) :
    (∀ i : Fin (2 ^ (k + 1)), p.eval (ω ^ i.val) = p'.eval (ω ^ i.val)) ↔
      (∀ i : Fin (2 ^ k), (evenPart p).eval ((ω ^ 2) ^ i.val) =
        (evenPart p').eval ((ω ^ 2) ^ i.val)) ∧
      (∀ i : Fin (2 ^ k), (oddPart p).eval ((ω ^ 2) ^ i.val) =
        (oddPart p').eval ((ω ^ 2) ^ i.val)) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_isPrimitiveRoot_two_pow (by omega) hω
  have hω0 : ω ≠ 0 := hω.ne_zero (by positivity)
  have hneg : ω ^ (2 ^ k) = -1 := pow_two_pow_eq_neg_one hω
  constructor
  · intro h
    have hneg_eval : ∀ i : Fin (2 ^ k), p.eval (-(ω ^ i.val)) = p'.eval (-(ω ^ i.val)) := by
      intro i
      have hpow : -(ω ^ i.val) = ω ^ (i.val + 2 ^ k) := by
        rw [pow_add, hneg]; ring
      rw [hpow]
      exact h ⟨i.val + 2 ^ k, by rw [pow_succ']; omega⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hsq : (ω ^ 2) ^ i.val = (ω ^ i.val) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hsq, eval_evenPart_sq h2, eval_evenPart_sq h2,
        h ⟨i.val, by rw [pow_succ']; omega⟩, hneg_eval i]
    · have hsq : (ω ^ 2) ^ i.val = (ω ^ i.val) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      have hne : ω ^ i.val ≠ 0 := pow_ne_zero i.val hω0
      rw [hsq, eval_oddPart_sq h2 _ hne, eval_oddPart_sq h2 _ hne,
        h ⟨i.val, by rw [pow_succ']; omega⟩, hneg_eval i]
  · rintro ⟨hev, hod⟩ i
    let v : ℕ := i.val
    have hmod : (ω ^ v) ^ 2 = (ω ^ 2) ^ (v % 2 ^ k) := by
      have hdiv : 2 ^ k * (v / 2 ^ k) + v % 2 ^ k = v := Nat.div_add_mod v (2 ^ k)
      have h2k : 2 * (2 ^ k * (v / 2 ^ k)) = 2 ^ (k + 1) * (v / 2 ^ k) := by
        rw [pow_succ']; ring
      calc (ω ^ v) ^ 2 = ω ^ (2 * v) := by rw [← pow_mul, mul_comm]
        _ = ω ^ (2 * (2 ^ k * (v / 2 ^ k) + v % 2 ^ k)) := by rw [hdiv]
        _ = ω ^ (2 ^ (k + 1) * (v / 2 ^ k)) * ω ^ (2 * (v % 2 ^ k)) := by
          rw [mul_add, pow_add, h2k]
        _ = (ω ^ (2 ^ (k + 1))) ^ (v / 2 ^ k) * (ω ^ 2) ^ (v % 2 ^ k) := by
          rw [pow_mul, pow_mul]
        _ = (ω ^ 2) ^ (v % 2 ^ k) := by rw [hω.pow_eq_one, one_pow, one_mul]
    rw [eval_eq_evenPart_add_oddPart p, eval_eq_evenPart_add_oddPart p', hmod]
    have hlt : v % 2 ^ k < 2 ^ k := Nat.mod_lt v (by positivity)
    rw [hev ⟨v % 2 ^ k, hlt⟩, hod ⟨v % 2 ^ k, hlt⟩]

/-- Composing a `q`-variate polynomial `g` with `q` univariate polynomials `f : Fin q → F[X]`. -/
noncomputable def composePoly {q : ℕ} (g : MvPolynomial (Fin q) F)
    (f : Fin q → Polynomial F) : Polynomial F :=
  MvPolynomial.aeval f g

/-- Composing `g` with constant polynomials yields the constant polynomial `C (eval c g)`. -/
theorem composePoly_C {q : ℕ} (g : MvPolynomial (Fin q) F) (c : Fin q → F) :
    composePoly g (fun k => Polynomial.C (c k)) = Polynomial.C (MvPolynomial.eval c g) := by
  rw [composePoly]
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p k ih => simp [ih]

/-- Pointwise evaluation of `composePoly g f` at `x`. -/
theorem eval_composePoly {q : ℕ} (g : MvPolynomial (Fin q) F)
    (f : Fin q → Polynomial F) (x : F) :
    (composePoly g f).eval x = MvPolynomial.eval (fun k => (f k).eval x) g := by
  rw [composePoly, ← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply,
    MvPolynomial.aeval_eq_eval]

/-- Formal affine-line polynomial `g(a₁ + t b₁, ..., a_q + t b_q)` as a univariate polynomial in
`t` with coefficients in `MvPolynomial (Fin q × Bool) F` (`main.tex:561`). -/
noncomputable def lineExpansion {q : ℕ} (g : MvPolynomial (Fin q) F) :
    Polynomial (MvPolynomial (Fin q × Bool) F) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun k => Polynomial.C (MvPolynomial.X (k, false)) +
      Polynomial.X * Polynomial.C (MvPolynomial.X (k, true))) g

/-- The `j`-th affine-line component polynomial `g_j(a₁, b₁, ..., a_q, b_q)` (`main.tex:561`). -/
noncomputable def lineExpansionCoeff {q : ℕ} (g : MvPolynomial (Fin q) F) (j : ℕ) :
    MvPolynomial (Fin q × Bool) F :=
  (lineExpansion g).coeff j

/-- Degree bound for `lineExpansion g`: `(lineExpansion g).natDegree ≤ g.totalDegree`. -/
theorem natDegree_lineExpansion_le {q : ℕ} (g : MvPolynomial (Fin q) F) :
    (lineExpansion g).natDegree ≤ g.totalDegree := by
  classical
  conv_lhs => rw [g.as_sum, lineExpansion, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [RingHom.comp_apply, Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => ?_).trans (MvPolynomial.le_totalDegree hs)
  refine Polynomial.natDegree_pow_le.trans ?_
  have hlin : (Polynomial.C (MvPolynomial.X (k, false) : MvPolynomial (Fin q × Bool) F) +
      Polynomial.X * Polynomial.C (MvPolynomial.X (k, true))).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine Polynomial.natDegree_mul_le.trans ?_
    simp
  nlinarith

/-- Total-degree bound for every component `g_j`: `(lineExpansionCoeff g j).totalDegree ≤
g.totalDegree` (`main.tex:563`). -/
theorem totalDegree_lineExpansionCoeff_le {q : ℕ} (g : MvPolynomial (Fin q) F) (j : ℕ) :
    (lineExpansionCoeff g j).totalDegree ≤ g.totalDegree := by
  classical
  let lin (k : Fin q) : Polynomial (MvPolynomial (Fin q × Bool) F) :=
    Polynomial.C (MvPolynomial.X (k, false)) +
      Polynomial.X * Polynomial.C (MvPolynomial.X (k, true))
  have hcoeff_prod : ∀ (s : Fin q →₀ ℕ) (m : ℕ),
      ((s.prod fun k e => lin k ^ e).coeff m).totalDegree ≤ s.sum fun _ e => e := by
    intro s
    induction s using Finsupp.induction with
    | zero =>
      intro m
      simp only [Finsupp.prod_zero_index, Finsupp.sum_zero_index]
      rcases m with _ | m <;> simp [Polynomial.coeff_one]
    | single_add k e s hk he ih =>
      intro m
      have hsingle : (Finsupp.single k e).prod (fun k' e' => lin k' ^ e') = lin k ^ e :=
        Finsupp.prod_single_index (pow_zero _)
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        hsingle, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Polynomial.coeff_mul]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun ab hab => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ (ih ab.2))
      clear ih hab hk he s hsingle
      induction e generalizing ab with
      | zero =>
        rcases ab.1 with _ | n <;> simp [Polynomial.coeff_one]
      | succ e ihe =>
        rw [pow_succ, Polynomial.coeff_mul]
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun uv _ => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (ihe uv) ?_)
        rcases uv.2 with _ | n
        · simp [lin, MvPolynomial.totalDegree_X]
        · rcases n with _ | n
          · simp [lin, MvPolynomial.totalDegree_X]
          · simp [lin]
  rw [lineExpansionCoeff]
  conv_lhs => rw [g.as_sum, lineExpansion, map_sum, Polynomial.finsetSum_coeff]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, RingHom.comp_apply,
    Polynomial.coeff_C_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (hcoeff_prod s j).trans (MvPolynomial.le_totalDegree hs)

/-- General algebraic evaluation of the affine-line expansion over any commutative `F`-algebra
`A` (`main.tex:561`):
`g(a₁ + t * b₁, ..., a_q + t * b_q) = ∑ j < d + 1, t ^ j * g_j(a, b)` whenever
`g.totalDegree ≤ d`. -/
theorem aeval_lineExpansion {A : Type*} [CommRing A] [Algebra F A] {q d : ℕ}
    {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (a b : Fin q → A) (t : A) :
    MvPolynomial.aeval (fun k => a k + t * b k) g =
      ∑ j ∈ Finset.range (d + 1),
        t ^ j * MvPolynomial.aeval (fun kb : Fin q × Bool => if kb.2 then b kb.1 else a kb.1)
          (lineExpansionCoeff g j) := by
  let φ : MvPolynomial (Fin q × Bool) F →+* A :=
    (MvPolynomial.aeval (fun kb : Fin q × Bool => if kb.2 then b kb.1 else a kb.1)).toRingHom
  have hcomp : ∀ p : MvPolynomial (Fin q) F,
      Polynomial.eval₂ φ t (lineExpansion p) =
        MvPolynomial.aeval (fun k => a k + t * b k) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp [lineExpansion, φ]
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [lineExpansion, map_add, Polynomial.eval₂_add] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
    | mul_X p k ih =>
      simp only [lineExpansion, map_mul, Polynomial.eval₂_mul, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X] at ih ⊢
      rw [ih]
      simp only [φ, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
        Bool.false_eq_true, ↓reduceIte]
  rw [← hcomp g, Polynomial.eval₂_eq_sum_range' φ (Nat.lt_succ_of_le
    ((natDegree_lineExpansion_le g).trans hg))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lineExpansionCoeff, mul_comm]
  rfl

/-- **Equation (4) (`eq:g_j`, `main.tex:601-603`)** at polynomial level:
`g(f_{1,ev} + r f_{1,od}, ..., f_{q,ev} + r f_{q,od}) = ∑ j ≤ d, r^j * g_j(f_ev, f_od)`. -/
theorem composePoly_foldPoly {q d : ℕ} {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) (r : F) :
    composePoly g (fun k => foldPoly 2 (f k) r) =
      ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (r ^ j) *
          MvPolynomial.aeval
            (fun kb : Fin q × Bool => if kb.2 then oddPart (f kb.1) else evenPart (f kb.1))
            (lineExpansionCoeff g j) := by
  have h := aeval_lineExpansion (A := Polynomial F) hg
    (fun k => evenPart (f k)) (fun k => oddPart (f k)) (Polynomial.C r)
  simp only [← foldPoly_two_eq, ← map_pow] at h
  exact h

/-- **Even and odd parts of `P = g(f₁, ..., f_q)`** (`main.tex:571-574`):
`P_ev = ∑_{2j ≤ d} X^j * g_{2j}(f_ev, f_od)` and
`P_od = ∑_{2j+1 ≤ d} X^j * g_{2j+1}(f_ev, f_od)`. -/
theorem evenPart_oddPart_composePoly {q d : ℕ} {g : MvPolynomial (Fin q) F}
    (hg : g.totalDegree ≤ d) (f : Fin q → Polynomial F) :
    (evenPart (composePoly g f) =
      ∑ j ∈ Finset.range (d + 1),
        if j % 2 = 0 then
          Polynomial.X ^ (j / 2) *
            MvPolynomial.aeval
              (fun kb : Fin q × Bool => if kb.2 then oddPart (f kb.1) else evenPart (f kb.1))
              (lineExpansionCoeff g j)
        else 0) ∧
    (oddPart (composePoly g f) =
      ∑ j ∈ Finset.range (d + 1),
        if j % 2 = 1 then
          Polynomial.X ^ (j / 2) *
            MvPolynomial.aeval
              (fun kb : Fin q × Bool => if kb.2 then oddPart (f kb.1) else evenPart (f kb.1))
              (lineExpansionCoeff g j)
        else 0) := by
  let gEval (j : ℕ) : Polynomial F :=
    MvPolynomial.aeval
      (fun kb : Fin q × Bool => if kb.2 then oddPart (f kb.1) else evenPart (f kb.1))
      (lineExpansionCoeff g j)
  let pEv : Polynomial F :=
    ∑ j ∈ Finset.range (d + 1), if j % 2 = 0 then Polynomial.X ^ (j / 2) * gEval j else 0
  let pOd : Polynomial F :=
    ∑ j ∈ Finset.range (d + 1), if j % 2 = 1 then Polynomial.X ^ (j / 2) * gEval j else 0
  have hrecon : pEv.comp (Polynomial.X ^ 2) + Polynomial.X * pOd.comp (Polynomial.X ^ 2) =
      composePoly g f := by
    have hline := aeval_lineExpansion (A := Polynomial F) hg
      (fun k => (evenPart (f k)).comp (Polynomial.X ^ 2))
      (fun k => (oddPart (f k)).comp (Polynomial.X ^ 2)) Polynomial.X
    have hf : (fun k => (evenPart (f k)).comp (Polynomial.X ^ 2) +
        Polynomial.X * (oddPart (f k)).comp (Polynomial.X ^ 2)) = f :=
      funext fun k => evenPart_add_X_mul_oddPart (f k)
    rw [hf] at hline
    change _ = MvPolynomial.aeval f g
    rw [hline]
    simp only [pEv, pOd, Polynomial.sum_comp, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcomp_j : (gEval j).comp (Polynomial.X ^ 2) =
        MvPolynomial.aeval
          (fun kb : Fin q × Bool =>
            if kb.2 then (oddPart (f kb.1)).comp (Polynomial.X ^ 2)
            else (evenPart (f kb.1)).comp (Polynomial.X ^ 2))
          (lineExpansionCoeff g j) := by
      let evSq : Polynomial F →ₐ[F] Polynomial F := Polynomial.aeval (Polynomial.X ^ 2)
      have hevSq : ∀ p : Polynomial F, evSq p = p.comp (Polynomial.X ^ 2) := fun p =>
        (Polynomial.comp_eq_aeval (p := p) (q := Polynomial.X ^ 2)).symm
      rw [← hevSq, MvPolynomial.comp_aeval_apply]
      congr 1
      apply congrArg MvPolynomial.aeval
      funext kb
      cases kb.2 <;> simp [hevSq]
    rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
    · have hj : 2 * (j / 2) = j := by omega
      simp only [h0, ↓reduceIte, zero_ne_one, Polynomial.zero_comp, mul_zero, add_zero,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, hj, hcomp_j]
    · have hj : 2 * (j / 2) + 1 = j := by omega
      simp only [h1, one_ne_zero, ↓reduceIte, Polynomial.zero_comp, zero_add,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul,
        hcomp_j, ← mul_assoc, ← pow_succ', hj]
  have huniq := evenPart_oddPart_unique hrecon
  exact ⟨huniq.1.symm, huniq.2.symm⟩

/-- **Confirmation of the original DGM flaw (`eq:dgmFlaw`, `main.tex:589-595`)**:
for `m = 1`, `q = 1`, `g(u) = u²` (`d = 2`), `f(X) = X`, and `h = f² %ₘ (X² - 1) = 1`, the
honest polynomials `h'_j = g_j(f_ev, f_od) %ₘ (X - 1)` satisfy
`∑_{j=0}^2 X^j h'_j(X²) = X² ≠ 1 = h`, showing Eq. (3) fails as a polynomial identity. -/
theorem dgm_original_flaw_witness :
    let g : MvPolynomial (Fin 1) F := MvPolynomial.X 0 ^ 2
    let f : Fin 1 → Polynomial F := fun _ => Polynomial.X
    let h : Polynomial F := composePoly g f %ₘ (Polynomial.X ^ 2 - 1)
    let h' : ℕ → Polynomial F := fun j =>
      MvPolynomial.aeval
        (fun kb : Fin 1 × Bool => if kb.2 then oddPart (f kb.1) else evenPart (f kb.1))
        (lineExpansionCoeff g j) %ₘ (Polynomial.X ^ 1 - 1)
    (∑ j ∈ Finset.range 3, Polynomial.X ^ j * (h' j).comp (Polynomial.X ^ 2)) ≠ h := by
  intro g f h h'
  have hfev : evenPart (Polynomial.X : Polynomial F) = 0 := by
    ext t; rw [coeff_evenPart, Polynomial.coeff_X, Polynomial.coeff_zero]; simp; omega
  have hfod : oddPart (Polynomial.X : Polynomial F) = 1 := by
    ext t; rw [coeff_oddPart, Polynomial.coeff_X, Polynomial.coeff_one]
    rcases t with _ | t <;> simp
  let x0 : MvPolynomial (Fin 1 × Bool) F := MvPolynomial.X ((0 : Fin 1), false)
  let x1 : MvPolynomial (Fin 1 × Bool) F := MvPolynomial.X ((0 : Fin 1), true)
  have hline : lineExpansion g =
      Polynomial.C (x0 ^ 2) + Polynomial.C (2 * x0 * x1) * Polynomial.X +
        Polynomial.C (x1 ^ 2) * Polynomial.X ^ 2 := by
    simp only [g, lineExpansion, map_pow, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
      Polynomial.C_mul, Polynomial.C_ofNat, x0, x1]
    ring
  have hh'0 : h' 0 = 0 := by
    have hc : lineExpansionCoeff g 0 = x0 ^ 2 := by
      rw [lineExpansionCoeff, hline]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow]
      norm_num
    simp [h', hc, x0, f, hfev, Polynomial.zero_modByMonic]
  have hh'1 : h' 1 = 0 := by
    have hc : lineExpansionCoeff g 1 = 2 * x0 * x1 := by
      rw [lineExpansionCoeff, hline]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow]
      norm_num
    simp [h', hc, x0, x1, f, hfev, Polynomial.zero_modByMonic]
  have hh'2 : h' 2 = 1 := by
    have hc : lineExpansionCoeff g 2 = x1 ^ 2 := by
      rw [lineExpansionCoeff, hline]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow]
      norm_num
    have hmon : (Polynomial.X ^ 1 - 1 : Polynomial F).Monic := monic_X_pow_sub_one (by omega)
    have hdeg1 : (1 : Polynomial F).degree < (Polynomial.X ^ 1 - 1 : Polynomial F).degree := by
      rw [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C (by omega : 0 < 1) (1 : F),
        Polynomial.degree_C one_ne_zero]
      exact WithBot.coe_lt_coe.mpr (by omega)
    have haev : MvPolynomial.aeval
        (fun kb : Fin 1 × Bool => if kb.2 then oddPart (f kb.1) else evenPart (f kb.1))
        (lineExpansionCoeff g 2) = 1 := by
      simp [hc, x1, f, hfod]
    change MvPolynomial.aeval _ (lineExpansionCoeff g 2) %ₘ (Polynomial.X ^ 1 - 1) = 1
    rw [haev]
    exact (Polynomial.modByMonic_eq_self_iff hmon).mpr hdeg1
  have hh : h = 1 := by
    have hcomp : composePoly g f = Polynomial.X ^ 2 := by simp [composePoly, g, f]
    have hmon : (Polynomial.X ^ 2 - 1 : Polynomial F).Monic := monic_X_pow_sub_one (by omega)
    have hdeg1 : (1 : Polynomial F).degree < (Polynomial.X ^ 2 - 1 : Polynomial F).degree := by
      rw [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C (by omega : 0 < 2) (1 : F),
        Polynomial.degree_C one_ne_zero]
      exact WithBot.coe_lt_coe.mpr (by omega)
    change composePoly g f %ₘ (Polynomial.X ^ 2 - 1) = 1
    rw [hcomp]
    conv_lhs =>
      arg 1
      rw [show (Polynomial.X ^ 2 : Polynomial F) = 1 + (Polynomial.X ^ 2 - 1) by ring]
    rw [Polynomial.add_modByMonic, Polynomial.modByMonic_self hmon, add_zero]
    exact (Polynomial.modByMonic_eq_self_iff hmon).mpr hdeg1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hh'0, hh'1, hh'2, hh]
  simp only [Polynomial.zero_comp, mul_zero, add_zero, zero_add, Polynomial.one_comp, mul_one]
  intro heq
  have hc := congrArg (fun p : Polynomial F => p.coeff 2) heq
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one] at hc

end EvenOddAndLineExpansion

/-! ### Degree check, shift-quotient (`eq:q_j`), and degree-corrected (`eq:dgmFix`) identities -/

section DegreeCheckAndShift

variable {F : Type*} [Field F]

/-- The reversed polynomial `c(X) = X^(N - 1) * h(X⁻¹)` for `deg(h) < N` (`main.tex:654`). -/
noncomputable def reversePoly (N : ℕ) (h : Polynomial F) : Polynomial F :=
  ∑ k ∈ Finset.range N, Polynomial.C (h.coeff k) * Polynomial.X ^ (N - 1 - k)

/-- `reversePoly N h` has `natDegree ≤ N - 1`. -/
theorem natDegree_reversePoly_le (N : ℕ) (h : Polynomial F) :
    (reversePoly N h).natDegree ≤ N - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (Polynomial.natDegree_X_pow_le _).trans (Nat.sub_le _ _)

/-- Evaluating `reversePoly N h` at nonzero `x` equals `x^(N - 1) * h(x⁻¹)` when `deg(h) < N`
(`main.tex:643, 659`). -/
theorem eval_reversePoly {N : ℕ} (hN : 0 < N) {h : Polynomial F} (hdeg : h.degree < N)
    {x : F} (hx : x ≠ 0) :
    (reversePoly N h).eval x = x ^ (N - 1) * h.eval x⁻¹ := by
  have hnat : h.natDegree < N := by
    by_cases h0 : h = 0
    · simp [h0, hN]
    · rw [Polynomial.degree_eq_natDegree h0] at hdeg
      exact_mod_cast hdeg
  rw [reversePoly, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' hnat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hklt : k < N := Finset.mem_range.mp hk
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    inv_pow]
  have hexp : x ^ (N - 1 - k) * x ^ k = x ^ (N - 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hxpow : x ^ k ≠ 0 := pow_ne_zero k hx
  calc h.coeff k * x ^ (N - 1 - k)
      = h.coeff k * (x ^ (N - 1 - k) * x ^ k) * (x ^ k)⁻¹ := by
        rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hxpow, mul_one]
    _ = x ^ (N - 1) * (h.coeff k * (x ^ k)⁻¹) := by rw [hexp]; ring

/-- Polynomial form of the degree check `X^D * c(X) - ∑_{k=0}^D h[k] * X^(N - 1 + D - k)`:
vanishes at nonzero `x` iff `c(x) = x^(N - 1) * h(x⁻¹)`. -/
noncomputable def degCheckPoly (D N : ℕ) (h c : Polynomial F) : Polynomial F :=
  Polynomial.X ^ D * c -
    ∑ k ∈ Finset.range (D + 1), Polynomial.C (h.coeff k) * Polynomial.X ^ (N - 1 + D - k)

/-- On nonzero `x`, `degCheckPoly D N h c` vanishes iff `c(x) = x^(N - 1) * h(x⁻¹)`. -/
theorem degCheckPoly_eval_eq_zero_iff {D N : ℕ} {h c : Polynomial F}
    (hh : h.natDegree ≤ D) {x : F} (hx : x ≠ 0) :
    (degCheckPoly D N h c).eval x = 0 ↔ c.eval x = x ^ (N - 1) * h.eval x⁻¹ := by
  have hxD : x ^ D ≠ 0 := pow_ne_zero D hx
  have hsum : (∑ k ∈ Finset.range (D + 1),
      Polynomial.C (h.coeff k) * Polynomial.X ^ (N - 1 + D - k)).eval x =
      x ^ D * (x ^ (N - 1) * h.eval x⁻¹) := by
    rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hh),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      inv_pow]
    have hxpow : x ^ k ≠ 0 := pow_ne_zero k hx
    have hexp : x ^ (N - 1 + D - k) * x ^ k = x ^ D * x ^ (N - 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega), pow_add, mul_comm]
    calc h.coeff k * x ^ (N - 1 + D - k)
        = h.coeff k * (x ^ (N - 1 + D - k) * x ^ k) * (x ^ k)⁻¹ := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hxpow, mul_one]
      _ = x ^ D * (x ^ (N - 1) * (h.coeff k * (x ^ k)⁻¹)) := by rw [hexp]; ring
  rw [degCheckPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, hsum, sub_eq_zero, mul_right_inj' hxD]

/-- Degree bound for `degCheckPoly D N h c`: `natDegree ≤ max (2 * D) (D + N - 1)`. -/
theorem natDegree_degCheckPoly_le {D N : ℕ} (hN : 0 < N) {h c : Polynomial F}
    (hc : c.natDegree ≤ D) :
    (degCheckPoly D N h c).natDegree ≤ max (2 * D) (D + N - 1) := by
  rw [degCheckPoly]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine Polynomial.natDegree_mul_le.trans ?_
    have hX := Polynomial.natDegree_X_pow_le (R := F) D
    omega
  · refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_).trans (le_max_right _ _)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_X_pow_le _).trans (by omega)

/-- **Soundness of the degree check** (`main.tex:643`): if `degCheckPoly D N h c = 0` and
`h.natDegree ≤ D`, then `h.degree < N`. -/
theorem degree_lt_of_degCheckPoly_eq_zero {D N : ℕ} (hN : 0 < N) {h c : Polynomial F}
    (hh : h.natDegree ≤ D) (hzero : degCheckPoly D N h c = 0) :
    h.degree < N := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  by_cases hkle : k ≤ D
  · have hm : N - 1 + D - k < D := by omega
    have hcoeff := congrArg (fun p : Polynomial F => p.coeff (N - 1 + D - k)) hzero
    rw [degCheckPoly, Polynomial.coeff_sub, Polynomial.coeff_zero, sub_eq_zero] at hcoeff
    have hlhs : (Polynomial.X ^ D * c).coeff (N - 1 + D - k) = 0 :=
      (Polynomial.coeff_X_pow_mul' c D (N - 1 + D - k)).trans (ite_eq_right (by omega))
    rw [hlhs, Polynomial.finsetSum_coeff] at hcoeff
    have hsum : (∑ j ∈ Finset.range (D + 1),
        (Polynomial.C (h.coeff j) * Polynomial.X ^ (N - 1 + D - j)).coeff (N - 1 + D - k)) =
        h.coeff k := by
      rw [Finset.sum_eq_single k]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro j hj hjk
        have hjle : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hne : N - 1 + D - k ≠ N - 1 + D - j := by omega
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · intro hk'
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkle)) hk'
    rw [hsum] at hcoeff
    exact hcoeff.symm
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Polynomial constructed from `a` field coefficients `qs : Fin a → F`, of degree `< a`. -/
noncomputable def quotPolyOfCoeffs (a : ℕ) (qs : Fin a → F) : Polynomial F :=
  ∑ l : Fin a, Polynomial.C (qs l) * Polynomial.X ^ l.val

/-- `quotPolyOfCoeffs a qs = 0` when `a = 0`. -/
theorem quotPolyOfCoeffs_eq_zero {a : ℕ} (ha : a = 0) (qs : Fin a → F) :
    quotPolyOfCoeffs a qs = 0 := by
  subst ha
  simp [quotPolyOfCoeffs]

/-- Degree bound for `quotPolyOfCoeffs a qs`. -/
theorem degree_quotPolyOfCoeffs_lt (a : ℕ) (qs : Fin a → F) :
    (quotPolyOfCoeffs a qs).degree < a := by
  rw [quotPolyOfCoeffs]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe a)).mpr fun l _ => ?_
  refine (Polynomial.degree_mul_le _ _).trans_lt ?_
  have hc : (Polynomial.C (qs l)).degree ≤ 0 := Polynomial.degree_C_le
  have hX : (Polynomial.X ^ l.val : Polynomial F).degree ≤ (l.val : WithBot ℕ) :=
    Polynomial.degree_X_pow_le l.val
  have hle : (Polynomial.C (qs l)).degree + (Polynomial.X ^ l.val : Polynomial F).degree ≤
      (l.val : WithBot ℕ) := by simpa using add_le_add hc hX
  exact hle.trans_lt (WithBot.coe_lt_coe.mpr l.isLt)

/-- `natDegree` bound for `quotPolyOfCoeffs a qs`: `natDegree ≤ a - 1`. -/
theorem natDegree_quotPolyOfCoeffs_le (a : ℕ) (qs : Fin a → F) :
    (quotPolyOfCoeffs a qs).natDegree ≤ a - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (Polynomial.natDegree_X_pow_le _).trans (by omega)

/-- Honest shift quotient `q_j = ∑_{l < a} h_j[l] X^l` (`main.tex:655`). -/
noncomputable def shiftQuotCoeffs (a : ℕ) (h : Polynomial F) : Fin a → F :=
  fun l => h.coeff l.val

/-- **Shift-quotient identity** (`eq:q_j`, `main.tex:635-637`): for `0 < N`, `a < N`, and
`h'` of degree `< N`, setting `h = (X^a * h') %ₘ (X^N - 1)` and `q = ∑_{l < a} h[l] X^l` gives
`X^a * h' = h + q * (X^N - 1)`. -/
theorem dgm_shift_quotient_identity {N a : ℕ} (ha : a < N) {h' : Polynomial F}
    (hh' : h'.degree < N) :
    let h := (Polynomial.X ^ a * h') %ₘ (Polynomial.X ^ N - 1)
    Polynomial.X ^ a * h' =
      h + quotPolyOfCoeffs a (shiftQuotCoeffs a h) * (Polynomial.X ^ N - 1) := by
  intro h
  have hN : 0 < N := by omega
  have hmon : (Polynomial.X ^ N - 1 : Polynomial F).Monic := monic_X_pow_sub_one hN
  have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ a * h') (Polynomial.X ^ N - 1)
  set q := (Polynomial.X ^ a * h') /ₘ (Polynomial.X ^ N - 1)
  have hq_eq : q = quotPolyOfCoeffs a (shiftQuotCoeffs a h) := by
    have hh_deg : h.degree < N :=
      (Polynomial.degree_modByMonic_lt (Polynomial.X ^ a * h') hmon).trans_eq (by
        rw [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C hN (1 : F)])
    have hq_deg : q.degree < a := by
      by_contra hge
      push Not at hge
      have hmul_deg : ((Polynomial.X ^ N - 1) * q).degree = N + q.degree := by
        rw [Polynomial.degree_mul, ← Polynomial.C_1, Polynomial.degree_X_pow_sub_C hN (1 : F)]
      have hle_lhs : (Polynomial.X ^ a * h').degree < ((a + N : ℕ) : WithBot ℕ) := by
        refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        have hXa : (Polynomial.X ^ a : Polynomial F).degree ≤ (a : WithBot ℕ) :=
          Polynomial.degree_X_pow_le a
        have hadd : ((a : ℕ) : WithBot ℕ) + (N : ℕ) = ((a + N : ℕ) : WithBot ℕ) := by norm_cast
        rw [← hadd]
        exact (add_le_add hXa le_rfl).trans_lt (WithBot.add_lt_add_left WithBot.coe_ne_bot hh')
      have hge_rhs : ((a + N : ℕ) : WithBot ℕ) ≤ (h + (Polynomial.X ^ N - 1) * q).degree := by
        have hlt_h : h.degree < ((Polynomial.X ^ N - 1) * q).degree := by
          rw [hmul_deg]
          have h0le : (0 : WithBot ℕ) ≤ q.degree :=
            (WithBot.coe_le_coe.mpr (Nat.zero_le a)).trans hge
          have hNle : (N : WithBot ℕ) ≤ (N : WithBot ℕ) + q.degree := by
            simpa using add_le_add_right h0le (N : WithBot ℕ)
          exact hh_deg.trans_le hNle
        rw [Polynomial.degree_add_eq_right_of_degree_lt hlt_h, hmul_deg]
        have hadd : ((a + N : ℕ) : WithBot ℕ) = (N : WithBot ℕ) + (a : WithBot ℕ) := by
          norm_cast; omega
        rw [hadd]
        exact add_le_add le_rfl hge
      change h + (Polynomial.X ^ N - 1) * q = Polynomial.X ^ a * h' at hdiv
      rw [hdiv] at hge_rhs
      exact not_lt_of_ge hge_rhs hle_lhs
    ext l
    by_cases hl : l < a
    · have hc := congrArg (fun p : Polynomial F => p.coeff l) hdiv
      have hlhs : (Polynomial.X ^ a * h').coeff l = 0 :=
        (Polynomial.coeff_X_pow_mul' h' a l).trans (ite_eq_right (by omega))
      have hmul_c : ((Polynomial.X ^ N - 1) * q).coeff l = -q.coeff l := by
        rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
          ite_eq_right (by omega), zero_sub]
      rw [Polynomial.coeff_add, hmul_c, hlhs] at hc
      have hql : q.coeff l = h.coeff l := by
        have hsub : h.coeff l - q.coeff l = 0 := by rw [sub_eq_add_neg]; exact hc
        exact (sub_eq_zero.mp hsub).symm
      rw [hql, quotPolyOfCoeffs, Polynomial.finsetSum_coeff,
        Finset.sum_eq_single (⟨l, hl⟩ : Fin a)]
      · simp [shiftQuotCoeffs, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro m _ hm
        have hne : m.val ≠ l := fun h => hm (Fin.ext h)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hale_nat : a ≤ l := by omega
      have hale : (a : WithBot ℕ) ≤ (l : WithBot ℕ) := WithBot.coe_le_coe.mpr hale_nat
      have hq0 : q.coeff l = 0 := Polynomial.coeff_eq_zero_of_degree_lt (hq_deg.trans_le hale)
      have hr0 : (quotPolyOfCoeffs a (shiftQuotCoeffs a h)).coeff l = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt ((degree_quotPolyOfCoeffs_lt a _).trans_le hale)
      rw [hq0, hr0]
  rw [← hq_eq, mul_comm q]
  exact hdiv.symm

/-- **Degree-corrected identity (`eq:dgmFix`, `main.tex:624`)**: if `h = composePoly g f %ₘ
(X^(2^(k+1)) - 1)` and `h_j = (X^(j/2) * g_j(f_ev, f_od)) %ₘ (X^(2^k) - 1)`, then
`h(X) = ∑_{j=0}^d (if j % 2 = 0 then h_j(X²) else X * h_j(X²))`. -/
theorem dgm_degree_corrected_identity {ω : F} {k q d : ℕ}
    (hω : IsPrimitiveRoot ω (2 ^ (k + 1))) {g : MvPolynomial (Fin q) F} (hg : g.totalDegree ≤ d)
    (f : Fin q → Polynomial F) :
    composePoly g f %ₘ (Polynomial.X ^ (2 ^ (k + 1)) - 1) =
      ∑ j ∈ Finset.range (d + 1),
        if j % 2 = 0 then
          ((Polynomial.X ^ (j / 2) *
            MvPolynomial.aeval
              (fun kb : Fin q × Bool => if kb.2 then oddPart (f kb.1) else evenPart (f kb.1))
              (lineExpansionCoeff g j)) %ₘ (Polynomial.X ^ (2 ^ k) - 1)).comp (Polynomial.X ^ 2)
        else
          Polynomial.X *
            ((Polynomial.X ^ (j / 2) *
              MvPolynomial.aeval
                (fun kb : Fin q × Bool => if kb.2 then oddPart (f kb.1) else evenPart (f kb.1))
                (lineExpansionCoeff g j)) %ₘ (Polynomial.X ^ (2 ^ k) - 1)).comp
              (Polynomial.X ^ 2) := by
  let N := 2 ^ k
  let h := composePoly g f %ₘ (Polynomial.X ^ (2 ^ (k + 1)) - 1)
  let hj (j : ℕ) :=
    (Polynomial.X ^ (j / 2) *
      MvPolynomial.aeval
        (fun kb : Fin q × Bool => if kb.2 then oddPart (f kb.1) else evenPart (f kb.1))
        (lineExpansionCoeff g j)) %ₘ (Polynomial.X ^ N - 1)
  have hN : 0 < N := by positivity
  have h2N : 2 * N = 2 ^ (k + 1) := by rw [pow_succ']
  have hmonN : (Polynomial.X ^ N - 1 : Polynomial F).Monic := monic_X_pow_sub_one hN
  have hmon2N : (Polynomial.X ^ (2 ^ (k + 1)) - 1 : Polynomial F).Monic :=
    monic_X_pow_sub_one (by positivity)
  have hdeg_hj : ∀ j, (hj j).degree < N := fun j =>
    (Polynomial.degree_modByMonic_lt _ hmonN).trans_eq (by
      rw [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C hN (1 : F)])
  let rhs : Polynomial F :=
    ∑ j ∈ Finset.range (d + 1),
      if j % 2 = 0 then (hj j).comp (Polynomial.X ^ 2)
      else Polynomial.X * (hj j).comp (Polynomial.X ^ 2)
  change h = rhs
  have hdeg_h : h.degree < (2 ^ (k + 1) : ℕ) :=
    (Polynomial.degree_modByMonic_lt _ hmon2N).trans_eq (by
      rw [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C (by positivity) (1 : F)])
  have hdeg_rhs : rhs.degree < (2 ^ (k + 1) : ℕ) := by
    have hrhs_eq : rhs =
        (∑ j ∈ Finset.range (d + 1), if j % 2 = 0 then hj j else 0).comp (Polynomial.X ^ 2) +
        Polynomial.X *
          (∑ j ∈ Finset.range (d + 1), if j % 2 = 1 then hj j else 0).comp (Polynomial.X ^ 2) := by
      simp only [rhs, Polynomial.sum_comp, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hrhs_eq, ← h2N]
    have hsumEv : (∑ j ∈ Finset.range (d + 1), if j % 2 = 0 then hj j else 0).degree < N := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun j _ => ?_
      split_ifs
      · exact hdeg_hj j
      · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe N
    have hsumOd : (∑ j ∈ Finset.range (d + 1), if j % 2 = 1 then hj j else 0).degree < N := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun j _ => ?_
      split_ifs
      · exact hdeg_hj j
      · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe N
    let ps : Fin 2 → Polynomial F := fun r =>
      if r.val = 0 then ∑ j ∈ Finset.range (d + 1), if j % 2 = 0 then hj j else 0
      else ∑ j ∈ Finset.range (d + 1), if j % 2 = 1 then hj j else 0
    have hrec : reconstructPoly 2 ps =
        (∑ j ∈ Finset.range (d + 1), if j % 2 = 0 then hj j else 0).comp (Polynomial.X ^ 2) +
        Polynomial.X *
          (∑ j ∈ Finset.range (d + 1), if j % 2 = 1 then hj j else 0).comp (Polynomial.X ^ 2) := by
      simp [reconstructPoly, ps, Fin.sum_univ_two]
    rw [← hrec]
    refine degree_reconstructPoly_lt (by omega : 0 < 2) fun r => ?_
    fin_cases r <;> simpa [ps] using ‹_›
  have hinj : Set.InjOn (fun i : Fin (2 ^ (k + 1)) => ω ^ i.val)
      (Finset.univ : Finset (Fin (2 ^ (k + 1)))) :=
    fun i _ j _ hij => Fin.ext (hω.pow_inj i.isLt j.isLt hij)
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hinj ?_ ?_ fun i _ => ?_
  · simpa using hdeg_h
  · simpa using hdeg_rhs
  · have hpow2N : (ω ^ i.val) ^ (2 ^ (k + 1)) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    have hpowN : ((ω ^ i.val) ^ 2) ^ N = 1 := by
      rw [← pow_mul, h2N]; exact hpow2N
    rw [show h.eval (ω ^ i.val) = (composePoly g f).eval (ω ^ i.val) from
        eval_modByMonic_X_pow_sub_one hpow2N _,
      eval_eq_evenPart_add_oddPart (composePoly g f)]
    have hevod := evenPart_oddPart_composePoly hg f
    rw [hevod.1, hevod.2]
    simp only [rhs, Polynomial.eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
    · simp only [h0, ↓reduceIte, zero_ne_one, Polynomial.eval_zero, mul_zero, add_zero,
        Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
      have hmod_j := eval_modByMonic_X_pow_sub_one hpowN
        (Polynomial.X ^ (j / 2) * MvPolynomial.aeval
          (fun kb : Fin q × Bool => if kb.2 then oddPart (f kb.1) else evenPart (f kb.1))
          (lineExpansionCoeff g j))
      simpa [hj] using hmod_j.symm
    · simp only [h1, one_ne_zero, ↓reduceIte, Polynomial.eval_zero, zero_add,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_pow]
      congr 1
      have hmod_j := eval_modByMonic_X_pow_sub_one hpowN
        (Polynomial.X ^ (j / 2) * MvPolynomial.aeval
          (fun kb : Fin q × Bool => if kb.2 then oddPart (f kb.1) else evenPart (f kb.1))
          (lineExpansionCoeff g j))
      simpa [hj] using hmod_j.symm

end DegreeCheckAndShift

end Papers.arxiv_2505_00554
