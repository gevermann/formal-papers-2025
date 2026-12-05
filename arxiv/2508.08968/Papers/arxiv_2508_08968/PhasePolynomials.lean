module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Niepel, "Parseval-type identities
   for Gowers uniformity norms in finite abelian groups", arXiv:2508.08968,
   https://arxiv.org/abs/2508.08968. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2508_08968.UniformityNorms
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Phase Polynomials and Uniformity Norm Maximizers

Formalization of Remark 3.11 (Section 3, lines 539–542) of Martin Niepel's *Parseval-type
identities for Gowers uniformity norms in finite abelian groups* (`arXiv:2508.08968v1`) under
standard Lean axioms:

1. Additive discrete derivatives (`addDeriv`, `iteratedAddDeriv`), polynomial maps of degree at
   most $k$ into abelian groups (`IsPolyMap`), unit-circle phase exponentials (`phaseExp`), and
   phase polynomials $x \mapsto e(P(x))$ (`IsPhasePolynomial`).
2. Exact inverse characterization for unit-bounded functions maximizing $U^{d+1}$: for any finite
   abelian group $G$ and $f : G \to \mathbb{C}$ with $\|f(x)\| \le 1$ everywhere,
   $\|f\|_{U^{d+1}} = 1$ (equivalently $\|f\|_{U^{\mathrm{Fin}(d+1), 1}} = 1$) if and only if $f$
   is a phase polynomial of degree at most $d$.
3. Degree sensitivity of generalized uniformity norms $U^{A, l}$ on phase polynomials: the sharp
   composition theorem $P \circ p \in \mathcal{P}^{A, k l}(H)$ showing $\|f\|_{U^{A, l}} = 1$
   whenever $f$ is a degree-$k$ phase polynomial with $0 \le l$ and $k l < |A|$, together with a
   concrete counterexample on $G = \mathbb{Z}/3\mathbb{Z}$, $A = \mathrm{Fin}\,4$, $l = 2$, $k = 2$
   showing that the bound $k \le |A| - l$ does not suffice when $l \ge 2$.

## Main declarations

* `addDeriv`, `iteratedAddDeriv`, `IsPolyMap`, `phaseExp`, `IsPhasePolynomial`: discrete additive
  derivatives, polynomial maps into abelian groups, unit-circle phase exponentials, and phase
  polynomials.
* `uNorm_le_one`, `uNorm_eq_one_iff_forall_multDeriv_eq_one`, `multDeriv_phaseExp`,
  `alternatingSum_parallelepiped_eq_iteratedAddDeriv`, `multDeriv_parallelepiped_phaseExp`,
  `uNorm_fin_succ_one_eq_one_iff_isPhasePolynomial`,
  `gowersNorm_succ_eq_one_iff_isPhasePolynomial`: unit-bound characterization of $U^{A, l}$
  maximizers and the exact $U^{d+1}$ phase-polynomial inverse theorem.
* `comp_isPolyMap_mem_higherDegreeCube`, `uNorm_eq_one_of_isPhasePolynomial`,
  `uNorm_one_eq_one_of_isPhasePolynomial`, `quadPolyZMod3`, `quadPhaseZMod3`,
  `isPhasePolynomial_two_quadPhaseZMod3`, `remark_3_11_degree_bound_counterexample`: sharp degree
  bound $k l < |A|$ for generalized uniformity norms and the $\mathbb{Z}/3\mathbb{Z}$ degree-$2$
  counterexample on $\mathrm{Fin}\,4$ at $l = 2$.

## Source correspondence

* `main.tex` (`\label{sec:norms}`, Section 3, Remark 3.11):
  * Remark 3.11, first paragraph (lines 539–540): `IsPolyMap`, `phaseExp`, `IsPhasePolynomial`,
    `uNorm_fin_succ_one_eq_one_iff_isPhasePolynomial`,
    `gowersNorm_succ_eq_one_iff_isPhasePolynomial`.
  * Remark 3.11, second paragraph (lines 541–542): `comp_isPolyMap_mem_higherDegreeCube`,
    `uNorm_eq_one_of_isPhasePolynomial`, `uNorm_one_eq_one_of_isPhasePolynomial`,
    `remark_3_11_degree_bound_counterexample`.

## Formalization Notes

* In `main.tex` lines 541–542 (second paragraph of Remark 3.11 in `arXiv:2508.08968v1`), the remark
  states that $\|f\|_{U^{A, l}} = 1$ whenever $f$ is a phase polynomial of degree at most $d - l$
  (where $d = |A|$). Composing a degree-$k$ polynomial map $P : G \to \mathbb{R}/\mathbb{Z}$ with a
  degree-$l$ cube $p \in \mathcal{P}^{A, l}(G)$ produces a cube of degree $k l$ rather than
  $k + l$: for $d = 4$, $l = 2$, $G = \mathbb{Z}/3\mathbb{Z}$, the quadratic phase polynomial
  $f(x) = e(x^2 / 3)$ has degree $2 = d - l$ and $\|f\|_{U^3} = 1$, yet $\|f\|_{U^{\mathrm{Fin}\,4,
  2}} < 1$ (`remark_3_11_degree_bound_counterexample`). The conclusion $\|f\|_{U^{A, l}} = 1$ holds
  under the sharp product condition $k l < |A|$ (`uNorm_eq_one_of_isPhasePolynomial`), which
  coincides with $k \le d - 1$ when $l = 1$.
-/

public section

open Finset
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2508_08968

/-! ### Polynomial Maps into Abelian Groups and Phase Exponentials -/

section PolynomialMaps

/-- Additive discrete derivative $(\Delta_h P)(x) = P(x + h) - P(x)$ of a map from an additive type
into an additive commutative group. -/
def addDeriv {G H : Type*} [Add G] [AddCommGroup H] (h : G) (P : G → H) : G → H :=
  fun x ↦ P (x + h) - P x

/-- Definitional unfolding of `addDeriv`. -/
theorem addDeriv_def {G H : Type*} [Add G] [AddCommGroup H] (h : G) (P : G → H) :
    addDeriv h P = fun x ↦ P (x + h) - P x := by rfl

/-- Pointwise evaluation of `addDeriv`. -/
@[simp, grind =] theorem addDeriv_apply {G H : Type*} [Add G] [AddCommGroup H] (h : G)
    (P : G → H) (x : G) : addDeriv h P x = P (x + h) - P x := by rfl

/-- `addDeriv` of a constant map vanishes. -/
@[simp] theorem addDeriv_const {G H : Type*} [Add G] [AddCommGroup H] (h : G) (c : H) :
    addDeriv h (fun _ : G ↦ c) = 0 := by ext x; simp

/-- `addDeriv` of the zero map vanishes. -/
@[simp] theorem addDeriv_zero_fn {G H : Type*} [Add G] [AddCommGroup H] (h : G) :
    addDeriv h (0 : G → H) = 0 := by ext x; simp

/-- `addDeriv` is additive in the target map. -/
theorem addDeriv_add {G H : Type*} [Add G] [AddCommGroup H] (h : G) (P Q : G → H) :
    addDeriv h (P + Q) = addDeriv h P + addDeriv h Q := by ext x; simp [add_sub_add_comm]

/-- `addDeriv` commutes with pointwise negation. -/
theorem addDeriv_neg {G H : Type*} [Add G] [AddCommGroup H] (h : G) (P : G → H) :
    addDeriv h (-P) = -addDeriv h P := by ext x; simp [sub_eq_add_neg, add_comm]

/-- Post-composition with an additive group homomorphism commutes with `addDeriv`. -/
theorem comp_addMonoidHom_addDeriv {G H H' : Type*} [Add G] [AddCommGroup H] [AddCommGroup H']
    (φ : H →+ H') (h : G) (P : G → H) :
    φ ∘ addDeriv h P = addDeriv h (φ ∘ P) := by ext x; simp

/-- Iterated additive discrete derivative $\Delta_{h_0} \cdots \Delta_{h_{k-1}} P$. -/
def iteratedAddDeriv {G H : Type*} [Add G] [AddCommGroup H] :
    ∀ {k : ℕ}, (Fin k → G) → (G → H) → (G → H)
  | 0, _, P => P
  | _ + 1, h, P => addDeriv (h 0) (iteratedAddDeriv (Fin.tail h) P)

/-- Unapplied unfolding equation for `iteratedAddDeriv`. -/
theorem iteratedAddDeriv_def {G H : Type*} [Add G] [AddCommGroup H] :
    ∀ {k : ℕ} (h : Fin k → G) (P : G → H),
      iteratedAddDeriv h P =
        match k, h with
        | 0, _ => P
        | _ + 1, h => addDeriv (h 0) (iteratedAddDeriv (Fin.tail h) P)
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

/-- Base evaluation of `iteratedAddDeriv` at order `0`. -/
@[simp, grind =] theorem iteratedAddDeriv_zero {G H : Type*} [Add G] [AddCommGroup H]
    (h : Fin 0 → G) (P : G → H) : iteratedAddDeriv h P = P := by rfl

/-- Recursive step for `iteratedAddDeriv` at order `k + 1`. -/
@[simp, grind =] theorem iteratedAddDeriv_succ {G H : Type*} [Add G] [AddCommGroup H]
    {k : ℕ} (h : Fin (k + 1) → G) (P : G → H) :
    iteratedAddDeriv h P = addDeriv (h 0) (iteratedAddDeriv (Fin.tail h) P) := by rfl

/-- Appending a step `g` at the end of the direction tuple applies `addDeriv g` first. -/
theorem iteratedAddDeriv_snoc {G H : Type*} [Add G] [AddCommGroup H] :
    ∀ {k : ℕ} (h : Fin k → G) (g : G) (P : G → H),
      iteratedAddDeriv (Fin.snoc h g) P = iteratedAddDeriv h (addDeriv g P)
  | 0, h, g, P => by
      have h0 : Fin.snoc (α := fun _ ↦ G) h g 0 = g := by simp [Fin.snoc]
      rw [iteratedAddDeriv_succ, h0, iteratedAddDeriv_zero, iteratedAddDeriv_zero]
  | k + 1, h, g, P => by
      have h0 : Fin.snoc (α := fun _ ↦ G) h g 0 = h 0 := by simp [Fin.snoc]
      have htail : Fin.tail (Fin.snoc (α := fun _ ↦ G) h g) = Fin.snoc (Fin.tail h) g := by
        ext i; simp only [Fin.tail, Fin.snoc, Fin.val_succ]
        split_ifs <;> first | rfl | omega
      rw [iteratedAddDeriv_succ, h0, htail, iteratedAddDeriv_snoc (Fin.tail h) g P,
        iteratedAddDeriv_succ]

/-- Post-composition with an additive group homomorphism commutes with `iteratedAddDeriv`. -/
theorem comp_addMonoidHom_iteratedAddDeriv {G H H' : Type*} [Add G] [AddCommGroup H]
    [AddCommGroup H'] (φ : H →+ H') :
    ∀ {k : ℕ} (h : Fin k → G) (P : G → H),
      φ ∘ iteratedAddDeriv h P = iteratedAddDeriv h (φ ∘ P)
  | 0, _, _ => rfl
  | _ + 1, h, P => by
      rw [iteratedAddDeriv_succ, iteratedAddDeriv_succ, ← comp_addMonoidHom_iteratedAddDeriv φ,
        comp_addMonoidHom_addDeriv]

/-- Predicate that $P : G \to H$ is a polynomial map of degree at most $k$, defined by the
vanishing of all $(k + 1)$-fold additive discrete derivatives. -/
def IsPolyMap {G H : Type*} [Add G] [AddCommGroup H] (k : ℕ) (P : G → H) : Prop :=
  ∀ h : Fin (k + 1) → G, iteratedAddDeriv h P = 0

/-- Definitional unfolding of `IsPolyMap`. -/
theorem isPolyMap_def {G H : Type*} [Add G] [AddCommGroup H] (k : ℕ) (P : G → H) :
    IsPolyMap k P = ∀ h : Fin (k + 1) → G, iteratedAddDeriv h P = 0 := by rfl

/-- Characterization of `IsPolyMap` via `(k + 1)`-fold discrete derivatives. -/
@[simp, grind =] theorem isPolyMap_iff {G H : Type*} [Add G] [AddCommGroup H] (k : ℕ)
    (P : G → H) :
    IsPolyMap k P ↔ ∀ h : Fin (k + 1) → G, iteratedAddDeriv h P = 0 := Iff.rfl

/-- Recursive characterization: `P` has degree at most `k + 1` iff every first-order discrete
derivative `addDeriv g P` has degree at most `k`. -/
theorem isPolyMap_succ_iff {G H : Type*} [Add G] [AddCommGroup H] (k : ℕ) (P : G → H) :
    IsPolyMap (k + 1) P ↔ ∀ g : G, IsPolyMap k (addDeriv g P) := by
  simp only [isPolyMap_iff]
  refine ⟨fun h g hs ↦ ?_, fun h hs ↦ ?_⟩
  · rw [← iteratedAddDeriv_snoc hs g P]
    exact h (Fin.snoc hs g)
  · rw [← Fin.snoc_init_self hs, iteratedAddDeriv_snoc]
    exact h _ _

/-- Every constant map is a polynomial map of degree `0`. -/
theorem isPolyMap_zero_const {G H : Type*} [Add G] [AddCommGroup H] (c : H) :
    IsPolyMap 0 (fun _ : G ↦ c) := by
  intro h; simp

/-- On an additive group, polynomial maps of degree `0` are precisely constant maps. -/
theorem isPolyMap_zero_iff_exists_const {G H : Type*} [AddGroup G] [AddCommGroup H] (P : G → H) :
    IsPolyMap 0 P ↔ ∃ c : H, P = fun _ ↦ c := by
  refine ⟨fun h ↦ ⟨P 0, funext fun x ↦ ?_⟩, fun ⟨c, hc⟩ ↦ hc ▸ isPolyMap_zero_const c⟩
  have hx := congrFun (h (fun _ ↦ x)) 0
  simp only [iteratedAddDeriv_succ, iteratedAddDeriv_zero, addDeriv_apply, zero_add,
    Pi.zero_apply, sub_eq_zero] at hx
  exact hx

/-- Degree monotonicity for polynomial maps. -/
theorem IsPolyMap.mono {G H : Type*} [Add G] [AddCommGroup H] {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    {P : G → H} (hP : IsPolyMap k₁ P) : IsPolyMap k₂ P := by
  induction hle with
  | refl => exact hP
  | @step m _ ih =>
      intro h
      rw [iteratedAddDeriv_succ, ih (Fin.tail h), addDeriv_zero_fn]

/-- Pointwise sum of degree-`k` polynomial maps has degree at most `k`. -/
theorem IsPolyMap.add {G H : Type*} [Add G] [AddCommGroup H] {k : ℕ} {P Q : G → H}
    (hP : IsPolyMap k P) (hQ : IsPolyMap k Q) : IsPolyMap k (P + Q) := by
  induction k generalizing P Q with
  | zero =>
      intro h
      rw [iteratedAddDeriv_succ, iteratedAddDeriv_zero, addDeriv_add,
        ← iteratedAddDeriv_zero (Fin.tail h) P, ← iteratedAddDeriv_succ,
        ← iteratedAddDeriv_zero (Fin.tail h) Q, ← iteratedAddDeriv_succ, hP h, hQ h, add_zero]
  | succ k ih =>
      rw [isPolyMap_succ_iff] at hP hQ ⊢
      intro g
      rw [addDeriv_add]
      exact ih (hP g) (hQ g)

/-- Pointwise negation of a degree-`k` polynomial map has degree at most `k`. -/
theorem IsPolyMap.neg {G H : Type*} [Add G] [AddCommGroup H] {k : ℕ} {P : G → H}
    (hP : IsPolyMap k P) : IsPolyMap k (-P) := by
  induction k generalizing P with
  | zero =>
      intro h
      rw [iteratedAddDeriv_succ, iteratedAddDeriv_zero, addDeriv_neg,
        ← iteratedAddDeriv_zero (Fin.tail h) P, ← iteratedAddDeriv_succ, hP h, neg_zero]
  | succ k ih =>
      rw [isPolyMap_succ_iff] at hP ⊢
      intro g
      rw [addDeriv_neg]
      exact ih (hP g)

/-- Post-composing a degree-`k` polynomial map with an additive group homomorphism preserves
degree `k`. -/
theorem IsPolyMap.comp_addMonoidHom {G H H' : Type*} [Add G] [AddCommGroup H] [AddCommGroup H']
    {k : ℕ} {P : G → H} (hP : IsPolyMap k P) (φ : H →+ H') :
    IsPolyMap k (φ ∘ P) := by
  intro h
  rw [← comp_addMonoidHom_iteratedAddDeriv φ h P, hP h]
  ext x; simp

/-- Standard phase exponential $e(P(x)) = \mathrm{toCircle}(P(x)) \in \mathbb{C}$ associated to a
phase map $P : G \to \mathbb{R}/\mathbb{Z}$. -/
noncomputable def phaseExp {G : Type*} (P : G → UnitAddCircle) : G → ℂ :=
  fun x ↦ (AddCircle.toCircle (P x) : ℂ)

/-- Definitional unfolding of `phaseExp`. -/
theorem phaseExp_def {G : Type*} (P : G → UnitAddCircle) :
    phaseExp P = fun x ↦ (AddCircle.toCircle (P x) : ℂ) := by rfl

/-- Pointwise evaluation of `phaseExp`. -/
@[simp, grind =] theorem phaseExp_apply {G : Type*} (P : G → UnitAddCircle) (x : G) :
    phaseExp P x = (AddCircle.toCircle (P x) : ℂ) := by rfl

/-- Every value of `phaseExp P` has unit complex norm. -/
theorem norm_phaseExp {G : Type*} (P : G → UnitAddCircle) (x : G) :
    ‖phaseExp P x‖ = 1 :=
  Circle.norm_coe _

/-- `phaseExp` sends the zero phase map to the constant function `1`. -/
@[simp] theorem phaseExp_zero {G : Type*} :
    phaseExp (0 : G → UnitAddCircle) = 1 := by
  ext x; simp

/-- `phaseExp` converts pointwise addition into pointwise multiplication. -/
theorem phaseExp_add {G : Type*} (P Q : G → UnitAddCircle) (x : G) :
    phaseExp (P + Q) x = phaseExp P x * phaseExp Q x := by
  simp [AddCircle.toCircle_add]

/-- `phaseExp` converts pointwise negation into complex conjugation. -/
theorem phaseExp_neg {G : Type*} (P : G → UnitAddCircle) (x : G) :
    phaseExp (-P) x = starRingEnd ℂ (phaseExp P x) := by
  rw [phaseExp_apply, Pi.neg_apply, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, phaseExp_apply]

/-- `phaseExp` converts pointwise subtraction into multiplication by the complex conjugate. -/
theorem phaseExp_sub {G : Type*} (P Q : G → UnitAddCircle) (x : G) :
    phaseExp (P - Q) x = phaseExp P x * starRingEnd ℂ (phaseExp Q x) := by
  rw [sub_eq_add_neg, phaseExp_add, phaseExp_neg]

/-- Predicate that $f : G \to \mathbb{C}$ is a phase polynomial of degree at most $k$, i.e.
$f = e(P)$ for some polynomial map $P : G \to \mathbb{R}/\mathbb{Z}$ of degree at most $k$. -/
def IsPhasePolynomial {G : Type*} [Add G] (k : ℕ) (f : G → ℂ) : Prop :=
  ∃ P : G → UnitAddCircle, IsPolyMap k P ∧ f = phaseExp P

/-- Definitional unfolding of `IsPhasePolynomial`. -/
theorem isPhasePolynomial_def {G : Type*} [Add G] (k : ℕ) (f : G → ℂ) :
    IsPhasePolynomial k f = ∃ P : G → UnitAddCircle, IsPolyMap k P ∧ f = phaseExp P := by rfl

/-- Existential characterization of `IsPhasePolynomial`. -/
@[simp, grind =] theorem isPhasePolynomial_iff {G : Type*} [Add G] (k : ℕ) (f : G → ℂ) :
    IsPhasePolynomial k f ↔ ∃ P : G → UnitAddCircle, IsPolyMap k P ∧ f = phaseExp P := Iff.rfl

/-- Every phase polynomial has unit modulus everywhere. -/
theorem IsPhasePolynomial.norm_eq_one {G : Type*} [Add G] {k : ℕ} {f : G → ℂ}
    (hf : IsPhasePolynomial k f) (x : G) : ‖f x‖ = 1 := by
  obtain ⟨P, _, rfl⟩ := hf; exact norm_phaseExp P x

/-- Degree monotonicity for `IsPhasePolynomial`. -/
theorem IsPhasePolynomial.mono {G : Type*} [Add G] {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {f : G → ℂ}
    (hf : IsPhasePolynomial k₁ f) : IsPhasePolynomial k₂ f := by
  obtain ⟨P, hP, rfl⟩ := hf; exact ⟨P, hP.mono hle, rfl⟩

/-- Pointwise product of two degree-`k` phase polynomials is a degree-`k` phase polynomial. -/
theorem IsPhasePolynomial.mul {G : Type*} [Add G] {k : ℕ} {f g : G → ℂ}
    (hf : IsPhasePolynomial k f) (hg : IsPhasePolynomial k g) :
    IsPhasePolynomial k (f * g) := by
  obtain ⟨P, hP, rfl⟩ := hf; obtain ⟨Q, hQ, rfl⟩ := hg
  exact ⟨P + Q, hP.add hQ, funext fun x ↦ (phaseExp_add P Q x).symm⟩

/-- Pointwise complex conjugate of a degree-`k` phase polynomial is a degree-`k` phase
polynomial. -/
theorem IsPhasePolynomial.conj {G : Type*} [Add G] {k : ℕ} {f : G → ℂ}
    (hf : IsPhasePolynomial k f) :
    IsPhasePolynomial k (fun x ↦ starRingEnd ℂ (f x)) := by
  obtain ⟨P, hP, rfl⟩ := hf
  exact ⟨-P, hP.neg, funext fun x ↦ (phaseExp_neg P x).symm⟩

end PolynomialMaps

/-! ### Exact Inverse Theorem for $U^{d+1}$ Uniformity Norm Maximizers -/

section InverseTheorem

private lemma norm_signConj (b : Bool) (z : ℂ) : ‖signConj b z‖ = ‖z‖ := by
  cases b <;> simp

private lemma norm_multDeriv_le_one {A K : Type*} [Fintype A] [DecidableEq A]
    (p : (A → Bool) → K) {f : K → ℂ} (hf : ∀ x : K, ‖f x‖ ≤ 1) :
    ‖multDeriv p (fun _ ↦ f)‖ ≤ 1 := by
  rw [multDeriv_apply, norm_prod]
  have hprod : ∀ S : Finset (A → Bool),
      (∏ ω ∈ S, ‖signConj (weightOdd ω) (f (p ω))‖) ≤ 1 := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert ω S hω ih =>
        rw [Finset.prod_insert hω, norm_signConj]
        exact (mul_le_mul (hf (p ω)) ih
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact hprod Finset.univ

private lemma complex_eq_one_of_norm_le_one_of_re_eq_one {z : ℂ} (hn : ‖z‖ ≤ 1) (hr : z.re = 1) :
    z = 1 := by
  have hsq : z.re * z.re + z.im * z.im ≤ 1 := by
    have h1 : Complex.normSq z ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    simpa [Complex.normSq_apply] using h1
  have him : z.im = 0 := by nlinarith
  exact Complex.ext hr (him.trans Complex.one_im.symm)

private lemma toCircle_lift_surjective (z : Circle) :
    AddCircle.toCircle ((Complex.arg (z : ℂ) / (2 * Real.pi) : ℝ) : UnitAddCircle) = z := by
  rw [AddCircle.toCircle_apply_mk]
  have harg : 2 * Real.pi / (1 : ℝ) * (Complex.arg (z : ℂ) / (2 * Real.pi)) =
      Complex.arg (z : ℂ) := by field_simp [Real.pi_ne_zero]
  rw [harg, Circle.exp_arg]

/-- Every unit-bounded function $f : G \to \mathbb{C}$ satisfies $\|f\|_{U^{A, l}} \le 1$. -/
theorem uNorm_le_one {A G : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [AddCommGroup G] [Finite G] (l : ℤ) {f : G → ℂ} (hf : ∀ x : G, ‖f x‖ ≤ 1) :
    uNorm (A := A) l f ≤ 1 := by
  classical
  let C := higherDegreeCube A l G
  let _ : Fintype C := Fintype.ofFinite C
  have hre : (cubeInnerProd (A := A) l (fun _ ↦ f)).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [cubeInnerProd_apply, subgroupExpect_eq_fintype_expect, Fintype.expect_eq_sum_div_card,
      norm_div, Complex.norm_natCast, div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
    calc ‖∑ p : C, multDeriv p.1 (fun _ ↦ f)‖
        ≤ ∑ p : C, ‖multDeriv p.1 (fun _ ↦ f)‖ := norm_sum_le _ _
      _ ≤ ∑ _p : C, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦ norm_multDeriv_le_one p.1 hf
      _ = Fintype.card C := by simp
  have hpow : uNorm (A := A) l f ^ (2 ^ Fintype.card A) ≤ 1 ^ (2 ^ Fintype.card A) := by
    rw [uNorm_pow_card, one_pow]; exact hre
  exact (pow_le_pow_iff_left₀ (uNorm_nonneg l f) zero_le_one (pow_ne_zero _ (by norm_num))).mp hpow

/-- For a unit-bounded function $f : G \to \mathbb{C}$ and nonempty $A$, $\|f\|_{U^{A, l}} = 1$
if and only if $\overline{\Delta}^A_p((f)_\omega) = 1$ on every cube $p \in \mathcal{P}^{A, l}(G)$.
-/
theorem uNorm_eq_one_iff_forall_multDeriv_eq_one {A G : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] [AddCommGroup G] [Finite G] (l : ℤ) {f : G → ℂ} (hf : ∀ x : G, ‖f x‖ ≤ 1) :
    uNorm (A := A) l f = 1 ↔ ∀ p ∈ higherDegreeCube A l G, multDeriv p (fun _ ↦ f) = 1 := by
  refine ⟨fun hu p hp ↦ ?_, uNorm_eq_one_of_multDeriv_eq_one⟩
  classical
  let C := higherDegreeCube A l G
  let _ : Fintype C := Fintype.ofFinite C
  have hre_one : (cubeInnerProd (A := A) l (fun _ ↦ f)).re = 1 := by
    rw [← uNorm_pow_card l f, hu, one_pow]
  have hsum_eq : ∑ q : C, (multDeriv q.1 (fun _ ↦ f)).re = (Fintype.card C : ℝ) := by
    rw [cubeInnerProd_apply, subgroupExpect_eq_fintype_expect, Fintype.expect_eq_sum_div_card,
      div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_sum] at hre_one
    exact (mul_inv_eq_one₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mp hre_one
  have hle : ∀ q : C, (multDeriv q.1 (fun _ ↦ f)).re ≤ 1 := fun q ↦
    (Complex.re_le_norm _).trans (norm_multDeriv_le_one q.1 hf)
  have hq_re : (multDeriv p (fun _ ↦ f)).re = 1 := by
    by_contra hne
    have hlt : (multDeriv (⟨p, hp⟩ : C).1 (fun _ ↦ f)).re < 1 := lt_of_le_of_ne (hle ⟨p, hp⟩) hne
    have hsum_lt : ∑ q : C, (multDeriv q.1 (fun _ ↦ f)).re < ∑ _q : C, (1 : ℝ) :=
      Finset.sum_lt_sum (fun q _ ↦ hle q) ⟨⟨p, hp⟩, Finset.mem_univ _, hlt⟩
    rw [hsum_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum_lt
    exact lt_irrefl _ hsum_lt
  exact complex_eq_one_of_norm_le_one_of_re_eq_one (norm_multDeriv_le_one p hf) hq_re

/-- Multiplicative discrete derivative of `phaseExp P` along any cube `p` equals `toCircle` of the
alternating sum of `P ∘ p`. -/
theorem multDeriv_phaseExp {A G : Type*} [Fintype A] [DecidableEq A]
    (p : (A → Bool) → G) (P : G → UnitAddCircle) :
    multDeriv p (fun _ ↦ phaseExp P) =
      (AddCircle.toCircle (∑ ω : A → Bool, (-1 : ℤ) ^ cubeWeight ω • P (p ω)) : ℂ) := by
  rw [multDeriv_apply]
  have hterm : ∀ ω : A → Bool,
      signConj (weightOdd ω) (phaseExp P (p ω)) =
        (AddCircle.toCircle ((-1 : ℤ) ^ cubeWeight ω • P (p ω)) : ℂ) := fun ω ↦ by
    rw [weightOdd_def, phaseExp_apply]
    by_cases he : Even (cubeWeight ω)
    · obtain ⟨k, hk⟩ := he
      have hb : Nat.bodd (cubeWeight ω) = false := by
        rw [hk, ← two_mul, Nat.bodd_mul, Nat.bodd_two, Bool.false_and]
      rw [hb, Even.neg_one_pow ⟨k, hk⟩, one_zsmul, signConj_false]
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
      have hb : Nat.bodd (cubeWeight ω) = true := by
        rw [hk, Nat.bodd_add, Nat.bodd_mul, Nat.bodd_two, Bool.false_and]; rfl
      rw [hb, Odd.neg_one_pow ⟨k, hk⟩, neg_one_zsmul, signConj_true, AddCircle.toCircle_neg,
        Circle.coe_inv_eq_conj]
  simp_rw [hterm]
  have hprod : ∀ S : Finset (A → Bool),
      (∏ ω ∈ S, (AddCircle.toCircle ((-1 : ℤ) ^ cubeWeight ω • P (p ω)) : ℂ)) =
        (AddCircle.toCircle (∑ ω ∈ S, (-1 : ℤ) ^ cubeWeight ω • P (p ω)) : ℂ) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert ω S hω ih =>
        rw [Finset.prod_insert hω, Finset.sum_insert hω, ih, AddCircle.toCircle_add,
          Circle.coe_mul]
  exact hprod Finset.univ

/-- Alternating sum of an abelian-group-valued map `P` over the vertices of a `k`-parallelepiped
equals `(-1)^k` times the `k`-fold discrete additive derivative `iteratedAddDeriv h P x`. -/
theorem alternatingSum_parallelepiped_eq_iteratedAddDeriv
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] :
    ∀ {k : ℕ} (x : G) (h : Fin k → G) (P : G → H),
      (∑ ω : Fin k → Bool,
        (-1 : ℤ) ^ cubeWeight ω • P (x + ∑ i : Fin k, if ω i then h i else 0)) =
        (-1 : ℤ) ^ k • iteratedAddDeriv h P x
  | 0, x, h, P => by
      let _ : Unique (Fin 0 → Bool) :=
        ⟨⟨fun i ↦ Fin.elim0 i⟩, fun f ↦ funext fun i ↦ Fin.elim0 i⟩
      rw [Fintype.sum_unique, cubeWeight_of_isEmpty]; simp
  | k + 1, x, h, P => by
      let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
        { toFun := fun q ↦ Fin.cons q.1 q.2
          invFun := fun ω ↦ (ω 0, Fin.tail ω)
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)
          right_inv := fun ω ↦ Fin.cons_self_tail ω }
      have hsum := Fintype.sum_equiv e
        (fun q ↦ (-1 : ℤ) ^ cubeWeight (e q) •
          P (x + ∑ i : Fin (k + 1), if (e q) i then h i else 0))
        (fun ω ↦ (-1 : ℤ) ^ cubeWeight ω •
          P (x + ∑ i : Fin (k + 1), if ω i then h i else 0))
        (fun _ ↦ rfl)
      rw [← hsum, Fintype.sum_prod_type, Fintype.sum_bool]
      have hw : ∀ (b : Bool) (ω' : Fin k → Bool),
          cubeWeight (e (b, ω')) = (if b then 1 else 0) + cubeWeight ω' := fun b ω' ↦ by
        rw [cubeWeight_eq_sum, cubeWeight_eq_sum, Fin.sum_univ_succ]; simp [e]
      have hshift : ∀ (b : Bool) (ω' : Fin k → Bool),
          x + (∑ i : Fin (k + 1), if (e (b, ω')) i then h i else 0) =
            (x + if b then h 0 else 0) + ∑ j : Fin k, if ω' j then Fin.tail h j else 0 :=
        fun b ω' ↦ by rw [Fin.sum_univ_succ, ← add_assoc]; simp [e, Fin.tail]
      simp_rw [hw, hshift]
      simp only [↓reduceIte, Bool.false_eq_true, zero_add, add_zero]
      have hT : (∑ ω' : Fin k → Bool,
          (-1 : ℤ) ^ (1 + cubeWeight ω') •
            P ((x + h 0) + ∑ j : Fin k, if ω' j then Fin.tail h j else 0)) =
          -((-1 : ℤ) ^ k • iteratedAddDeriv (Fin.tail h) P (x + h 0)) := by
        calc (∑ ω' : Fin k → Bool,
              (-1 : ℤ) ^ (1 + cubeWeight ω') •
                P ((x + h 0) + ∑ j : Fin k, if ω' j then Fin.tail h j else 0))
            = ∑ ω' : Fin k → Bool,
                -((-1 : ℤ) ^ cubeWeight ω' •
                  P ((x + h 0) + ∑ j : Fin k, if ω' j then Fin.tail h j else 0)) :=
              Finset.sum_congr rfl fun ω' _ ↦ by
                rw [add_comm 1, pow_succ, mul_zsmul, neg_one_zsmul, zsmul_neg]
          _ = -((-1 : ℤ) ^ k • iteratedAddDeriv (Fin.tail h) P (x + h 0)) := by
              rw [Finset.sum_neg_distrib,
                alternatingSum_parallelepiped_eq_iteratedAddDeriv (x + h 0) (Fin.tail h) P]
      rw [hT, alternatingSum_parallelepiped_eq_iteratedAddDeriv x (Fin.tail h) P,
        iteratedAddDeriv_succ, addDeriv_apply, pow_succ, mul_zsmul, neg_one_zsmul, zsmul_neg,
        zsmul_sub]
      abel

/-- Multiplicative discrete derivative of `phaseExp P` along a `k`-parallelepiped equals
`toCircle ((-1)^k • iteratedAddDeriv h P x)`. -/
theorem multDeriv_parallelepiped_phaseExp {G : Type*} [AddCommGroup G] {k : ℕ}
    (x : G) (h : Fin k → G) (P : G → UnitAddCircle) :
    multDeriv (fun ω : Fin k → Bool ↦ x + ∑ i : Fin k, if ω i then h i else 0)
        (fun _ ↦ phaseExp P) =
      (AddCircle.toCircle ((-1 : ℤ) ^ k • iteratedAddDeriv h P x) : ℂ) := by
  rw [multDeriv_phaseExp, alternatingSum_parallelepiped_eq_iteratedAddDeriv]

/-- Exact $U^{\mathrm{Fin}(d+1), 1}$ inverse theorem for unit-bounded functions:
$\|f\|_{U^{\mathrm{Fin}(d+1), 1}} = 1$ if and only if $f$ is a phase polynomial of degree at most
$d$. -/
theorem uNorm_fin_succ_one_eq_one_iff_isPhasePolynomial {G : Type*} [AddCommGroup G] [Finite G]
    (d : ℕ) {f : G → ℂ} (hf : ∀ x : G, ‖f x‖ ≤ 1) :
    uNorm (A := Fin (d + 1)) 1 f = 1 ↔ IsPhasePolynomial d f := by
  rw [uNorm_eq_one_iff_forall_multDeriv_eq_one 1 hf]
  refine ⟨fun hmult ↦ ?_, fun ⟨P, hP, hfeq⟩ p hp ↦ ?_⟩
  · have hnorm : ∀ x : G, ‖f x‖ = 1 := fun x ↦ by
      have hp0 : (fun _ : Fin (d + 1) → Bool ↦ x) ∈ higherDegreeCube (Fin (d + 1)) 1 G :=
        higherDegreeCube_mono (by omega : (0 : ℤ) ≤ 1)
          ((mem_higherDegreeCube_zero_iff _).mpr ⟨x, rfl⟩)
      have hm1 := congrArg norm (hmult _ hp0)
      rw [norm_one, multDeriv_apply, norm_prod] at hm1
      have hpow : ‖f x‖ ^ (2 ^ (d + 1)) = 1 := by simpa [norm_signConj] using hm1
      by_contra hne
      have hp_lt : ‖f x‖ ^ (2 ^ (d + 1)) < 1 :=
        pow_lt_one₀ (norm_nonneg _) (lt_of_le_of_ne (hf x) hne) (pow_ne_zero _ (by norm_num))
      linarith
    let z : G → Circle := fun x ↦ ⟨f x, mem_sphere_zero_iff_norm.mpr (hnorm x)⟩
    let P : G → UnitAddCircle :=
      fun x ↦ ((Complex.arg (z x : ℂ) / (2 * Real.pi) : ℝ) : UnitAddCircle)
    have hfP : f = phaseExp P := funext fun x ↦ by
      rw [phaseExp_apply, toCircle_lift_surjective (z x)]
    refine ⟨P, fun h ↦ funext fun x ↦ ?_, hfP⟩
    let p : (Fin (d + 1) → Bool) → G :=
      (parallelepipedEquiv (Fin (d + 1)) G (x, h)).1
    have hp : p ∈ higherDegreeCube (Fin (d + 1)) 1 G :=
      (parallelepipedEquiv (Fin (d + 1)) G (x, h)).2
    have hm := hmult p hp
    rw [hfP, show p = fun ω : Fin (d + 1) → Bool ↦ x + ∑ i : Fin (d + 1), if ω i then h i else 0
      from funext fun ω ↦ parallelepipedEquiv_apply (x, h) ω,
      multDeriv_parallelepiped_phaseExp] at hm
    have hcirc : AddCircle.toCircle ((-1 : ℤ) ^ (d + 1) • iteratedAddDeriv h P x) =
        AddCircle.toCircle (0 : UnitAddCircle) := by
      rw [AddCircle.toCircle_zero]; exact Subtype.ext hm
    have hzsmul : (-1 : ℤ) ^ (d + 1) • iteratedAddDeriv h P x = 0 :=
      AddCircle.injective_toCircle one_ne_zero hcirc
    have hsq : (-1 : ℤ) ^ (d + 1) * (-1 : ℤ) ^ (d + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    simpa [← mul_zsmul, hsq] using congrArg ((-1 : ℤ) ^ (d + 1) • ·) hzsmul
  · subst hfeq
    obtain ⟨⟨x, h⟩, hxh⟩ := (parallelepipedEquiv (Fin (d + 1)) G).surjective ⟨p, hp⟩
    have hpeq : p = fun ω : Fin (d + 1) → Bool ↦ x + ∑ i : Fin (d + 1), if ω i then h i else 0 :=
      funext fun ω ↦ by simpa using (congrFun (congrArg Subtype.val hxh) ω).symm
    rw [hpeq, multDeriv_parallelepiped_phaseExp, hP h, Pi.zero_apply, zsmul_zero,
      AddCircle.toCircle_zero, Circle.coe_one]

/-- Exact Gowers $U^{d+1}$ inverse theorem for unit-bounded functions:
$\|f\|_{U^{d+1}} = 1$ if and only if $f$ is a phase polynomial of degree at most $d$. -/
theorem gowersNorm_succ_eq_one_iff_isPhasePolynomial {G : Type*} [AddCommGroup G] [Fintype G]
    (d : ℕ) {f : G → ℂ} (hf : ∀ x : G, ‖f x‖ ≤ 1) :
    AddCommGroup.gowersNorm (d + 1) f = 1 ↔ IsPhasePolynomial d f := by
  rw [← uNorm_fin_one_eq_gowersNorm, uNorm_fin_succ_one_eq_one_iff_isPhasePolynomial d hf]

end InverseTheorem

/-! ### Degree Sensitivity of Generalized $U^{A, l}$ Norms and Sharp $k l < |A|$ Bound -/

section GeneralizedSensitivity

private def indicatorCube {A H : Type*} [Zero H] (S : Finset A) (h : H) : (A → Bool) → H :=
  fun ω ↦ if ∀ a ∈ S, ω a = true then h else 0

private lemma indicatorCube_apply {A H : Type*} [Zero H] (S : Finset A) (h : H) (ω : A → Bool) :
    indicatorCube S h ω = if ∀ a ∈ S, ω a = true then h else 0 := rfl

private lemma ite_indicatorCube {A H : Type*} [DecidableEq A] [Zero H] (S T : Finset A) (h : H)
    (ω : A → Bool) :
    (if ∀ a ∈ S, ω a = true then indicatorCube T h ω else 0) = indicatorCube (S ∪ T) h ω := by
  simp only [indicatorCube]
  split_ifs <;> grind

private lemma indicatorCube_mem_higherDegreeCube {A H : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup H] {S : Finset A} {m : ℤ} (hS : (S.card : ℤ) ≤ m) (h : H) :
    indicatorCube S h ∈ higherDegreeCube A m H := by
  rw [mem_higherDegreeCube_iff_forall_lt]
  intro B hB
  have hnot : ¬ B ⊆ S := fun hsub ↦ by have := Finset.card_le_card hsub; omega
  obtain ⟨b, hbB, hbS⟩ := Finset.not_subset.mp hnot
  ext ω'
  rw [boundarySub_apply]
  let e := cubeSplitEquiv (⟨b, hbB⟩ : B)
  have hsum := Fintype.sum_equiv e.symm
    (fun q ↦ (-1 : ℤ) ^ cubeWeight (e.symm q) •
      indicatorCube S h (faceSubIncl B (e.symm q) ω'))
    (fun ωB ↦ (-1 : ℤ) ^ cubeWeight ωB • indicatorCube S h (faceSubIncl B ωB ω'))
    (fun _ ↦ rfl)
  rw [← hsum, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun ωB' _ ↦ ?_
  rw [Fintype.sum_bool]
  have hind : indicatorCube S h (faceSubIncl B (e.symm (ωB', true)) ω') =
      indicatorCube S h (faceSubIncl B (e.symm (ωB', false)) ω') := by
    simp only [indicatorCube]
    have hiff : (∀ a ∈ S, faceSubIncl B (e.symm (ωB', true)) ω' a = true) ↔
        (∀ a ∈ S, faceSubIncl B (e.symm (ωB', false)) ω' a = true) := by
      refine forall₂_congr fun a haS ↦ ?_
      have hab : a ≠ b := fun heq ↦ hbS (heq ▸ haS)
      by_cases haB : a ∈ B
      · have hne : (⟨a, haB⟩ : B) ≠ ⟨b, hbB⟩ := fun heq ↦ hab (congrArg Subtype.val heq)
        simp [e, haB, hne]
      · simp [haB]
    split_ifs <;> grind
  simp only [e, cubeSplitEquiv_symm_apply, cubeWeight_faceIncl_true,
    cubeWeight_faceIncl_false] at hind ⊢
  rw [hind, pow_succ, mul_zsmul, neg_one_zsmul, zsmul_neg, neg_add_cancel]

private def IndicatorSpan (A : Type*) (m : ℤ) (H : Type*) [AddCommGroup H] :
    Set ((A → Bool) → H) :=
  {p | ∃ L : List (Finset A × H),
    (∀ x ∈ L, (x.1.card : ℤ) ≤ m) ∧ p = (L.map fun x ↦ indicatorCube x.1 x.2).sum}

private lemma zero_mem_indicatorSpan {A H : Type*} [AddCommGroup H] (m : ℤ) :
    (0 : (A → Bool) → H) ∈ IndicatorSpan A m H :=
  ⟨[], fun _ hx ↦ False.elim (List.not_mem_nil hx), rfl⟩

private lemma add_mem_indicatorSpan {A H : Type*} [AddCommGroup H] {m : ℤ}
    {p q : (A → Bool) → H} (hp : p ∈ IndicatorSpan A m H) (hq : q ∈ IndicatorSpan A m H) :
    p + q ∈ IndicatorSpan A m H := by
  obtain ⟨L₁, hL₁, rfl⟩ := hp; obtain ⟨L₂, hL₂, rfl⟩ := hq
  refine ⟨L₁ ++ L₂, fun x hx ↦ (List.mem_append.mp hx).elim (hL₁ x) (hL₂ x), ?_⟩
  rw [List.map_append, List.sum_append]

private lemma single_mem_indicatorSpan {A H : Type*} [AddCommGroup H] {m : ℤ}
    {S : Finset A} (hS : (S.card : ℤ) ≤ m) (h : H) :
    indicatorCube S h ∈ IndicatorSpan A m H :=
  ⟨[(S, h)], fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact hS, by simp⟩

private lemma sum_mem_indicatorSpan {ι A H : Type*} [AddCommGroup H] {m : ℤ}
    (s : Finset ι) (g : ι → (A → Bool) → H) (hg : ∀ i ∈ s, g i ∈ IndicatorSpan A m H) :
    (∑ i ∈ s, g i) ∈ IndicatorSpan A m H := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_indicatorSpan m
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact add_mem_indicatorSpan (hg i (Finset.mem_insert_self i s))
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma indicatorSpan_le_higherDegreeCube {A H : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup H] (m : ℤ) :
    ∀ {p : (A → Bool) → H}, p ∈ IndicatorSpan A m H → p ∈ higherDegreeCube A m H := by
  rintro p ⟨L, hL, rfl⟩
  induction L with
  | nil => exact zero_mem _
  | cons x rest ih =>
      rw [List.map_cons, List.sum_cons]
      exact add_mem
        (indicatorCube_mem_higherDegreeCube (hL x List.mem_cons_self) x.2)
        (ih fun y hy ↦ hL y (List.mem_cons_of_mem x hy))

private lemma exists_indicatorSpan_eq_on_lt {A H : Type*} [Fintype A]
    [AddCommGroup H] (m : ℤ) (f : (A → Bool) → H) :
    ∀ n : ℕ, ∃ q ∈ IndicatorSpan A m H,
      ∀ ω : A → Bool, cubeWeight ω < n → (cubeWeight ω : ℤ) ≤ m → q ω = f ω
  | 0 => ⟨0, zero_mem_indicatorSpan m, fun _ hlt _ ↦ absurd hlt (Nat.not_lt_zero _)⟩
  | n + 1 => by
      classical
      obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ := exists_indicatorSpan_eq_on_lt m f n
      by_cases hnm : (n : ℤ) ≤ m
      · let Sset : Finset (Finset A) := Finset.univ.filter fun S : Finset A ↦ S.card = n
        let q := q₀ + ∑ S ∈ Sset,
          indicatorCube S (f (fun a ↦ decide (a ∈ S)) - q₀ (fun a ↦ decide (a ∈ S)))
        have hq_mem : q ∈ IndicatorSpan A m H := by
          refine add_mem_indicatorSpan hq₀_mem (sum_mem_indicatorSpan Sset _ fun S hS ↦ ?_)
          have hcard : S.card = n := (Finset.mem_filter.mp hS).2
          exact single_mem_indicatorSpan (by omega) _
        refine ⟨q, hq_mem, fun ω hlt hle ↦ ?_⟩
        let T : Finset A := Finset.univ.filter fun a ↦ ω a = true
        have hTcard : T.card = cubeWeight ω := rfl
        have hTω : (fun a ↦ decide (a ∈ T)) = ω := funext fun a ↦ by simp [T]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · have hzero : (∑ S ∈ Sset,
              indicatorCube S (f (fun a ↦ decide (a ∈ S)) - q₀ (fun a ↦ decide (a ∈ S))) ω) = 0 :=
            Finset.sum_eq_zero fun S hS ↦ by
              have hScard : S.card = n := (Finset.mem_filter.mp hS).2
              have hnsub : ¬ ∀ a ∈ S, ω a = true := fun hall ↦ by
                have hsub : S ⊆ T :=
                  fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hall a ha⟩
                have := Finset.card_le_card hsub; omega
              rw [indicatorCube_apply]; split_ifs; rfl
          simp only [q, Pi.add_apply, Finset.sum_apply, hzero, add_zero]
          exact hq₀_eq ω hlt' hle
        · have hsingle : (∑ S ∈ Sset,
              indicatorCube S (f (fun a ↦ decide (a ∈ S)) - q₀ (fun a ↦ decide (a ∈ S))) ω) =
              f ω - q₀ ω := by
            have hTmem : T ∈ Sset :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTcard.trans heq⟩
            rw [Finset.sum_eq_single T]
            · have hall : ∀ a ∈ T, ω a = true := fun a ha ↦ (Finset.mem_filter.mp ha).2
              rw [indicatorCube_apply]; split_ifs; rw [hTω]
            · intro S hS hST
              have hScard : S.card = n := (Finset.mem_filter.mp hS).2
              have hnsub : ¬ ∀ a ∈ S, ω a = true := fun hall ↦ by
                have hsub : S ⊆ T :=
                  fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hall a ha⟩
                exact hST (Finset.eq_of_subset_of_card_le hsub (by omega))
              rw [indicatorCube_apply]; split_ifs; rfl
            · intro hnot; exact absurd hTmem hnot
          simp only [q, Pi.add_apply, Finset.sum_apply, hsingle, add_sub_cancel]
      · exact ⟨q₀, hq₀_mem, fun ω hlt hle ↦ hq₀_eq ω (by omega) hle⟩

private lemma mem_indicatorSpan_of_mem_higherDegreeCube {A H : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup H] {m : ℤ} {p : (A → Bool) → H} (hp : p ∈ higherDegreeCube A m H) :
    p ∈ IndicatorSpan A m H := by
  obtain ⟨q, hq_span, hq_eq⟩ := exists_indicatorSpan_eq_on_lt m p (Fintype.card A + 1)
  have hq_cube : q ∈ higherDegreeCube A m H := indicatorSpan_le_higherDegreeCube m hq_span
  have hdiff : (⟨p - q, sub_mem hp hq_cube⟩ : higherDegreeCube A m H) = 0 := by
    rw [cornerRestrictEquiv_eq_zero_iff]
    intro ω hω
    simp [hq_eq ω (Nat.lt_succ_of_le (cubeWeight_le_card ω)) hω]
  exact (sub_eq_zero.mp (congrArg Subtype.val hdiff)) ▸ hq_span

private lemma ite_mem_higherDegreeCube_add {A H : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup H] {S : Finset A} {l m : ℤ} (hS : (S.card : ℤ) ≤ l)
    {q : (A → Bool) → H} (hq : q ∈ higherDegreeCube A m H) :
    (fun ω ↦ if ∀ a ∈ S, ω a = true then q ω else 0) ∈ higherDegreeCube A (m + l) H := by
  obtain ⟨L, hL, rfl⟩ := mem_indicatorSpan_of_mem_higherDegreeCube hq
  induction L with
  | nil =>
      have h0 : (fun ω : A → Bool ↦
          if ∀ a ∈ S, ω a = true then
            (List.map (fun y : Finset A × H ↦ indicatorCube y.1 y.2) []).sum ω
          else 0) = 0 := by ext ω; simp
      rw [h0]
      exact zero_mem _
  | cons x rest ih =>
      have hsplit : (fun ω ↦
          if ∀ a ∈ S, ω a = true then ((x :: rest).map fun y ↦ indicatorCube y.1 y.2).sum ω
          else 0) =
          indicatorCube (S ∪ x.1) x.2 +
            (fun ω ↦ if ∀ a ∈ S, ω a = true then (rest.map fun y ↦ indicatorCube y.1 y.2).sum ω
              else 0) := by
        ext ω
        rw [List.map_cons, List.sum_cons, Pi.add_apply, Pi.add_apply, ← ite_indicatorCube]
        split_ifs <;> simp
      rw [hsplit]
      have hcard : ((S ∪ x.1).card : ℤ) ≤ m + l := by
        have := Finset.card_union_le S x.1; have := hL x List.mem_cons_self; omega
      have hrest : (rest.map fun y ↦ indicatorCube y.1 y.2).sum ∈ higherDegreeCube A m H :=
        indicatorSpan_le_higherDegreeCube m
          ⟨rest, fun y hy ↦ hL y (List.mem_cons_of_mem x hy), rfl⟩
      exact add_mem (indicatorCube_mem_higherDegreeCube hcard x.2)
        (ih (fun y hy ↦ hL y (List.mem_cons_of_mem x hy)) hrest)

/-- Post-composing a cube $p \in \mathcal{P}^{A, l}(G)$ ($l \ge 0$) with a polynomial map
$P : G \to H$ of degree at most $k$ produces a cube $P \circ p \in \mathcal{P}^{A, k l}(H)$. -/
theorem comp_isPolyMap_mem_higherDegreeCube {A G H : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [AddCommGroup H] {k : ℕ} {l : ℤ} (hl : 0 ≤ l)
    {P : G → H} (hP : IsPolyMap k P) {p : (A → Bool) → G} (hp : p ∈ higherDegreeCube A l G) :
    P ∘ p ∈ higherDegreeCube A ((k : ℤ) * l) H := by
  induction k generalizing P p with
  | zero =>
      obtain ⟨c, rfl⟩ := (isPolyMap_zero_iff_exists_const P).mp hP
      rw [Nat.cast_zero, zero_mul, show ((fun _ : G ↦ c) ∘ p) = fun _ ↦ c from rfl]
      exact (mem_higherDegreeCube_zero_iff _).mpr ⟨c, rfl⟩
  | succ k ih =>
      obtain ⟨L, hL, rfl⟩ := mem_indicatorSpan_of_mem_higherDegreeCube hp
      induction L with
      | nil =>
          have hc : (fun _ : A → Bool ↦ P 0) ∈ higherDegreeCube A 0 H :=
            (mem_higherDegreeCube_zero_iff _).mpr ⟨P 0, rfl⟩
          exact higherDegreeCube_mono (mul_nonneg (Nat.cast_nonneg _) hl) hc
      | cons x rest ihL =>
          rcases x with ⟨S, g⟩
          let q : (A → Bool) → G := (rest.map fun y ↦ indicatorCube y.1 y.2).sum
          have hq : q ∈ higherDegreeCube A l G :=
            indicatorSpan_le_higherDegreeCube l
              ⟨rest, fun y hy ↦ hL y (List.mem_cons_of_mem (S, g) hy), rfl⟩
          have hS : (S.card : ℤ) ≤ l := hL (S, g) List.mem_cons_self
          have hstep : P ∘ (((S, g) :: rest).map fun y ↦ indicatorCube y.1 y.2).sum =
              P ∘ q + (fun ω ↦ if ∀ a ∈ S, ω a = true then addDeriv g P (q ω) else 0) := by
            ext ω
            simp only [Function.comp_apply, List.map_cons, List.sum_cons, Pi.add_apply,
              indicatorCube, addDeriv_apply]
            split_ifs
            · rw [add_comm g (q ω), add_sub_cancel]
            · rw [zero_add, add_zero]
          rw [hstep]
          have h1 : P ∘ q ∈ higherDegreeCube A (((k + 1 : ℕ) : ℤ) * l) H :=
            ihL (fun y hy ↦ hL y (List.mem_cons_of_mem (S, g) hy)) hq
          have h2_base : addDeriv g P ∘ q ∈ higherDegreeCube A ((k : ℤ) * l) H :=
            ih ((isPolyMap_succ_iff k P).mp hP g) hq
          have h2 : (fun ω ↦ if ∀ a ∈ S, ω a = true then addDeriv g P (q ω) else 0) ∈
              higherDegreeCube A (((k + 1 : ℕ) : ℤ) * l) H := by
            have hm := ite_mem_higherDegreeCube_add hS h2_base
            rwa [show (k : ℤ) * l + l = ((k + 1 : ℕ) : ℤ) * l by push_cast; ring] at hm
          exact add_mem h1 h2

/-- Sharp phase-polynomial sensitivity of $U^{A, l}$: if $0 \le l$, $k l < |A|$, and $f : G \to
\mathbb{C}$ is a phase polynomial of degree at most $k$, then $\|f\|_{U^{A, l}} = 1$. -/
theorem uNorm_eq_one_of_isPhasePolynomial {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] {k : ℕ} {l : ℤ} (hl₀ : 0 ≤ l) (hkl : (k : ℤ) * l < Fintype.card A)
    {f : G → ℂ} (hf : IsPhasePolynomial k f) :
    uNorm (A := A) l f = 1 := by
  obtain ⟨P, hP, rfl⟩ := hf
  refine uNorm_eq_one_of_multDeriv_eq_one fun p hp ↦ ?_
  have hcomp : P ∘ p ∈ higherDegreeCube A ((Fintype.card A : ℤ) - 1) UnitAddCircle :=
    higherDegreeCube_mono (by omega) (comp_isPolyMap_mem_higherDegreeCube hl₀ hP hp)
  have hker : boundarySub (Finset.univ : Finset A) (P ∘ p) = 0 :=
    (mem_higherDegreeCube_iff_forall_lt (P ∘ p)).mp hcomp Finset.univ (by simp)
  have hsum : ∑ ω : A → Bool, (-1 : ℤ) ^ cubeWeight ω • P (p ω) = 0 := by
    have h0 := congrFun hker (fun a ↦ False.elim (a.2 (Finset.mem_univ a.1)))
    rw [boundarySub_apply, Pi.zero_apply] at h0
    let e : (↥(Finset.univ : Finset A) → Bool) ≃ (A → Bool) :=
      { toFun := fun τ a ↦ τ ⟨a, Finset.mem_univ a⟩, invFun := fun ω a ↦ ω a.1
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have heq := Fintype.sum_equiv e
      (fun τ ↦ (-1 : ℤ) ^ cubeWeight τ •
        P (p (faceSubIncl Finset.univ τ (fun a ↦ False.elim (a.2 (Finset.mem_univ a.1))))))
      (fun ω ↦ (-1 : ℤ) ^ cubeWeight ω • P (p ω)) fun τ ↦ by
        have hw : cubeWeight (e τ) = cubeWeight τ := cubeWeight_comp_equiv
          { toFun := fun a : A ↦ ⟨a, Finset.mem_univ a⟩, invFun := Subtype.val
            left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl } τ
        have hf : faceSubIncl Finset.univ τ
            (fun a ↦ False.elim (a.2 (Finset.mem_univ a.1))) = e τ := by ext a; simp [e]
        rw [← hw, hf]
    exact heq.symm.trans h0
  rw [multDeriv_phaseExp, hsum, AddCircle.toCircle_zero, Circle.coe_one]

/-- Degree-$1$ specialization: for $k < |A|$, every phase polynomial of degree at most $k$ has
unit $U^{A, 1}$ norm. -/
theorem uNorm_one_eq_one_of_isPhasePolynomial {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] {k : ℕ} (hk : k < Fintype.card A) {f : G → ℂ}
    (hf : IsPhasePolynomial k f) :
    uNorm (A := A) 1 f = 1 :=
  uNorm_eq_one_of_isPhasePolynomial zero_le_one (by simpa using hk) hf

/-- Quadratic polynomial map $x \mapsto x^2 / 3 \pmod{1}$ from $\mathbb{Z}/3\mathbb{Z}$ into
$\mathbb{R}/\mathbb{Z}$. -/
noncomputable def quadPolyZMod3 : ZMod 3 → UnitAddCircle :=
  fun x ↦ ZMod.toAddCircle (x ^ 2)

/-- Definitional unfolding of `quadPolyZMod3`. -/
theorem quadPolyZMod3_def :
    quadPolyZMod3 = fun x : ZMod 3 ↦ ZMod.toAddCircle (x ^ 2) := by rfl

/-- Pointwise evaluation of `quadPolyZMod3`. -/
@[simp, grind =] theorem quadPolyZMod3_apply (x : ZMod 3) :
    quadPolyZMod3 x = ZMod.toAddCircle (x ^ 2) := by rfl

/-- Quadratic phase polynomial $x \mapsto e(x^2 / 3)$ on $\mathbb{Z}/3\mathbb{Z}$. -/
noncomputable def quadPhaseZMod3 : ZMod 3 → ℂ :=
  phaseExp quadPolyZMod3

/-- Definitional unfolding of `quadPhaseZMod3`. -/
theorem quadPhaseZMod3_def : quadPhaseZMod3 = phaseExp quadPolyZMod3 := by rfl

/-- Pointwise evaluation of `quadPhaseZMod3`. -/
@[simp, grind =] theorem quadPhaseZMod3_apply (x : ZMod 3) :
    quadPhaseZMod3 x = phaseExp quadPolyZMod3 x := by rfl

/-- `quadPolyZMod3` is a polynomial map of degree at most `2`. -/
theorem isPolyMap_two_quadPolyZMod3 : IsPolyMap 2 quadPolyZMod3 := by
  have hsq : IsPolyMap 2 (fun x : ZMod 3 ↦ x ^ 2) := fun h ↦ funext fun x ↦ by
    simp only [iteratedAddDeriv_succ, iteratedAddDeriv_zero, addDeriv_apply, Pi.zero_apply]; ring
  exact hsq.comp_addMonoidHom ZMod.toAddCircle

/-- `quadPhaseZMod3` is a phase polynomial of degree at most `2`. -/
theorem isPhasePolynomial_two_quadPhaseZMod3 : IsPhasePolynomial 2 quadPhaseZMod3 :=
  ⟨quadPolyZMod3, isPolyMap_two_quadPolyZMod3, rfl⟩

/-- Counterexample on $G = \mathbb{Z}/3\mathbb{Z}$, $A = \mathrm{Fin}\,4$, $l = 2$:
`quadPhaseZMod3` is a phase polynomial of degree $2 = |A| - l$ with $\|f\|_{U^3} = 1$, yet
$\|f\|_{U^{\mathrm{Fin}\,4, 2}} < 1$ (so $\|f\|_{U^{\mathrm{Fin}\,4, 2}} \ne 1$). -/
theorem remark_3_11_degree_bound_counterexample :
    IsPhasePolynomial (Fintype.card (Fin 4) - 2) quadPhaseZMod3 ∧
      AddCommGroup.gowersNorm 3 quadPhaseZMod3 = 1 ∧
      uNorm (A := Fin 4) 2 quadPhaseZMod3 < 1 := by
  have hdeg : IsPhasePolynomial (Fintype.card (Fin 4) - 2) quadPhaseZMod3 := by
    simpa using isPhasePolynomial_two_quadPhaseZMod3
  have hle1 : ∀ x : ZMod 3, ‖quadPhaseZMod3 x‖ ≤ 1 :=
    fun x ↦ (isPhasePolynomial_two_quadPhaseZMod3.norm_eq_one x).le
  have hgow : AddCommGroup.gowersNorm 3 quadPhaseZMod3 = 1 :=
    (gowersNorm_succ_eq_one_iff_isPhasePolynomial 2 hle1).mpr isPhasePolynomial_two_quadPhaseZMod3
  refine ⟨hdeg, hgow, ?_⟩
  let p₀ : (Fin 4 → Bool) → ZMod 3 :=
    indicatorCube ({0, 1} : Finset (Fin 4)) 1 + indicatorCube ({2, 3} : Finset (Fin 4)) 1
  have hp₀ : p₀ ∈ higherDegreeCube (Fin 4) 2 (ZMod 3) :=
    add_mem (indicatorCube_mem_higherDegreeCube (by decide) 1)
      (indicatorCube_mem_higherDegreeCube (by decide) 1)
  have hm_ne : multDeriv p₀ (fun _ ↦ quadPhaseZMod3) ≠ 1 := by
    rw [quadPhaseZMod3_def, multDeriv_phaseExp]
    have hmap : (∑ ω : Fin 4 → Bool, (-1 : ℤ) ^ cubeWeight ω • quadPolyZMod3 (p₀ ω)) =
        ZMod.toAddCircle (∑ ω : Fin 4 → Bool, (-1 : ℤ) ^ cubeWeight ω • (p₀ ω ^ 2)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun ω _ ↦ by rw [quadPolyZMod3_apply, map_zsmul]
    have hval : (∑ ω : Fin 4 → Bool, (-1 : ℤ) ^ cubeWeight ω • (p₀ ω ^ 2)) = (2 : ZMod 3) := by
      decide
    rw [hmap, hval]
    intro h1
    have hcirc : AddCircle.toCircle (ZMod.toAddCircle (2 : ZMod 3)) =
        AddCircle.toCircle (0 : UnitAddCircle) := by
      rw [AddCircle.toCircle_zero]; exact Subtype.ext h1
    have h0 : ZMod.toAddCircle (2 : ZMod 3) = 0 := AddCircle.injective_toCircle one_ne_zero hcirc
    exact absurd (ZMod.toAddCircle_eq_zero.mp h0) (by decide)
  have hne : uNorm (A := Fin 4) 2 quadPhaseZMod3 ≠ 1 := fun hu ↦
    hm_ne ((uNorm_eq_one_iff_forall_multDeriv_eq_one 2 hle1).mp hu p₀ hp₀)
  exact lt_of_le_of_ne (uNorm_le_one 2 hle1) hne

end GeneralizedSensitivity

end Papers.arxiv_2508_08968
