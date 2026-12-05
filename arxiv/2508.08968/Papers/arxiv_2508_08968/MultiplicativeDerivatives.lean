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

public import Mathlib.Data.Nat.Bits
public import Papers.arxiv_2508_08968.CubeBasics
public import Papers.arxiv_2508_08968.HigherDegreeCubes
public import Papers.arxiv_2508_08968.PoissonSummation

/-!
# Multiplicative Discrete Derivatives and Splitting Identities

Formalization of the first part of Section 3 ("$2^d$-ary Inner Products and $U^{d,l}$ Norms for
Finite Abelian Groups") of Martin Niepel's *Parseval-type identities for Gowers uniformity norms
in finite abelian groups* (`arXiv:2508.08968v1`): translation operators, first-order and
higher-order multiplicative discrete derivatives, coordinate-relabeling equivariance, and
Proposition `\ref{prop:dersplit}` splitting identities under standard Lean axioms.

## Main declarations

* `shiftFn`, `shiftCube`, `firstOrderDeriv`, `faceFnCube`, `pairFnCube`: translation operators,
  first-order multiplicative discrete derivatives, and binary cube splitting for function cubes.
* `weightOdd`, `multDeriv`, `multDeriv_perm`, `multDeriv_split_face`, `multDeriv_add_shift`,
  `multDeriv_swapCoord`, `multDeriv_swap_pair`, `multDeriv_split_triple`:
  higher-order multiplicative discrete derivatives, relabeling invariance, and Proposition 3.4
  splitting identities.

## Source correspondence

* `main.tex` (`\label{sec:norms}`, Section 3):
  * Eqs. `\eqref{productder}`, `\eqref{translateder}`: `shiftFn`, `shiftCube`, `firstOrderDeriv`.
  * Definition `\eqref{disc_der}`: `weightOdd`, `multDeriv`.
  * Proposition `\ref{prop:dersplit}` (i)–(v): `multDeriv_split_face`, `multDeriv_add_shift`,
    `multDeriv_swapCoord`, `multDeriv_swap_pair`, `multDeriv_split_triple`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2508_08968

/-! ### Shift Operators, First-Order Derivatives, and Function-Cube Splitting -/

section ShiftAndSplit

/-- Translation operator $(T^y f)(x) = f(x + y)$ on complex-valued functions. -/
def shiftFn {G : Type*} [Add G] (y : G) (f : G → ℂ) : G → ℂ := fun x ↦ f (x + y)

/-- Definitional unfolding of `shiftFn`. -/
theorem shiftFn_def {G : Type*} [Add G] (y : G) (f : G → ℂ) :
    shiftFn y f = fun x ↦ f (x + y) := by rfl

/-- Pointwise evaluation of `shiftFn`. -/
@[simp, grind =] theorem shiftFn_apply {G : Type*} [Add G] (y : G) (f : G → ℂ) (x : G) :
    shiftFn y f x = f (x + y) := by rfl

/-- Shifting by `0` leaves a function unchanged. -/
@[simp] theorem shiftFn_zero {G : Type*} [AddZeroClass G] (f : G → ℂ) :
    shiftFn 0 f = f := by ext x; simp

/-- Composition law for shifts: $T^{y_1 + y_2} f = T^{y_1}(T^{y_2} f)$. -/
theorem shiftFn_add {G : Type*} [AddSemigroup G] (y₁ y₂ : G) (f : G → ℂ) :
    shiftFn (y₁ + y₂) f = shiftFn y₁ (shiftFn y₂ f) := by ext x; simp [add_assoc]

/-- Shifting a constant function leaves it unchanged. -/
@[simp] theorem shiftFn_const {G : Type*} [Add G] (y : G) (c : ℂ) :
    shiftFn y (fun _ ↦ c) = fun _ ↦ c := by rfl

/-- Shifting commutes with complex conjugation. -/
theorem shiftFn_conj {G : Type*} [Add G] (y : G) (f : G → ℂ) :
    shiftFn y (fun x ↦ starRingEnd ℂ (f x)) = fun x ↦ starRingEnd ℂ (shiftFn y f x) := by rfl

/-- Shifting distributes over pointwise function addition. -/
theorem shiftFn_add_fn {G : Type*} [Add G] (y : G) (f₀ f₁ : G → ℂ) :
    shiftFn y (f₀ + f₁) = shiftFn y f₀ + shiftFn y f₁ := by rfl

/-- Shifting commutes with scalar multiplication. -/
theorem shiftFn_smul {G : Type*} [Add G] (y : G) (c : ℂ) (f : G → ℂ) :
    shiftFn y (c • f) = c • shiftFn y f := by rfl

/-- Vertexwise cube translation $(T^q F)_\omega(x) = F_\omega(x + q(\omega))$. -/
def shiftCube {A G : Type*} [Add G] (q : (A → Bool) → G) (F : (A → Bool) → G → ℂ) :
    (A → Bool) → G → ℂ := fun ω x ↦ F ω (x + q ω)

/-- Definitional unfolding of `shiftCube`. -/
theorem shiftCube_def {A G : Type*} [Add G] (q : (A → Bool) → G) (F : (A → Bool) → G → ℂ) :
    shiftCube q F = fun ω x ↦ F ω (x + q ω) := by rfl

/-- Pointwise evaluation of `shiftCube`. -/
@[simp, grind =] theorem shiftCube_apply {A G : Type*} [Add G] (q : (A → Bool) → G)
    (F : (A → Bool) → G → ℂ) (ω : A → Bool) (x : G) :
    shiftCube q F ω x = F ω (x + q ω) := by rfl

/-- Shifting a function cube by `0` leaves it unchanged. -/
@[simp] theorem shiftCube_zero {A G : Type*} [AddZeroClass G] (F : (A → Bool) → G → ℂ) :
    shiftCube (0 : (A → Bool) → G) F = F := by ext ω x; simp

/-- Composition law for cube shifts: $T^{q_1 + q_2} F = T^{q_1}(T^{q_2} F)$. -/
theorem shiftCube_add {A G : Type*} [AddSemigroup G] (q₁ q₂ : (A → Bool) → G)
    (F : (A → Bool) → G → ℂ) : shiftCube (q₁ + q₂) F = shiftCube q₁ (shiftCube q₂ F) := by
  ext ω x; simp [add_assoc]

/-- Shifting a vertexwise-constant value cube leaves it unchanged. -/
@[simp] theorem shiftCube_const {A G : Type*} [Add G] (q : (A → Bool) → G) (c : ℂ) :
    shiftCube q (fun _ _ ↦ c) = fun _ _ ↦ c := by rfl

/-- Shifting a cube of unit constant functions leaves it unchanged. -/
@[simp] theorem shiftCube_const_one {A G : Type*} [Add G] (q : (A → Bool) → G) :
    shiftCube q (fun _ ↦ (1 : G → ℂ)) = fun _ ↦ (1 : G → ℂ) := by rfl

/-- Shifting by a constant vector cube equals vertexwise `shiftFn`. -/
theorem shiftCube_const_vec {A G : Type*} [Add G] (y : G) (F : (A → Bool) → G → ℂ) :
    shiftCube (fun _ ↦ y) F = fun ω ↦ shiftFn y (F ω) := by rfl

/-- Shifting a function cube commutes with pointwise complex conjugation. -/
theorem shiftCube_conj {A G : Type*} [Add G] (q : (A → Bool) → G) (F : (A → Bool) → G → ℂ) :
    shiftCube q (fun ω x ↦ starRingEnd ℂ (F ω x)) =
      fun ω x ↦ starRingEnd ℂ (shiftCube q F ω x) := by rfl

/-- First-order multiplicative discrete derivative
$\overline{\Delta}^{\{i\}}_h(f_0, f_1)(x) = f_0(x)\,\overline{f_1(x + h)}$
(eqs. `\eqref{productder}`, `\eqref{translateder}`). -/
def firstOrderDeriv {G : Type*} [Add G] (h : G) (f₀ f₁ : G → ℂ) : G → ℂ :=
  fun x ↦ f₀ x * starRingEnd ℂ (f₁ (x + h))

/-- Definitional unfolding of `firstOrderDeriv`. -/
theorem firstOrderDeriv_def {G : Type*} [Add G] (h : G) (f₀ f₁ : G → ℂ) :
    firstOrderDeriv h f₀ f₁ = fun x ↦ f₀ x * starRingEnd ℂ (f₁ (x + h)) := by rfl

/-- Pointwise evaluation of `firstOrderDeriv`. -/
@[simp, grind =] theorem firstOrderDeriv_apply {G : Type*} [Add G] (h : G) (f₀ f₁ : G → ℂ)
    (x : G) : firstOrderDeriv h f₀ f₁ x = f₀ x * starRingEnd ℂ (f₁ (x + h)) := by rfl

/-- Shift-operator expression $\overline{\Delta}^{\{i\}}_h(f_0, f_1) = f_0\,\overline{T^h f_1}$
(eq. `\eqref{translateder}`). -/
theorem firstOrderDeriv_eq_mul_conj_shift {G : Type*} [Add G] (h : G) (f₀ f₁ : G → ℂ) :
    firstOrderDeriv h f₀ f₁ = fun x ↦ f₀ x * starRingEnd ℂ (shiftFn h f₁ x) := by rfl

/-- Evaluating `firstOrderDeriv` with second argument equal to `1`. -/
@[simp] theorem firstOrderDeriv_one_right {G : Type*} [Add G] (h : G) (f₀ : G → ℂ) :
    firstOrderDeriv h f₀ 1 = f₀ := by ext x; simp

/-- Restriction of a function cube $F$ to the $b$-face in coordinate $i$. -/
def faceFnCube {A K : Type*} [DecidableEq A] (i : A) (b : Bool)
    (F : (A → Bool) → K → ℂ) : ({a : A // a ≠ i} → Bool) → K → ℂ :=
  fun ω' ↦ F (faceIncl i b ω')

/-- Definitional unfolding of `faceFnCube`. -/
theorem faceFnCube_def {A K : Type*} [DecidableEq A] (i : A) (b : Bool)
    (F : (A → Bool) → K → ℂ) : faceFnCube i b F = fun ω' ↦ F (faceIncl i b ω') := by rfl

/-- Pointwise evaluation of `faceFnCube`. -/
@[simp, grind =] theorem faceFnCube_apply {A K : Type*} [DecidableEq A] (i : A) (b : Bool)
    (F : (A → Bool) → K → ℂ) (ω' : {a : A // a ≠ i} → Bool) :
    faceFnCube i b F ω' = F (faceIncl i b ω') := by rfl

/-- Assembling an $A$-cube of functions from its $(0_i, 1_i)$ pair of
$(A \setminus \{i\})$-faces. -/
def pairFnCube {A K : Type*} (i : A)
    (F₀ F₁ : ({a : A // a ≠ i} → Bool) → K → ℂ) : (A → Bool) → K → ℂ :=
  fun ω ↦ if ω i then F₁ (projCompl i ω) else F₀ (projCompl i ω)

/-- Definitional unfolding of `pairFnCube`. -/
theorem pairFnCube_def {A K : Type*} (i : A)
    (F₀ F₁ : ({a : A // a ≠ i} → Bool) → K → ℂ) :
    pairFnCube i F₀ F₁ = fun ω ↦ if ω i then F₁ (projCompl i ω) else F₀ (projCompl i ω) := by rfl

/-- Pointwise evaluation of `pairFnCube`. -/
@[simp, grind =] theorem pairFnCube_apply {A K : Type*} (i : A)
    (F₀ F₁ : ({a : A // a ≠ i} → Bool) → K → ℂ) (ω : A → Bool) :
    pairFnCube i F₀ F₁ ω = if ω i then F₁ (projCompl i ω) else F₀ (projCompl i ω) := by rfl

/-- Extracting the `false` face from `pairFnCube` recovers `F₀`. -/
@[simp, grind =] theorem faceFnCube_pairFnCube_false {A K : Type*} [DecidableEq A] (i : A)
    (F₀ F₁ : ({a : A // a ≠ i} → Bool) → K → ℂ) :
    faceFnCube i false (pairFnCube i F₀ F₁) = F₀ := by ext ω' x; simp

/-- Extracting the `true` face from `pairFnCube` recovers `F₁`. -/
@[simp, grind =] theorem faceFnCube_pairFnCube_true {A K : Type*} [DecidableEq A] (i : A)
    (F₀ F₁ : ({a : A // a ≠ i} → Bool) → K → ℂ) :
    faceFnCube i true (pairFnCube i F₀ F₁) = F₁ := by ext ω' x; simp

/-- Reassembling a function cube from its `false` and `true` faces along coordinate `i`. -/
@[simp] theorem pairFnCube_faceFnCube {A K : Type*} [DecidableEq A] (i : A)
    (F : (A → Bool) → K → ℂ) : pairFnCube i (faceFnCube i false F) (faceFnCube i true F) = F := by
  ext ω x
  cases hω : ω i <;> simp only [pairFnCube_apply, faceFnCube_apply, hω, Bool.false_eq_true,
    ↓reduceIte] <;> rw [← hω, faceIncl_projCoord_projCompl]

/-- Assembling two identical constant function cubes yields the constant function cube. -/
@[simp] theorem pairFnCube_const {A K : Type*} (i : A) (f : K → ℂ) :
    pairFnCube i (fun _ ↦ f) (fun _ ↦ f) = fun _ ↦ f := by ext ω x; simp

/-- Restricting a constant function cube to a face yields the constant function cube. -/
@[simp] theorem faceFnCube_const {A K : Type*} [DecidableEq A] (i : A) (b : Bool) (f : K → ℂ) :
    faceFnCube i b (fun _ ↦ f) = fun _ ↦ f := by rfl

/-- Face restriction commutes with `shiftCube`. -/
theorem faceFnCube_shiftCube {A G : Type*} [DecidableEq A] [AddCommGroup G] (i : A) (b : Bool)
    (q : (A → Bool) → G) (F : (A → Bool) → G → ℂ) :
    faceFnCube i b (shiftCube q F) = shiftCube (faceRestrict i b q) (faceFnCube i b F) := by rfl

/-- Shifting `pairFnCube` by `pullbackCompl i r` shifts both face cubes by `r`. -/
theorem shiftCube_pullbackCompl_pairFnCube {A G : Type*} [AddCommGroup G] (i : A)
    (r : ({a : A // a ≠ i} → Bool) → G) (F₀ F₁ : ({a : A // a ≠ i} → Bool) → G → ℂ) :
    shiftCube (pullbackCompl i r) (pairFnCube i F₀ F₁) =
      pairFnCube i (shiftCube r F₀) (shiftCube r F₁) := by
  ext ω x; cases hω : ω i <;> simp [hω]

end ShiftAndSplit

/-! ### Parity, Multiplicative Discrete Derivative, and Proposition 3.4 -/

section MultiplicativeDerivative

/-- Parity indicator of the Hamming weight $|\omega| \bmod 2$ (`true` iff $|\omega|$ is odd). -/
def weightOdd {A : Type*} [Fintype A] (ω : A → Bool) : Bool := Nat.bodd (cubeWeight ω)

/-- Definitional unfolding of `weightOdd`. -/
theorem weightOdd_def {A : Type*} [Fintype A] (ω : A → Bool) :
    weightOdd ω = Nat.bodd (cubeWeight ω) := by rfl

/-- Parity is preserved by coordinate relabeling `e : A ≃ A'`. -/
@[simp] theorem weightOdd_comp_equiv {A A' : Type*} [Fintype A] [Fintype A']
    (e : A ≃ A') (ω' : A' → Bool) :
    weightOdd (ω' ∘ e) = weightOdd ω' := by
  rw [weightOdd_def, weightOdd_def, cubeWeight_comp_equiv]

/-- Parity is preserved by `faceIncl i false`. -/
@[simp, grind =] theorem weightOdd_faceIncl_false {A : Type*} [Fintype A] [DecidableEq A]
    (i : A) (ω' : {a : A // a ≠ i} → Bool) : weightOdd (faceIncl i false ω') = weightOdd ω' := by
  rw [weightOdd_def, weightOdd_def, cubeWeight_faceIncl_false]

/-- Parity flips under `faceIncl i true`. -/
@[simp, grind =] theorem weightOdd_faceIncl_true {A : Type*} [Fintype A] [DecidableEq A]
    (i : A) (ω' : {a : A // a ≠ i} → Bool) : weightOdd (faceIncl i true ω') = !(weightOdd ω') := by
  rw [weightOdd_def, weightOdd_def, cubeWeight_faceIncl_true, Nat.bodd_succ]

/-- The all-`false` vertex has even weight (`weightOdd = false`). -/
@[simp] theorem weightOdd_const_false {A : Type*} [Fintype A] :
    weightOdd (fun _ : A ↦ false) = false := by
  rw [weightOdd_def, cubeWeight_eq_sum]; simp

/-- Every vertex of an empty binary cube has even weight. -/
@[simp] theorem weightOdd_of_isEmpty {A : Type*} [Fintype A] [IsEmpty A] (ω : A → Bool) :
    weightOdd ω = false := by rw [weightOdd_def, cubeWeight_of_isEmpty, Nat.bodd_zero]

/-- Boolean negation on `signConj`: $\mathcal{C}^{\neg b}(z) = \mathcal{C}^b(\overline{z})$. -/
theorem signConj_not (b : Bool) (z : ℂ) :
    signConj (!b) z = signConj b (starRingEnd ℂ z) := by cases b <;> simp

/-- Boolean XOR composition on `signConj`:
$\mathcal{C}^{b_1 \oplus b_2}(z) = \mathcal{C}^{b_1}(\mathcal{C}^{b_2}(z))$. -/
theorem signConj_xor (b₁ b₂ : Bool) (z : ℂ) :
    signConj (xor b₁ b₂) z = signConj b₁ (signConj b₂ z) := by cases b₁ <;> cases b₂ <;> simp

/-- `signConj` is additive. -/
theorem signConj_add (b : Bool) (z w : ℂ) :
    signConj b (z + w) = signConj b z + signConj b w := by cases b <;> simp

/-- `signConj` commutes with finite sums. -/
theorem signConj_sum {ι : Type*} (b : Bool) (s : Finset ι) (f : ι → ℂ) :
    signConj b (∑ i ∈ s, f i) = ∑ i ∈ s, signConj b (f i) := by cases b <;> simp

/-- `signConj` fixes real scalars. -/
@[simp] theorem signConj_ofReal (b : Bool) (r : ℝ) :
    signConj b (r : ℂ) = (r : ℂ) := by cases b <;> simp

/-- Higher-order multiplicative discrete derivative
$\overline{\Delta}^A_{p}(F) =
\prod_{\omega \in \{0,1\}^A} \mathcal{C}^{|\omega|} f_\omega(p(\omega))$
(eq. `\eqref{disc_der}`). -/
def multDeriv {A K : Type*} [Fintype A] [DecidableEq A] (p : (A → Bool) → K)
    (F : (A → Bool) → K → ℂ) : ℂ :=
  ∏ ω : A → Bool, signConj (weightOdd ω) (F ω (p ω))

/-- Definitional unfolding of `multDeriv`. -/
theorem multDeriv_def {A K : Type*} [Fintype A] [DecidableEq A] (p : (A → Bool) → K)
    (F : (A → Bool) → K → ℂ) :
    multDeriv p F = ∏ ω : A → Bool, signConj (weightOdd ω) (F ω (p ω)) := by rfl

/-- Evaluation formula for `multDeriv`. -/
@[simp, grind =] theorem multDeriv_apply {A K : Type*} [Fintype A] [DecidableEq A]
    (p : (A → Bool) → K) (F : (A → Bool) → K → ℂ) :
    multDeriv p F = ∏ ω : A → Bool, signConj (weightOdd ω) (F ω (p ω)) := by rfl

/-- Congruence for `multDeriv` when function cubes agree at every point `p ω`. -/
theorem multDeriv_congr {A K : Type*} [Fintype A] [DecidableEq A] {p : (A → Bool) → K}
    {F₁ F₂ : (A → Bool) → K → ℂ} (h : ∀ ω, F₁ ω (p ω) = F₂ ω (p ω)) :
    multDeriv p F₁ = multDeriv p F₂ :=
  Finset.prod_congr rfl fun ω _ ↦ congrArg (signConj (weightOdd ω)) (h ω)

/-- Invariance of `multDeriv` under coordinate relabeling `e : A ≃ A'`. -/
theorem multDeriv_perm {A A' K : Type*} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    (e : A ≃ A') (p : (A → Bool) → K) (F : (A → Bool) → K → ℂ) :
    multDeriv (fun ω' : A' → Bool ↦ p (ω' ∘ e)) (fun ω' : A' → Bool ↦ F (ω' ∘ e)) =
      multDeriv p F := by
  rw [multDeriv_apply, multDeriv_apply]
  exact Fintype.prod_equiv (Equiv.piCongrLeft' (fun _ ↦ Bool) e.symm)
    (fun ω' ↦ signConj (weightOdd ω') (F (ω' ∘ e) (p (ω' ∘ e))))
    (fun ω ↦ signConj (weightOdd ω) (F ω (p ω)))
    (fun ω' ↦ by
      have heq : Equiv.piCongrLeft' (fun _ ↦ Bool) e.symm ω' = ω' ∘ e :=
        funext fun a ↦ by simp
      rw [heq, weightOdd_comp_equiv])

/-- Multiplicative discrete derivative of the all-`1` function cube equals `1`. -/
theorem multDeriv_const_one {A K : Type*} [Fintype A] [DecidableEq A]
    (p : (A → Bool) → K) : multDeriv p (fun _ _ ↦ (1 : ℂ)) = 1 := by simp [multDeriv_apply]

/-- Multiplicative discrete derivative of the identically zero function cube equals `0`. -/
theorem multDeriv_zero_fn {A K : Type*} [Fintype A] [DecidableEq A]
    (p : (A → Bool) → K) : multDeriv p (0 : (A → Bool) → K → ℂ) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ (fun _ : A ↦ false)) ?_
  have h0 : (0 : (A → Bool) → K → ℂ) (fun _ ↦ false) (p (fun _ ↦ false)) = 0 := rfl
  rw [h0]; cases weightOdd (fun _ : A ↦ false) <;> simp

/-- If some coordinate function vanishes at `p ω`, then `multDeriv p F = 0`. -/
theorem multDeriv_eq_zero_of_exists {A K : Type*} [Fintype A] [DecidableEq A]
    {p : (A → Bool) → K} {F : (A → Bool) → K → ℂ} (h : ∃ ω, F ω (p ω) = 0) :
    multDeriv p F = 0 := by
  obtain ⟨ω, hω⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ ω) (by cases weightOdd ω <;> simp [hω])

/-- Pointwise conjugation commutes with `multDeriv`. -/
theorem multDeriv_conj {A K : Type*} [Fintype A] [DecidableEq A] (p : (A → Bool) → K)
    (F : (A → Bool) → K → ℂ) :
    multDeriv p (fun ω x ↦ starRingEnd ℂ (F ω x)) = starRingEnd ℂ (multDeriv p F) := by
  rw [multDeriv_apply, multDeriv_apply, map_prod]
  exact Finset.prod_congr rfl fun ω _ ↦ by cases weightOdd ω <;> simp

/-- Pointwise multiplication of function cubes distributes over `multDeriv`. -/
theorem multDeriv_mul {A K : Type*} [Fintype A] [DecidableEq A] (p : (A → Bool) → K)
    (F₁ F₂ : (A → Bool) → K → ℂ) :
    multDeriv p (fun ω x ↦ F₁ ω x * F₂ ω x) = multDeriv p F₁ * multDeriv p F₂ := by
  rw [multDeriv_apply, multDeriv_apply, multDeriv_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun ω _ ↦ signConj_mul (weightOdd ω) _ _

/-- Single-coordinate scalar homogeneity of `multDeriv`. -/
theorem multDeriv_smul_cube {A K : Type*} [Fintype A] [DecidableEq A] (p : (A → Bool) → K)
    (F : (A → Bool) → K → ℂ) (ω₀ : A → Bool) (c : ℂ) :
    multDeriv p (Function.update F ω₀ (c • F ω₀)) = signConj (weightOdd ω₀) c * multDeriv p F := by
  rw [multDeriv_apply, multDeriv_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ω₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ω₀)]
  have hrest : ∏ ω ∈ Finset.univ.erase ω₀,
      signConj (weightOdd ω) (Function.update F ω₀ (c • F ω₀) ω (p ω)) =
      ∏ ω ∈ Finset.univ.erase ω₀, signConj (weightOdd ω) (F ω (p ω)) :=
    Finset.prod_congr rfl fun ω hω ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hω).1]
  rw [hrest, Function.update_self, Pi.smul_apply, smul_eq_mul, signConj_mul, mul_assoc]

private lemma card_weightOdd_eq {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] (b : Bool) :
    #{ω : A → Bool | weightOdd ω = b} = 2 ^ (Fintype.card A - 1) := by
  obtain ⟨i⟩ := ‹Nonempty A›
  let e : ({a : A // a ≠ i} → Bool) ≃ {ω : A → Bool // weightOdd ω = b} :=
    { toFun := fun ω' ↦
        ⟨faceIncl i (xor b (weightOdd ω')) ω',
          by cases b <;> cases hw : weightOdd ω' <;> simp [hw]⟩
      invFun := fun ω ↦ projCompl i ω.1
      left_inv := fun ω' ↦ projCompl_faceIncl i _ ω'
      right_inv := fun ⟨ω, hω⟩ ↦ Subtype.ext (by
        have hrec := faceIncl_projCoord_projCompl i ω
        cases hωi : ω i
        · have h1' : weightOdd ω = weightOdd (projCompl i ω) := by
            conv_lhs => rw [← hrec, hωi]
            exact weightOdd_faceIncl_false i (projCompl i ω)
          have hxor : xor b (weightOdd (projCompl i ω)) = false := by
            rw [← hω, h1']; cases weightOdd (projCompl i ω) <;> rfl
          change faceIncl i (xor b (weightOdd (projCompl i ω))) (projCompl i ω) = ω
          rw [hxor, ← hωi, hrec]
        · have h1' : weightOdd ω = !(weightOdd (projCompl i ω)) := by
            conv_lhs => rw [← hrec, hωi]
            exact weightOdd_faceIncl_true i (projCompl i ω)
          have hxor : xor b (weightOdd (projCompl i ω)) = true := by
            rw [← hω, h1']; cases weightOdd (projCompl i ω) <;> rfl
          change faceIncl i (xor b (weightOdd (projCompl i ω))) (projCompl i ω) = ω
          rw [hxor, ← hωi, hrec]) }
  have hcard : Fintype.card {a : A // a ≠ i} = Fintype.card A - 1 := by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe i); rw [Fintype.card_option] at h; omega
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, hcard]

/-- Diagonal scalar homogeneity of `multDeriv` for nonempty `A`:
$\overline{\Delta}^A_p(c \cdot F) = \|c\|^{2^{|A|}} \overline{\Delta}^A_p(F)$. -/
theorem multDeriv_smul_diag {A K : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (p : (A → Bool) → K) (c : ℂ) (F : (A → Bool) → K → ℂ) :
    multDeriv p (fun ω ↦ c • F ω) = ((‖c‖ ^ (2 ^ Fintype.card A) : ℝ) : ℂ) * multDeriv p F := by
  rw [multDeriv_apply, multDeriv_apply]
  have hsplit : (∏ ω : A → Bool, signConj (weightOdd ω) ((c • F ω) (p ω))) =
      (∏ ω : A → Bool, signConj (weightOdd ω) c) *
        ∏ ω : A → Bool, signConj (weightOdd ω) (F ω (p ω)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun ω _ ↦ signConj_mul (weightOdd ω) c (F ω (p ω))
  have hpart : (∏ ω : A → Bool, signConj (weightOdd ω) c) =
      (∏ _ω ∈ Finset.univ.filter (fun ω : A → Bool ↦ weightOdd ω = false), c) *
        ∏ _ω ∈ Finset.univ.filter (fun ω : A → Bool ↦ weightOdd ω = true), starRingEnd ℂ c := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun ω : A → Bool ↦ weightOdd ω = false)]
    congr 1
    · exact Finset.prod_congr rfl fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2, signConj_false]
    · exact Finset.prod_congr (by ext ω; simp) fun ω hω ↦ by
        have ht : weightOdd ω = true := by simpa using (Finset.mem_filter.mp hω).2
        rw [ht, signConj_true]
  have hpow : 2 * (2 ^ (Fintype.card A - 1)) = 2 ^ Fintype.card A := by
    rw [← pow_succ', Nat.sub_add_cancel Fintype.card_pos]
  rw [hsplit, hpart, Finset.prod_const, Finset.prod_const, card_weightOdd_eq false,
    card_weightOdd_eq true, ← mul_pow, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, ← pow_mul, hpow]

/-- Single-coordinate additivity of `multDeriv`. -/
theorem multDeriv_add_update {A K : Type*} [Fintype A] [DecidableEq A] (p : (A → Bool) → K)
    (F : (A → Bool) → K → ℂ) (ω₀ : A → Bool) (f₀ f₁ : K → ℂ) :
    multDeriv p (Function.update F ω₀ (f₀ + f₁)) =
      multDeriv p (Function.update F ω₀ f₀) + multDeriv p (Function.update F ω₀ f₁) := by
  rw [multDeriv_apply, multDeriv_apply, multDeriv_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ω₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ω₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ω₀)]
  have hrest : ∀ g : K → ℂ, ∏ ω ∈ Finset.univ.erase ω₀,
      signConj (weightOdd ω) (Function.update F ω₀ g ω (p ω)) =
      ∏ ω ∈ Finset.univ.erase ω₀, signConj (weightOdd ω) (F ω (p ω)) := fun g ↦
    Finset.prod_congr rfl fun ω hω ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hω).1]
  rw [hrest (f₀ + f₁), hrest f₀, hrest f₁, Function.update_self, Function.update_self,
    Function.update_self, Pi.add_apply, signConj_add, add_mul]

/-- Full multilinear expansion of `multDeriv (F₀ + F₁)` over all boolean vertex choices. -/
theorem multDeriv_add_cubes {A K : Type*} [Fintype A] [DecidableEq A] (p : (A → Bool) → K)
    (F₀ F₁ : (A → Bool) → K → ℂ) :
    multDeriv p (F₀ + F₁) =
      ∑ ε : (A → Bool) → Bool, multDeriv p (fun ω ↦ if ε ω then F₁ ω else F₀ ω) := by
  have hexpand : (∏ ω : A → Bool, signConj (weightOdd ω) ((F₀ + F₁) ω (p ω))) =
      ∏ ω : A → Bool, ∑ b : Bool,
        signConj (weightOdd ω) (if b then F₁ ω (p ω) else F₀ ω (p ω)) := by
    refine Finset.prod_congr rfl fun ω _ ↦ ?_
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← signConj_add, add_comm]
    rfl
  rw [multDeriv_apply, hexpand, Finset.prod_univ_sum]
  exact Fintype.sum_equiv (Equiv.refl ((A → Bool) → Bool)) _ _ fun ε ↦
    Finset.prod_congr rfl fun ω _ ↦ by cases h : ε ω <;> simp [h]

/-- For empty `A`, `multDeriv p F` reduces to evaluation at the unique vertex. -/
theorem multDeriv_of_isEmpty {A K : Type*} [Fintype A] [DecidableEq A] [IsEmpty A]
    (p : (A → Bool) → K) (F : (A → Bool) → K → ℂ) :
    multDeriv p F = F (fun _ ↦ false) (p (fun _ ↦ false)) := by
  have hall : ∀ ω : A → Bool, ω = fun _ ↦ false :=
    fun ω ↦ funext fun a ↦ IsEmpty.elim ‹IsEmpty A› a
  rw [multDeriv_apply, Finset.prod_eq_single (fun _ ↦ false)
    (fun ω _ hne ↦ absurd (hall ω) hne) (fun h ↦ absurd (Finset.mem_univ _) h),
    weightOdd_of_isEmpty, signConj_false]

/-- Splitting `multDeriv` along a coordinate `i : A` into `false` and `true` faces. -/
theorem multDeriv_split_coord {A K : Type*} [Fintype A] [DecidableEq A] (i : A)
    (p : (A → Bool) → K) (F : (A → Bool) → K → ℂ) :
    multDeriv p F =
      (∏ ω' : {a : A // a ≠ i} → Bool,
          signConj (weightOdd ω') (F (faceIncl i false ω') (p (faceIncl i false ω')))) *
        starRingEnd ℂ
          (∏ ω' : {a : A // a ≠ i} → Bool,
            signConj (weightOdd ω') (F (faceIncl i true ω') (p (faceIncl i true ω')))) := by
  have hprod := Fintype.prod_equiv (cubeSplitEquiv i).symm
    (fun q : ({a : A // a ≠ i} → Bool) × Bool ↦ signConj (weightOdd ((cubeSplitEquiv i).symm q))
      (F ((cubeSplitEquiv i).symm q) (p ((cubeSplitEquiv i).symm q))))
    (fun ω ↦ signConj (weightOdd ω) (F ω (p ω))) (fun _ ↦ rfl)
  rw [multDeriv_apply, ← hprod, Fintype.prod_prod_type]
  simp_rw [Fintype.prod_bool, Finset.prod_mul_distrib, mul_comm, map_prod]
  congr 1
  · exact Finset.prod_congr rfl fun ω' _ ↦ by simp [cubeSplitEquiv_symm_apply]
  · refine Finset.prod_congr rfl fun ω' _ ↦ ?_
    simp only [cubeSplitEquiv_symm_apply, weightOdd_faceIncl_true, signConj_not]
    cases weightOdd ω' <;> simp

/-- **Proposition 3.4 (i)** (`prop:dersplit`): splitting the multiplicative discrete derivative
$\overline{\Delta}^A_p(F_{0_i}, F_{1_i})$ along coordinate $i$ using the first-order derivative. -/
theorem multDeriv_split_face {A G : Type*} [Fintype A] [DecidableEq A] [AddCommGroup G] (i : A)
    (p : (A → Bool) → G) (F₀ F₁ : ({a : A // a ≠ i} → Bool) → G → ℂ) :
    multDeriv p (pairFnCube i F₀ F₁) =
      multDeriv (faceRestrict i false p)
        (fun ω' ↦ firstOrderDeriv (-boundaryCoord i p ω') (F₀ ω') (F₁ ω')) := by
  rw [multDeriv_split_coord i p (pairFnCube i F₀ F₁), multDeriv_apply, map_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω' _ ↦ ?_
  have hp1 : p (faceIncl i true ω') = p (faceIncl i false ω') + (-boundaryCoord i p ω') := by
    rw [boundaryCoord_apply]; abel
  simp only [pairFnCube_apply, faceIncl_self, Bool.false_eq_true, ↓reduceIte, projCompl_faceIncl,
    faceRestrict_apply, hp1, firstOrderDeriv_apply, signConj_mul]
  congr 1; cases weightOdd ω' <;> simp

/-- **Proposition 3.4 (ii)** (`prop:dersplit`): translation invariance
$\overline{\Delta}^A_{p + q}(F) = \overline{\Delta}^A_p(T^q F)$. -/
theorem multDeriv_add_shift {A G : Type*} [Fintype A] [DecidableEq A] [Add G]
    (p q : (A → Bool) → G) (F : (A → Bool) → G → ℂ) :
    multDeriv (p + q) F = multDeriv p (shiftCube q F) :=
  Finset.prod_congr rfl fun ω _ ↦ by simp

/-- **Proposition 3.4 (iii)** (`prop:dersplit`): swapping the `i`-th coordinate in a point cube
equals shifting `F₀` by `-δ_i p` and `F₁` by `δ_i p`. -/
theorem multDeriv_swapCoord {A G : Type*} [Fintype A] [DecidableEq A] [AddCommGroup G] (i : A)
    (p : (A → Bool) → G) (F₀ F₁ : ({a : A // a ≠ i} → Bool) → G → ℂ) :
    multDeriv (swapCoordEquiv i p) (pairFnCube i F₀ F₁) =
      multDeriv p (pairFnCube i (shiftCube (-boundaryCoord i p) F₀)
        (shiftCube (boundaryCoord i p) F₁)) := by
  have heq : swapCoordEquiv i p =
      p + fun ω ↦ if ω i then boundaryCoord i p (projCompl i ω)
        else -boundaryCoord i p (projCompl i ω) := by
    ext ω; cases hω : ω i
    · have hrec : ω = faceIncl i false (projCompl i ω) :=
        hω ▸ (faceIncl_projCoord_projCompl i ω).symm
      conv_lhs => rw [hrec, swapCoordEquiv_faceIncl_false]
      conv_rhs => rw [Pi.add_apply, hrec]
      simp [boundaryCoord_apply]
    · have hrec : ω = faceIncl i true (projCompl i ω) :=
        hω ▸ (faceIncl_projCoord_projCompl i ω).symm
      conv_lhs => rw [hrec, swapCoordEquiv_faceIncl_true]
      conv_rhs => rw [Pi.add_apply, hrec]
      simp [boundaryCoord_apply]
  rw [heq, multDeriv_add_shift]
  exact multDeriv_congr fun ω ↦ by cases hω : ω i <;> simp [hω]

/-- **Proposition 3.4 (iv)** (`prop:dersplit`): swapping `(F₀, F₁)` in `multDeriv` conjugates
the value and swaps the `i`-th coordinate of `p`. -/
theorem multDeriv_swap_pair {A K : Type*} [Fintype A] [DecidableEq A] [AddCommGroup K] (i : A)
    (p : (A → Bool) → K) (F₀ F₁ : ({a : A // a ≠ i} → Bool) → K → ℂ) :
    multDeriv p (pairFnCube i F₁ F₀) =
      starRingEnd ℂ (multDeriv (swapCoordEquiv i p) (pairFnCube i F₀ F₁)) := by
  rw [multDeriv_split_coord i p (pairFnCube i F₁ F₀),
    multDeriv_split_coord i (swapCoordEquiv i p) (pairFnCube i F₀ F₁), map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  congr 1
  · exact congrArg (starRingEnd ℂ) (Finset.prod_congr rfl fun ω' _ ↦ by
      simp [swapCoordEquiv_faceIncl_false])
  · exact Finset.prod_congr rfl fun ω' _ ↦ by simp [swapCoordEquiv_faceIncl_true]

/-- Algebraic form of Proposition 3.4 (v) for any decomposition `(p_{0_i}, p_{1_i}) =
(r₀ + r_d, r₁ + r_d)`. -/
theorem multDeriv_pair_split_add {A G : Type*} [Fintype A] [DecidableEq A] [AddCommGroup G]
    (i : A) (p : (A → Bool) → G) (r₀ r₁ r_d : ({a : A // a ≠ i} → Bool) → G)
    (h₀ : faceRestrict i false p = r₀ + r_d) (h₁ : faceRestrict i true p = r₁ + r_d)
    (F₀ F₁ : ({a : A // a ≠ i} → Bool) → G → ℂ) :
    multDeriv p (pairFnCube i F₀ F₁) =
      multDeriv r₀ (shiftCube r_d F₀) * starRingEnd ℂ (multDeriv r₁ (shiftCube r_d F₁)) := by
  rw [multDeriv_split_coord i p (pairFnCube i F₀ F₁), multDeriv_apply, multDeriv_apply]
  congr 1
  · refine Finset.prod_congr rfl fun ω' _ ↦ ?_
    have hp0 : p (faceIncl i false ω') = r₀ ω' + r_d ω' := by
      simpa [faceRestrict_apply] using congrFun h₀ ω'
    simp [hp0]
  · refine congrArg (starRingEnd ℂ) (Finset.prod_congr rfl fun ω' _ ↦ ?_)
    have hp1 : p (faceIncl i true ω') = r₁ ω' + r_d ω' := by
      simpa [faceRestrict_apply] using congrFun h₁ ω'
    simp [hp1]

/-- **Proposition 3.4 (v)** (`prop:dersplit`): corner-defect splitting of `multDeriv` via
`higherDegreeCubeTripleEquiv`. -/
theorem multDeriv_split_triple {A G : Type*} [Fintype A] [DecidableEq A] [AddCommGroup G]
    (i : A) (l : ℤ) (p : higherDegreeCube A l G)
    (F₀ F₁ : ({a : A // a ≠ i} → Bool) → G → ℂ) :
    let t := higherDegreeCubeTripleEquiv i l p
    multDeriv p.1 (pairFnCube i F₀ F₁) =
      multDeriv t.1.1 (shiftCube t.2.2.1 F₀) *
        starRingEnd ℂ (multDeriv t.2.1.1 (shiftCube t.2.2.1 F₁)) := by
  intro t
  exact multDeriv_pair_split_add i p.1 t.1.1 t.2.1.1 t.2.2.1
    (funext (faceRestrict_false_eq_add_of_triple i l p))
    (funext (faceRestrict_true_eq_add_of_triple i l p)) F₀ F₁

end MultiplicativeDerivative

end Papers.arxiv_2508_08968
