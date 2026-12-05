module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Feng, Liang Feng Zhang, "On the
   Context-Hiding Property of Shamir-Based Homomorphic Secret Sharing", arXiv:2512.01604,
   https://arxiv.org/abs/2512.01604. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.Finite.Basic
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Product
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Definitions for Shamir-Based IT-HSS and Context Hiding

Core definitions and foundational properties for the formalization of
*On the Context-Hiding Property of Shamir-Based Homomorphic Secret Sharing*
by Shuai Feng and Liang Feng Zhang (`arXiv:2512.01604`, Sections 2–3).

## Main definitions

- `Papers.arxiv_2512_01604.ITHSS`: information-theoretic homomorphic secret sharing scheme
  (Definition 1, `main.tex:167-182`).
- `Papers.arxiv_2512_01604.ITHSS.IsCorrect`: correctness for degree-`≤ d` polynomials
  (Definition 2, `main.tex:187-192`).
- `Papers.arxiv_2512_01604.ITHSS.IsPrivate`: `t`-privacy against collusions of size `≤ t`
  (Definition 3, `main.tex:198-200`).
- `Papers.arxiv_2512_01604.shamirParams` and `Papers.arxiv_2512_01604.shamirITHSS`:
  Shamir-based IT-HSS scheme (Definition 4, `main.tex:215-229`), built on
  `Cslib.Crypto.Protocols.SecretSharing.Shamir`.
- `Papers.arxiv_2512_01604.ContextHidingAdversary`, `contextHidingExp`, `contextHidingAdv`,
  `IsPerfectlyContextHiding`, and `IsContextHidingFamily`: context-hiding experiment, advantage,
  perfect context hiding, and asymptotic context hiding (Definition 5,
  `main.tex:247-285`).

## Main results

- `shamirITHSS_dec_eq`: explicit Lagrange interpolation formula for Shamir decoding
  (`main.tex:226`).
- `shamirITHSS_isCorrect` and `shamirITHSS_isPrivate`: correctness for `d * t < m` and
  `t`-privacy of Shamir-based IT-HSS (`main.tex:231`).
- `contextHidingAdv_le_half_dist` and `isPerfectlyContextHiding_iff_outShareDist_eq`:
  exact statistical-distance characterization of context hiding.
- `isPerfectlyContextHiding_of_injOn`: Remark 1 (`main.tex:289-292`), showing that any function
  injective on its domain is perfectly context-hiding.
-/

public section

namespace Papers.arxiv_2512_01604

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped NNReal ENNReal Cslib.Probability.PMF

/-- An `n`-input `m`-server information-theoretic homomorphic secret sharing (IT-HSS) scheme
over a ring `F` with input share space `InShare` and output share space `OutShare`
(Definition 1, `main.tex:167-182`). -/
@[ext]
structure ITHSS (F InShare OutShare : Type*) [CommSemiring F] (n m : ℕ) where
  /-- Sharing algorithm `Share(x) → (s_j)_{j=1}^m`. -/
  share : (Fin n → F) → PMF (Fin m → InShare)
  /-- Evaluation algorithm `Eval(j, f, s_j) → y_j` executed locally by server `j`. -/
  eval : Fin m → MvPolynomial (Fin n) F → InShare → PMF OutShare
  /-- Decoding algorithm `Dec((y_j)_{j=1}^m) → y`. -/
  dec : (Fin m → OutShare) → F

/-- Joint distribution of all `m` server output shares produced on polynomial `f` and input `x`. -/
@[expose]
noncomputable def ITHSS.outShareDist {F InShare OutShare : Type*} [CommSemiring F]
    [Finite OutShare] {n m : ℕ} (scheme : ITHSS F InShare OutShare n m)
    (f : MvPolynomial (Fin n) F) (x : Fin n → F) : PMF (Fin m → OutShare) :=
  (scheme.share x).bind fun s ↦ Cslib.Probability.PMF.pi fun j ↦ scheme.eval j f (s j)

/-- Correctness of an IT-HSS scheme for `n`-variate polynomials of degree at most `d`
(Definition 2, `main.tex:187-192`). -/
@[expose]
def ITHSS.IsCorrect {F InShare OutShare : Type*} [CommSemiring F] {n m : ℕ}
    (scheme : ITHSS F InShare OutShare n m) (d : ℕ) : Prop :=
  ∀ (f : MvPolynomial (Fin n) F), f.totalDegree ≤ d →
    ∀ (x : Fin n → F) (s : Fin m → InShare), s ∈ (scheme.share x).support →
      ∀ (y : Fin m → OutShare), (∀ j, y j ∈ (scheme.eval j f (s j)).support) →
        scheme.dec y = MvPolynomial.eval x f

/-- `t`-privacy of an IT-HSS scheme: the restriction of `Share(x)` to any coalition `T` of size
at most `t` is identically distributed for any two distinct inputs `x₀ ≠ x₁`
(Definition 3, `main.tex:198-200`). -/
@[expose]
def ITHSS.IsPrivate {F InShare OutShare : Type*} [CommSemiring F] {n m : ℕ}
    (scheme : ITHSS F InShare OutShare n m) (t : ℕ) : Prop :=
  ∀ (T : Finset (Fin m)), T.card ≤ t →
    ∀ (x₀ x₁ : Fin n → F), x₀ ≠ x₁ →
      (scheme.share x₀).map (fun s (j : T) ↦ s j) =
        (scheme.share x₁).map (fun s (j : T) ↦ s j)

/-- Equivalent formulation of `t`-privacy without the redundant `x₀ ≠ x₁` side condition. -/
theorem ITHSS.isPrivate_iff_forall {F InShare OutShare : Type*} [CommSemiring F] {n m : ℕ}
    (scheme : ITHSS F InShare OutShare n m) (t : ℕ) :
    scheme.IsPrivate t ↔
      ∀ (T : Finset (Fin m)), T.card ≤ t →
        ∀ (x₀ x₁ : Fin n → F),
          (scheme.share x₀).map (fun s (j : T) ↦ s j) =
            (scheme.share x₁).map (fun s (j : T) ↦ s j) := by
  constructor
  · intro h T hT x₀ x₁
    by_cases hne : x₀ = x₁
    · subst hne
      rfl
    · exact h T hT x₀ x₁ hne
  · intro h T hT x₀ x₁ _
    exact h T hT x₀ x₁

private theorem pmf_pi_pure {ι : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, Finite (α i)] (g : ∀ i, α i) :
    Cslib.Probability.PMF.pi (fun i ↦ PMF.pure (g i)) = PMF.pure g := by
  classical
  ext y
  rw [Cslib.Probability.PMF.pi_apply, PMF.pure_apply]
  by_cases hy : y = g
  · subst hy
    simp
  · simp only [hy, ↓reduceIte]
    have hex : ∃ i, y i ≠ g i := by
      by_contra h
      push Not at h
      exact hy (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [PMF.pure_apply, hi])

/-- Canonical Shamir evaluation parameters over `ZMod p` using points `1, 2, …, m ∈ 𝔽_p^*`
whenever `t < m` and `m < p`. -/
@[expose]
def shamirParams (p m t : ℕ) [Fact p.Prime] (ht : t < m) (hm : m < p) :
    Shamir.Params (ZMod p) (Fin m) where
  threshold := t
  threshold_lt_card := by simpa using ht
  point := fun j ↦ ((j.1 + 1 : ℕ) : ZMod p)
  point_injective := by
    intro j k hjk
    have hj : j.1 + 1 < p := lt_of_le_of_lt (Nat.succ_le_of_lt j.2) hm
    have hk : k.1 + 1 < p := lt_of_le_of_lt (Nat.succ_le_of_lt k.2) hm
    have hval : (j.1 + 1) % p = (k.1 + 1) % p := by
      have h' := congrArg ZMod.val hjk
      rwa [ZMod.val_natCast, ZMod.val_natCast] at h'
    rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at hval
    exact Fin.ext (Nat.succ.inj hval)
  point_nonzero := by
    intro j h0
    have hj : j.1 + 1 < p := lt_of_le_of_lt (Nat.succ_le_of_lt j.2) hm
    have hval : (j.1 + 1) % p = 0 := by
      have h' := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_zero] at h'
      exact h'
    rw [Nat.mod_eq_of_lt hj] at hval
    omega

@[simp]
theorem shamirParams_threshold (p m t : ℕ) [Fact p.Prime] (ht : t < m) (hm : m < p) :
    (shamirParams p m t ht hm).threshold = t :=
  rfl

@[simp]
theorem shamirParams_point (p m t : ℕ) [Fact p.Prime] (ht : t < m) (hm : m < p) (j : Fin m) :
    (shamirParams p m t ht hm).point j = ((j.1 + 1 : ℕ) : ZMod p) :=
  rfl

/-- The `n`-input `m`-server `t`-private Shamir-based IT-HSS scheme (Definition 4,
`main.tex:215-229`) parameterized by any `Cslib` Shamir parameter tuple
`params : Shamir.Params F (Fin m)`. -/
@[expose]
noncomputable def shamirITHSS {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (n : ℕ) : ITHSS F (Fin n → F) F n m where
  share := fun x ↦
    (PMF.uniformOfFintype (Fin n → Shamir.Randomness params)).map
      fun r j i ↦ Shamir.share params (r i) (x i) j
  eval := fun _ f s ↦ PMF.pure (MvPolynomial.eval s f)
  dec := fun y ↦ Shamir.Polynomial.reconstruct params.point y

/-- Specialization of `shamirITHSS` to the prime field `𝔽_p = ZMod p` with evaluation points
`1, …, m ∈ 𝔽_p^*` (Definition 4, `main.tex:215-229`). -/
@[expose]
noncomputable def shamirITHSSZp (p n m t : ℕ) [Fact p.Prime] (ht : t < m) (hm : m < p) :
    ITHSS (ZMod p) (Fin n → ZMod p) (ZMod p) n m :=
  shamirITHSS (shamirParams p m t ht hm) n

/-- Equation relating `shamirITHSSZp` to `shamirITHSS` on `shamirParams`. -/
theorem shamirITHSSZp_eq (p n m t : ℕ) [Fact p.Prime] (ht : t < m) (hm : m < p) :
    shamirITHSSZp p n m t ht hm = shamirITHSS (shamirParams p m t ht hm) n :=
  rfl

/-- The output-share distribution of `shamirITHSS` pushes forward uniform Shamir randomness by
evaluating `f` at each server's share vector. -/
theorem shamirITHSS_outShareDist {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (n : ℕ) (f : MvPolynomial (Fin n) F) (x : Fin n → F) :
    (shamirITHSS params n).outShareDist f x =
      (PMF.uniformOfFintype (Fin n → Shamir.Randomness params)).map
        (fun r j ↦ MvPolynomial.eval (fun i ↦ Shamir.share params (r i) (x i) j) f) := by
  simp only [ITHSS.outShareDist, shamirITHSS, pmf_pi_pure, PMF.map, PMF.bind_bind,
    Function.comp_def, PMF.pure_bind]

/-- Explicit Lagrange interpolation formula for `shamirITHSS` decoding (`main.tex:226`):
`Dec((y_j)) = ∑ j, y_j * ∏_{k ≠ j} (x_k / (x_k - x_j))`. -/
theorem shamirITHSS_dec_eq {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (n : ℕ) (y : Fin m → F) :
    (shamirITHSS params n).dec y =
      ∑ j : Fin m, y j *
        ∏ k ∈ Finset.univ.erase j,
          params.point k / (params.point k - params.point j) := by
  change Shamir.Polynomial.reconstruct params.point y = _
  rw [Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Shamir.Polynomial.lagrangeWeightAtZero_eq_eval_basis]
  congr 1
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [div_eq_mul_inv, mul_comm]
  rw [← neg_sub (params.point k) (params.point j), inv_neg, mul_neg, neg_mul, neg_neg]

private theorem eval_aeval_polynomial {F : Type*} [CommSemiring F] {n : ℕ}
    (φ : Fin n → Polynomial F) (f : MvPolynomial (Fin n) F) (a : F) :
    (MvPolynomial.aeval φ f).eval a = MvPolynomial.eval (fun i ↦ (φ i).eval a) f := by
  have hcomp :
      (Polynomial.evalRingHom a).comp
          (MvPolynomial.aeval φ : MvPolynomial (Fin n) F →ₐ[F] Polynomial F).toRingHom =
        MvPolynomial.eval (fun i ↦ (φ i).eval a) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [Polynomial.evalRingHom]
    · intro i
      simp [Polynomial.evalRingHom]
  exact congrArg (fun g ↦ g f) hcomp

/-- Correctness of the Shamir-based IT-HSS scheme (`main.tex:231`): whenever `d * t < m`,
every `n`-variate polynomial of degree at most `d` is decoded accurately. -/
theorem shamirITHSS_isCorrect {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (n d : ℕ) (hdt : d * params.threshold < m) :
    (shamirITHSS params n).IsCorrect d := by
  intro f hf x s hs y hy
  rw [shamirITHSS, PMF.mem_support_map_iff] at hs
  obtain ⟨r, _, rfl⟩ := hs
  have hy_eq : y = fun j ↦ MvPolynomial.eval (fun i ↦ Shamir.share params (r i) (x i) j) f := by
    funext j
    have hj := hy j
    simp only [shamirITHSS, PMF.support_pure, Set.mem_singleton_iff] at hj
    exact hj
  subst hy_eq
  let φ : Fin n → Polynomial F := fun i ↦
    Shamir.Polynomial.sharingPolynomial (x i)
      (Shamir.Polynomial.tailPolynomial params.threshold (r i))
  let P : Polynomial F := MvPolynomial.aeval φ f
  have hφ_deg : ∀ i, (φ i).natDegree ≤ params.threshold := fun i ↦
    Shamir.Polynomial.natDegree_sharingPolynomial_le (x i)
      (Shamir.Polynomial.tailPolynomial params.threshold (r i))
      (Shamir.Polynomial.tailPolynomial_degree_lt params.threshold (r i))
  have hP_natDeg : P.natDegree ≤ d * params.threshold :=
    MvPolynomial.aeval_natDegree_le f hf φ hφ_deg
  have hP_deg : P.degree < Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (Nat.cast_lt.mpr (lt_of_le_of_lt hP_natDeg hdt))
  have hP_eval : ∀ j : Fin m,
      P.eval (params.point j) =
        MvPolynomial.eval (fun i ↦ Shamir.share params (r i) (x i) j) f := by
    intro j
    exact eval_aeval_polynomial φ f (params.point j)
  have hP_const : P.constantCoeff = MvPolynomial.eval x f := by
    rw [Polynomial.constantCoeff_apply, Polynomial.coeff_zero_eq_eval_zero,
      eval_aeval_polynomial]
    have hφ0 : (fun i ↦ (φ i).eval 0) = x := by
      funext i
      simp [φ, Shamir.Polynomial.sharingPolynomial_eval]
    rw [hφ0]
  change Shamir.Polynomial.reconstruct params.point _ = MvPolynomial.eval x f
  have hrec := Shamir.Polynomial.reconstruct_eq_constantCoeff_of_eval_eq
    (x := params.point) (p := P) params.point_injective hP_deg
  simpa [hP_eval, hP_const] using hrec

/-- `t`-privacy of the Shamir-based IT-HSS scheme (`main.tex:231`), proved directly via
`Cslib.Crypto.Protocols.SecretSharing.Shamir.uniformOfFintype_map_restrict_share_pi`. -/
theorem shamirITHSS_isPrivate {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (n : ℕ) :
    (shamirITHSS params n).IsPrivate params.threshold := by
  intro T hT x₀ x₁ _
  classical
  have h0 := Shamir.uniformOfFintype_map_restrict_share_pi params T hT x₀
  have h1 := Shamir.uniformOfFintype_map_restrict_share_pi params T hT x₁
  simpa [shamirITHSS, PMF.map_comp, Function.comp_def] using h0.trans h1.symm

/-- An adversary in the context-hiding experiment `Exp^{Ctx-Hid}_{A, IT-HSS}(f)`
(Section 3, `main.tex:247-266`). It chooses two distinct inputs `x₀, x₁ ∈ D` with
`f(x₀) = f(x₁)` and a (possibly randomized) distinguishing algorithm `guess`. -/
@[ext]
structure ContextHidingAdversary {F OutShare : Type*} [CommSemiring F] {n m : ℕ}
    (f : MvPolynomial (Fin n) F) (D : Set (Fin n → F)) where
  /-- First challenge input vector `x^{(0)} ∈ D`. -/
  x₀ : Fin n → F
  /-- Second challenge input vector `x^{(1)} ∈ D`. -/
  x₁ : Fin n → F
  /-- Proof that `x^{(0)} ∈ D`. -/
  hx₀ : x₀ ∈ D
  /-- Proof that `x^{(1)} ∈ D`. -/
  hx₁ : x₁ ∈ D
  /-- Proof that `x^{(0)} ≠ x^{(1)}`. -/
  hne : x₀ ≠ x₁
  /-- Proof that `f(x^{(0)}) = f(x^{(1)})`. -/
  heval : MvPolynomial.eval x₀ f = MvPolynomial.eval x₁ f
  /-- Guessing algorithm `A((y_j)_{j=1}^m) → b' ∈ {0, 1}`. -/
  guess : (Fin m → OutShare) → PMF Bool

/-- The context-hiding experiment `Exp^{Ctx-Hid}_{A, scheme}(f)` (`main.tex:247-264`), returning
`true` iff the adversary correctly guesses the challenger's uniformly chosen bit `b`. -/
@[expose]
noncomputable def contextHidingExp {F InShare OutShare : Type*} [CommSemiring F]
    [Finite OutShare] {n m : ℕ} (scheme : ITHSS F InShare OutShare n m)
    (f : MvPolynomial (Fin n) F) (D : Set (Fin n → F))
    (A : ContextHidingAdversary (OutShare := OutShare) (m := m) f D) : PMF Bool :=
  (PMF.uniformOfFintype Bool).bind fun b ↦
    (scheme.outShareDist f (if b then A.x₁ else A.x₀)).bind fun y ↦
      (A.guess y).map fun b' ↦ decide (b' = b)

/-- The context-hiding advantage `Adv^{Ctx-Hid}_{A, scheme}(f) = |Pr[Exp = 1] - 1/2|`
(Definition 5, `main.tex:269-277`). -/
@[expose]
noncomputable def contextHidingAdv {F InShare OutShare : Type*} [CommSemiring F]
    [Finite OutShare] {n m : ℕ} (scheme : ITHSS F InShare OutShare n m)
    (f : MvPolynomial (Fin n) F) (D : Set (Fin n → F))
    (A : ContextHidingAdversary (OutShare := OutShare) (m := m) f D) : ℝ≥0 :=
  ⟨|((contextHidingExp scheme f D A) true).toReal - 1 / 2|, abs_nonneg _⟩

/-- Perfect context hiding for an individual function `(f, D)` (Definition 5, `main.tex:283-284`):
every adversary has zero advantage. -/
@[expose]
def IsPerfectlyContextHiding {F InShare OutShare : Type*} [CommSemiring F]
    [Finite OutShare] {n m : ℕ} (scheme : ITHSS F InShare OutShare n m)
    (f : MvPolynomial (Fin n) F) (D : Set (Fin n → F)) : Prop :=
  ∀ A : ContextHidingAdversary (OutShare := OutShare) (m := m) f D,
    contextHidingAdv scheme f D A = 0

/-- Asymptotic context hiding for a security-parameter-indexed family of IT-HSS schemes and
functions `(f_λ, D_λ)` (Definition 5, `main.tex:270-282`): every adversary
family has advantage negligible in `λ`. -/
@[expose]
def IsContextHidingFamily
    {F InShare OutShare : ℕ → Type*} [∀ lam, CommSemiring (F lam)]
    [∀ lam, Finite (OutShare lam)] {n m : ℕ → ℕ}
    (scheme : ∀ lam, ITHSS (F lam) (InShare lam) (OutShare lam) (n lam) (m lam))
    (f : ∀ lam, MvPolynomial (Fin (n lam)) (F lam))
    (D : ∀ lam, Set (Fin (n lam) → F lam)) : Prop :=
  ∀ A : ∀ lam, ContextHidingAdversary (OutShare := OutShare lam) (m := m lam) (f lam) (D lam),
    Cslib.Crypto.Negligible fun lam ↦ contextHidingAdv (scheme lam) (f lam) (D lam) (A lam)

/-- Coercion of `contextHidingAdv` to `ℝ`. -/
theorem contextHidingAdv_coe {F InShare OutShare : Type*} [CommSemiring F]
    [Finite OutShare] {n m : ℕ} (scheme : ITHSS F InShare OutShare n m)
    (f : MvPolynomial (Fin n) F) (D : Set (Fin n → F))
    (A : ContextHidingAdversary (OutShare := OutShare) (m := m) f D) :
    ((contextHidingAdv scheme f D A : ℝ≥0) : ℝ) =
      |((contextHidingExp scheme f D A) true).toReal - 1 / 2| :=
  rfl

/-- Exact conditional-probability expansion of `Pr[Exp^{Ctx-Hid} = 1]` (`main.tex:393`):
`Pr[b' = b] = (1/2) * Pr[b' = 0 | b = 0] + (1/2) * Pr[b' = 1 | b = 1]`. -/
theorem contextHidingExp_true_toReal {F InShare OutShare : Type*} [CommSemiring F]
    [Finite OutShare] {n m : ℕ} (scheme : ITHSS F InShare OutShare n m)
    (f : MvPolynomial (Fin n) F) (D : Set (Fin n → F))
    (A : ContextHidingAdversary (OutShare := OutShare) (m := m) f D) :
    ((contextHidingExp scheme f D A) true).toReal =
      (1 / 2 : ℝ) * (((scheme.outShareDist f A.x₀).bind A.guess) false).toReal +
        (1 / 2 : ℝ) * (((scheme.outShareDist f A.x₁).bind A.guess) true).toReal := by
  have hfalse :
      ((scheme.outShareDist f A.x₀).bind fun y ↦ (A.guess y).map fun b' ↦ decide (b' = false))
          true =
        ((scheme.outShareDist f A.x₀).bind A.guess) false := by
    simp only [PMF.bind_apply, PMF.map_apply]
    refine tsum_congr fun y ↦ ?_
    congr 1
    rw [tsum_bool]
    simp
  have htrue :
      ((scheme.outShareDist f A.x₁).bind fun y ↦ (A.guess y).map fun b' ↦ decide (b' = true))
          true =
        ((scheme.outShareDist f A.x₁).bind A.guess) true := by
    simp only [PMF.bind_apply, PMF.map_apply]
    refine tsum_congr fun y ↦ ?_
    congr 1
    rw [tsum_bool]
    simp
  have h1 :
      contextHidingExp scheme f D A true =
        (2 : ℝ≥0∞)⁻¹ * (((scheme.outShareDist f A.x₀).bind A.guess) false) +
          (2 : ℝ≥0∞)⁻¹ * (((scheme.outShareDist f A.x₁).bind A.guess) true) := by
    rw [contextHidingExp, PMF.bind_apply, tsum_bool]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ↓reduceIte, Bool.false_eq_true]
    rw [hfalse, htrue, add_comm]
  rw [h1, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  norm_num

/-- Equivalent form of the advantage in terms of the difference of accepting probabilities on
`x₁` versus `x₀`: `Adv = |Pr[b' = 1 | b = 1] - Pr[b' = 1 | b = 0]| / 2`. -/
theorem contextHidingAdv_coe_eq_half_abs_sub {F InShare OutShare : Type*} [CommSemiring F]
    [Finite OutShare] {n m : ℕ} (scheme : ITHSS F InShare OutShare n m)
    (f : MvPolynomial (Fin n) F) (D : Set (Fin n → F))
    (A : ContextHidingAdversary (OutShare := OutShare) (m := m) f D) :
    ((contextHidingAdv scheme f D A : ℝ≥0) : ℝ) =
      |(((scheme.outShareDist f A.x₁).bind A.guess) true).toReal -
        (((scheme.outShareDist f A.x₀).bind A.guess) true).toReal| / 2 := by
  rw [contextHidingAdv_coe, contextHidingExp_true_toReal,
    Cslib.Probability.PMF.toReal_false_eq_one_sub]
  have hlin :
      (1 / 2 : ℝ) * (1 - (((scheme.outShareDist f A.x₀).bind A.guess) true).toReal) +
          (1 / 2 : ℝ) * (((scheme.outShareDist f A.x₁).bind A.guess) true).toReal -
        1 / 2 =
      ((((scheme.outShareDist f A.x₁).bind A.guess) true).toReal -
        (((scheme.outShareDist f A.x₀).bind A.guess) true).toReal) / 2 := by
    ring
  rw [hlin, abs_div]
  norm_num

/-- Any adversary's context-hiding advantage is at most half the statistical distance between the
output-share distributions for `x₀` and `x₁`. -/
theorem contextHidingAdv_le_half_dist {F InShare OutShare : Type*} [CommSemiring F]
    [Fintype OutShare] {n m : ℕ} (scheme : ITHSS F InShare OutShare n m)
    (f : MvPolynomial (Fin n) F) (D : Set (Fin n → F))
    (A : ContextHidingAdversary (OutShare := OutShare) (m := m) f D) :
    ((contextHidingAdv scheme f D A : ℝ≥0) : ℝ) ≤
      dist (scheme.outShareDist f A.x₁) (scheme.outShareDist f A.x₀) / 2 := by
  rw [contextHidingAdv_coe_eq_half_abs_sub]
  have hle := Cslib.Probability.PMF.abs_bind_apply_toReal_sub_le_dist
    (scheme.outShareDist f A.x₁) (scheme.outShareDist f A.x₀) A.guess true
  linarith

/-- Identical output-share distributions for `x₀` and `x₁` force adversary advantage `0`. -/
theorem contextHidingAdv_eq_zero_of_outShareDist_eq {F InShare OutShare : Type*}
    [CommSemiring F] [Finite OutShare] {n m : ℕ} (scheme : ITHSS F InShare OutShare n m)
    (f : MvPolynomial (Fin n) F) (D : Set (Fin n → F))
    (A : ContextHidingAdversary (OutShare := OutShare) (m := m) f D)
    (hdist : scheme.outShareDist f A.x₀ = scheme.outShareDist f A.x₁) :
    contextHidingAdv scheme f D A = 0 := by
  apply NNReal.coe_injective
  rw [contextHidingAdv_coe_eq_half_abs_sub, hdist]
  simp

/-- A finite-output IT-HSS scheme is perfectly context-hiding for `(f, D)` if and only if
every pair of distinct inputs in `D` with the same output induces identically distributed
output shares. -/
theorem isPerfectlyContextHiding_iff_outShareDist_eq {F InShare OutShare : Type*}
    [CommSemiring F] [Finite OutShare] {n m : ℕ} (scheme : ITHSS F InShare OutShare n m)
    (f : MvPolynomial (Fin n) F) (D : Set (Fin n → F)) :
    IsPerfectlyContextHiding scheme f D ↔
      ∀ x₀ ∈ D, ∀ x₁ ∈ D, x₀ ≠ x₁ →
        MvPolynomial.eval x₀ f = MvPolynomial.eval x₁ f →
          scheme.outShareDist f x₀ = scheme.outShareDist f x₁ := by
  classical
  constructor
  · intro hperf x₀ hx₀ x₁ hx₁ hne heval
    ext y
    let A : ContextHidingAdversary (OutShare := OutShare) (m := m) f D :=
      { x₀ := x₀
        x₁ := x₁
        hx₀ := hx₀
        hx₁ := hx₁
        hne := hne
        heval := heval
        guess := fun y' ↦ PMF.pure (decide (y' = y)) }
    have hadv : ((contextHidingAdv scheme f D A : ℝ≥0) : ℝ) = 0 := by
      simpa using congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) (hperf A)
    rw [contextHidingAdv_coe_eq_half_abs_sub] at hadv
    have hbind : ∀ x, ((scheme.outShareDist f x).bind A.guess) true =
        scheme.outShareDist f x y := by
      intro x
      simp only [A, PMF.bind_apply, PMF.pure_apply]
      rw [tsum_eq_single y]
      · simp
      · intro y' hy'
        simp [hy']
    rw [hbind x₁, hbind x₀] at hadv
    have hreal : (scheme.outShareDist f x₁ y).toReal = (scheme.outShareDist f x₀ y).toReal := by
      have h0 : |(scheme.outShareDist f x₁ y).toReal - (scheme.outShareDist f x₀ y).toReal| = 0 :=
        by linarith
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)
    exact ((ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)).mp hreal).symm
  · intro h A
    exact contextHidingAdv_eq_zero_of_outShareDist_eq scheme f D A
      (h A.x₀ A.hx₀ A.x₁ A.hx₁ A.hne A.heval)

/-- A family of IT-HSS schemes that is perfectly context-hiding at every security parameter is
asymptotically context-hiding. -/
theorem isContextHidingFamily_of_perfect
    {F InShare OutShare : ℕ → Type*} [∀ lam, CommSemiring (F lam)]
    [∀ lam, Finite (OutShare lam)] {n m : ℕ → ℕ}
    (scheme : ∀ lam, ITHSS (F lam) (InShare lam) (OutShare lam) (n lam) (m lam))
    (f : ∀ lam, MvPolynomial (Fin (n lam)) (F lam))
    (D : ∀ lam, Set (Fin (n lam) → F lam))
    (hperf : ∀ lam, IsPerfectlyContextHiding (scheme lam) (f lam) (D lam)) :
    IsContextHidingFamily scheme f D := by
  intro A
  have hzero : (fun lam ↦ contextHidingAdv (scheme lam) (f lam) (D lam) (A lam)) = fun _ ↦ 0 := by
    funext lam
    exact hperf lam (A lam)
  rw [hzero]
  exact Cslib.Crypto.negligible_zero

/-- Transport of context-hiding advantage along a post-processing map `ψ` relating the
output-share distributions and adversary guessers of two instances. -/
theorem contextHidingAdv_eq_of_outShareDist_map
    {F InShare OutShare₁ OutShare₂ : Type*} [CommSemiring F]
    [Finite OutShare₁] [Finite OutShare₂] {n m : ℕ}
    (scheme₁ : ITHSS F InShare OutShare₁ n m) (scheme₂ : ITHSS F InShare OutShare₂ n m)
    (f₁ f₂ : MvPolynomial (Fin n) F) (D₁ D₂ : Set (Fin n → F))
    (A₁ : ContextHidingAdversary (OutShare := OutShare₁) (m := m) f₁ D₁)
    (A₂ : ContextHidingAdversary (OutShare := OutShare₂) (m := m) f₂ D₂)
    (ψ : (Fin m → OutShare₂) → (Fin m → OutShare₁))
    (h0 : scheme₁.outShareDist f₁ A₁.x₀ = (scheme₂.outShareDist f₂ A₂.x₀).map ψ)
    (h1 : scheme₁.outShareDist f₁ A₁.x₁ = (scheme₂.outShareDist f₂ A₂.x₁).map ψ)
    (hguess : ∀ y, A₂.guess y = A₁.guess (ψ y)) :
    contextHidingAdv scheme₁ f₁ D₁ A₁ = contextHidingAdv scheme₂ f₂ D₂ A₂ := by
  have hexp : contextHidingExp scheme₁ f₁ D₁ A₁ = contextHidingExp scheme₂ f₂ D₂ A₂ := by
    simp only [contextHidingExp]
    congr 1
    funext b
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, h0, PMF.bind_map, Function.comp_def, hguess]
    · simp only [↓reduceIte, h1, PMF.bind_map, Function.comp_def, hguess]
  apply NNReal.coe_injective
  rw [contextHidingAdv_coe, contextHidingAdv_coe, hexp]

/-- **Remark 1** (`main.tex:289-292`): any function that is injective (in particular bijective)
on its domain `D` is perfectly context-hiding under every IT-HSS scheme. -/
theorem isPerfectlyContextHiding_of_injOn {F InShare OutShare : Type*} [CommSemiring F]
    [Finite OutShare] {n m : ℕ} (scheme : ITHSS F InShare OutShare n m)
    (f : MvPolynomial (Fin n) F) (D : Set (Fin n → F))
    (hinj : Set.InjOn (fun x ↦ MvPolynomial.eval x f) D) :
    IsPerfectlyContextHiding scheme f D := by
  intro A
  exact absurd (hinj A.hx₀ A.hx₁ A.heval) A.hne

end Papers.arxiv_2512_01604
