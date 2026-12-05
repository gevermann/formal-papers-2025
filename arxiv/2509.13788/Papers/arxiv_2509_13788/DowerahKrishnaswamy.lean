module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Giuseppe Grimaldi, "Homomorphic
   encryption schemes based on coding theory and polynomials", arXiv:2509.13788,
   https://arxiv.org/abs/2509.13788. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2509_13788.Preliminaries
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.RingTheory.MvPolynomial.Finrank

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.ZMod.Basic

/-!
# Dowerah–Krishnaswamy's Multivariate-Polynomial Somewhat Homomorphic Encryption Scheme

Formalizes Section 4.2 of Giovanni Giuseppe Grimaldi,
*"Homomorphic encryption schemes based on coding theory and polynomials"* (`arXiv:2509.13788`,
`main.tex`, lines 556–625):

## Main definitions

* `Papers.arxiv_2509_13788.centeredMod`, `Papers.arxiv_2509_13788.roundInt`: centered modular
  representative in `(-q/2, q/2]` and nearest-integer rounding `⌈a⌋ = ⌊a + 1/2⌋` (also reused in
  Sections 4.3–4.4, `main.tex:630`).
* `Papers.arxiv_2509_13788.DKMonomialIdx`, `Papers.arxiv_2509_13788.dkEvalMatrix`,
  `Papers.arxiv_2509_13788.dkIdealEvalSubspace`: monomial evaluation matrix `G ∈ F^{n × N}` and
  ideal evaluation subspace `V_{I_{≤ r}} ≤ F^n` (`main.tex:559–583`).
* `Papers.arxiv_2509_13788.dkEncrypt`, `Papers.arxiv_2509_13788.dkDecryptRound`,
  `Papers.arxiv_2509_13788.dkDecryptFloor`: encryption `c = (m · p) · 1 + G · f + e (mod q)`,
  nearest-integer decryption, and literal floor decryption (`main.tex:595–607`).

## Main results

* `Papers.arxiv_2509_13788.finrank_dkPolySpace_eq_choose`:
  `dim_q F_q[x₁, …, x_ℓ]_{≤ r} = choose (ℓ + r) ℓ` (`main.tex:561`).
* `Papers.arxiv_2509_13788.dkEvalMatrix_mulVec_eq_eval`:
  `(G *ᵥ f)_i = f(z_i)` (`main.tex:600`).
* `Papers.arxiv_2509_13788.dk_dotProduct_encrypt`,
  `Papers.arxiv_2509_13788.dk_decrypt_round_encrypt`,
  `Papers.arxiv_2509_13788.dk_decrypt_floor_encrypt_of_nonneg`,
  `Papers.arxiv_2509_13788.dk_evalAdd_correct`,
  `Papers.arxiv_2509_13788.dk_hadamard_expansion`.
* Counterexamples for `main.tex:605` (floor vs. nearest integer under negative noise) and
  `main.tex:620` (swapped noise indices `m₁ e₁ + m₂ e₂` vs. `m₁ e₂ + m₂ e₁`):
  `Papers.arxiv_2509_13788.dk_decrypt_floor_counterexample`,
  `Papers.arxiv_2509_13788.dk_mult_noise_index_swap_counterexample`,
  `Papers.arxiv_2509_13788.dowerahKrishnaswamy_nonvacuity_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13788

open Finset Matrix MvPolynomial TauCeti

/-! ### Centered Modular Reduction and Nearest-Integer Rounding (`main.tex:605, 630`) -/

section RoundingHelpers

/-- Centered modular representative of `a : ℤ` modulo `q : ℤ`, lying in `(-q/2, q/2]` whenever
`0 < q`. -/
def centeredMod (q a : ℤ) : ℤ :=
  let r := a % q
  if 2 * r ≤ q then r else r - q

/-- `centeredMod q a ≡ a [ZMOD q]`. -/
theorem centeredMod_modEq (q a : ℤ) : centeredMod q a ≡ a [ZMOD q] := by
  unfold centeredMod
  dsimp only
  split_ifs
  · exact Int.mod_modEq a q
  · have h1 : a % q - q ≡ a % q [ZMOD q] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨1, ?_⟩
      ring
    exact h1.trans (Int.mod_modEq a q)

/-- Casting `centeredMod q a` to `ZMod q` equals `(a : ZMod q)`. -/
theorem centeredMod_intCast_zmod (q : ℕ) (a : ℤ) :
    (centeredMod (q : ℤ) a : ZMod q) = (a : ZMod q) := by
  exact (ZMod.intCast_eq_intCast_iff _ _ q).mpr (centeredMod_modEq (q : ℤ) a)

/-- `centeredMod q a` depends only on `a mod q`. -/
theorem centeredMod_eq_of_modEq {q a b : ℤ} (h : a ≡ b [ZMOD q]) :
    centeredMod q a = centeredMod q b := by
  unfold centeredMod
  have hmod : a % q = b % q := h
  simp only [hmod]

/-- If `0 < q` and `-q < 2 * a ≤ q`, then `centeredMod q a = a`. -/
theorem centeredMod_eq_self {q a : ℤ} (hq : 0 < q) (hlo : -q < 2 * a) (hhi : 2 * a ≤ q) :
    centeredMod q a = a := by
  unfold centeredMod
  dsimp only
  by_cases ha : 0 ≤ a
  · have hlt : a < q := by omega
    rw [Int.emod_eq_of_lt ha hlt]
    simp [hhi]
  · have ha_neg : a < 0 := Int.lt_of_not_ge ha
    have hadd_pos : 0 ≤ a + q := by omega
    have hadd_lt : a + q < q := by omega
    have hmod : a % q = a + q := by
      rw [← Int.add_emod_right a q, Int.emod_eq_of_lt hadd_pos hadd_lt]
    rw [hmod]
    have hnot : ¬ 2 * (a + q) ≤ q := by omega
    simp [hnot]

/-- Nearest integer `⌈x⌋ = ⌊x + 1/2⌋` (`main.tex:630`, tie-breaking upward). -/
def roundInt (x : ℝ) : ℤ :=
  ⌊x + (1 : ℝ) / 2⌋

/-- Rounding approximation bound: `|(roundInt x : ℝ) - x| ≤ 1 / 2`. -/
theorem abs_roundInt_sub_le (x : ℝ) : |((roundInt x : ℤ) : ℝ) - x| ≤ (1 : ℝ) / 2 := by
  unfold roundInt
  have hle : (⌊x + (1 : ℝ) / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le _
  have hlt : x + (1 : ℝ) / 2 - 1 < (⌊x + (1 : ℝ) / 2⌋ : ℝ) := Int.sub_one_lt_floor _
  rw [abs_le]
  constructor <;> linarith

/-- Rounding recovers `m : ℤ` whenever `-1/2 ≤ δ < 1/2`. -/
theorem roundInt_intCast_add {m : ℤ} {δ : ℝ} (hlo : -((1 : ℝ) / 2) ≤ δ) (hhi : δ < (1 : ℝ) / 2) :
    roundInt ((m : ℝ) + δ) = m := by
  unfold roundInt
  rw [Int.floor_eq_iff]
  constructor <;> linarith

/-- Exact integer quotient recovery by nearest-integer rounding: for `0 < S` and `2 * |e| < S`,
`roundInt ((m * S + e) / S) = m`. -/
theorem roundInt_div_eq {m S e : ℤ} (hS : 0 < S) (he : 2 * |e| < S) :
    roundInt (((m * S + e : ℤ) : ℝ) / (S : ℝ)) = m := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hS_ne : (S : ℝ) ≠ 0 := hSpos.ne'
  have hsplit : ((m * S + e : ℤ) : ℝ) / (S : ℝ) = (m : ℝ) + (e : ℝ) / (S : ℝ) := by
    push_cast
    field_simp [hS_ne]
  rw [hsplit]
  have he_real : 2 * |(e : ℝ)| < (S : ℝ) := by
    have : (2 * |e| : ℤ) < S := he
    exact_mod_cast this
  have hlo : -((1 : ℝ) / 2) ≤ (e : ℝ) / (S : ℝ) := by
    rw [le_div_iff₀ hSpos]
    have h1 : -(e : ℝ) ≤ |(e : ℝ)| := neg_le_abs _
    linarith
  have hhi : (e : ℝ) / (S : ℝ) < (1 : ℝ) / 2 := by
    rw [div_lt_iff₀ hSpos]
    have h1 : (e : ℝ) ≤ |(e : ℝ)| := le_abs_self _
    linarith
  exact roundInt_intCast_add hlo hhi

/-- Floor quotient recovery under nonnegative noise: for `0 < S` and `0 ≤ e < S`,
`⌊(m * S + e) / S⌋ = m`. -/
theorem floor_div_eq_of_nonneg {m S e : ℤ} (hS : 0 < S) (he0 : 0 ≤ e) (heS : e < S) :
    ⌊(((m * S + e : ℤ) : ℝ) / (S : ℝ))⌋ = m := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hS_ne : (S : ℝ) ≠ 0 := hSpos.ne'
  have hsplit : ((m * S + e : ℤ) : ℝ) / (S : ℝ) = (m : ℝ) + (e : ℝ) / (S : ℝ) := by
    push_cast
    field_simp [hS_ne]
  rw [hsplit, Int.floor_eq_iff]
  have he0' : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he0
  have heS' : (e : ℝ) < (S : ℝ) := by exact_mod_cast heS
  constructor
  · have : (0 : ℝ) ≤ (e : ℝ) / (S : ℝ) := div_nonneg he0' hSpos.le
    linarith
  · have : (e : ℝ) / (S : ℝ) < 1 := (div_lt_one hSpos).mpr heS'
    linarith

end RoundingHelpers

/-! ### Multivariate Polynomial Evaluation Space and Ideal Matrix (`main.tex:559–600`) -/

section MultivariateEval

/-- Finite set of monomial exponent vectors of total degree `≤ r` in `ℓ` variables
(`main.tex:561`). -/
def dkMonomialFinset (ℓ r : ℕ) : Finset (Fin ℓ →₀ ℕ) :=
  (Finset.range (r + 1)).biUnion fun d ↦ (Finset.univ : Finset (Fin ℓ)).finsuppAntidiag d

/-- Membership in `dkMonomialFinset ℓ r` is equivalent to `s.degree ≤ r`. -/
theorem mem_dkMonomialFinset_iff {ℓ r : ℕ} {s : Fin ℓ →₀ ℕ} :
    s ∈ dkMonomialFinset ℓ r ↔ s.degree ≤ r := by
  simp only [dkMonomialFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag,
    Finset.subset_univ, and_true, Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨d, hd, hEq⟩
    have hsum : (∑ i : Fin ℓ, s i) = d := hEq
    omega
  · intro h
    exact ⟨∑ i : Fin ℓ, s i, Nat.lt_succ_of_le h, rfl⟩

/-- Monomial index type of degree `≤ r` in `ℓ` variables (`main.tex:561`). -/
public abbrev DKMonomialIdx (ℓ r : ℕ) : Type :=
  dkMonomialFinset ℓ r

/-- Dimension of `F[x₁, …, x_ℓ]_{≤ r}` equals `choose (ℓ + r) ℓ` (`main.tex:561`). -/
theorem finrank_dkPolySpace_eq_choose (F : Type*) [Field F] (ℓ r : ℕ) :
    Module.finrank F (MvPolynomial.restrictTotalDegree (Fin ℓ) F r) = (ℓ + r).choose ℓ := by
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin, Nat.add_comm]

/-- Monomial evaluation matrix `G ∈ F^{n × N}` whose `i`-th row evaluates every monomial of total
degree `≤ r` at point `z_i ∈ F^ℓ` (`main.tex:575–576`). -/
def dkEvalMatrix {F : Type*} [CommSemiring F] {ℓ r n : ℕ}
    (z : Fin n → Fin ℓ → F) : Matrix (Fin n) (DKMonomialIdx ℓ r) F :=
  Matrix.of fun i s ↦ MvPolynomial.eval (z i) (MvPolynomial.monomial s.1 1)

/-- Matrix-vector product `G · f` coincides with the evaluation vector `(f(z₁), …, f(zₙ))`
(`main.tex:600`). -/
theorem dkEvalMatrix_mulVec_eq_eval {F : Type*} [Field F] {ℓ r n : ℕ}
    (z : Fin n → Fin ℓ → F) (f : MvPolynomial.restrictTotalDegree (Fin ℓ) F r) (i : Fin n) :
    (dkEvalMatrix (r := r) z *ᵥ fun s : DKMonomialIdx ℓ r ↦ f.1.coeff s.1) i =
      MvPolynomial.eval (z i) f.1 := by
  have hsub : f.1.support ⊆ dkMonomialFinset ℓ r := by
    intro s hs
    rw [mem_dkMonomialFinset_iff]
    have hdeg : f.1.totalDegree ≤ r := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp f.2
    have hle : (s.sum fun _ e ↦ e) ≤ f.1.totalDegree :=
      Finset.le_sup (f := fun s : Fin ℓ →₀ ℕ ↦ s.sum fun _ e ↦ e) hs
    have hdeg_s : s.degree = s.sum fun _ e ↦ e := by
      rw [Finsupp.degree_eq_sum, Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl)]
    rw [hdeg_s]
    exact hle.trans hdeg
  have hf_eq : f.1 = ∑ s ∈ dkMonomialFinset ℓ r, MvPolynomial.monomial s (f.1.coeff s) := by
    conv_lhs => rw [f.1.as_sum]
    refine Finset.sum_subset hsub fun s _ hs ↦ ?_
    rw [MvPolynomial.notMem_support_iff.mp hs, map_zero]
  conv_rhs => rw [hf_eq]
  rw [map_sum]
  simp only [Matrix.mulVec, dotProduct, dkEvalMatrix, Matrix.of_apply, Finset.univ_eq_attach]
  rw [← Finset.sum_attach (dkMonomialFinset ℓ r)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [MvPolynomial.eval_monomial, one_mul, mul_comm]

/-- The ideal evaluation subspace `V_{I_{≤ r}} ≤ F^n` obtained by evaluating all polynomials in
`I_{≤ r} = {f ∈ I | deg(f) ≤ r}` at `(z₁, …, zₙ)` (`main.tex:565, 578`). -/
def dkIdealEvalSubspace {F : Type*} [Field F] {ℓ n : ℕ}
    (I : Ideal (MvPolynomial (Fin ℓ) F)) (r : ℕ) (z : Fin n → Fin ℓ → F) :
    LinearCode F (Fin n) :=
  Submodule.span F {v : Fin n → F | ∃ f ∈ I, f.totalDegree ≤ r ∧
    v = fun i ↦ MvPolynomial.eval (z i) f}

/-- Every polynomial `f ∈ I` of degree `≤ r` evaluates into `V_{I_{≤ r}}`. -/
theorem eval_mem_dkIdealEvalSubspace {F : Type*} [Field F] {ℓ n : ℕ}
    {I : Ideal (MvPolynomial (Fin ℓ) F)} {r : ℕ} (z : Fin n → Fin ℓ → F)
    {f : MvPolynomial (Fin ℓ) F} (hfI : f ∈ I) (hfdeg : f.totalDegree ≤ r) :
    (fun i ↦ MvPolynomial.eval (z i) f) ∈ dkIdealEvalSubspace I r z :=
  Submodule.subset_span ⟨f, hfI, hfdeg, rfl⟩

end MultivariateEval

/-! ### Encryption, Decryption, and Homomorphic Evaluation (`main.tex:587–622`) -/

section DowerahKrishnaswamyScheme

/-- Dowerah–Krishnaswamy ciphertext encryption over `ZMod q` (`main.tex:598`):
`c = (m · p) · 1 + (f(z₁), …, f(zₙ)) + e (mod q)`. -/
def dkEncrypt {q ℓ n : ℕ} [Fact (Nat.Prime q)]
    (z : Fin n → Fin ℓ → ZMod q) (p : ℕ) (m : ℤ)
    (f : MvPolynomial (Fin ℓ) (ZMod q)) (e : Fin n → ZMod q) : Fin n → ZMod q :=
  (fun _ ↦ ((m * (p : ℤ) : ℤ) : ZMod q)) + (fun i ↦ MvPolynomial.eval (z i) f) + e

/-- Repaired nearest-integer decryption using centered modular reduction modulo `q` (`main.tex:605`,
repaired from floor to nearest integer to accommodate signed noise). -/
def dkDecryptRound {q n : ℕ} (σp : ℤ) (s c : Fin n → ZMod q) : ℤ :=
  roundInt ((centeredMod (q : ℤ) ((s ⬝ᵥ c).val : ℤ) : ℝ) / (σp : ℝ)) % 2

/-- Literal floor decryption as printed in `main.tex:605`:
`⌊((⟨s, c⟩ mod q) / (σ_s · p))⌋ mod 2`. -/
def dkDecryptFloor {q n : ℕ} (σp : ℤ) (s c : Fin n → ZMod q) : ℤ :=
  ⌊(((s ⬝ᵥ c).val : ℤ) : ℝ) / (σp : ℝ)⌋ % 2

/-- Exact inner-product invariant (`main.tex:598–607`): when `s ∈ (V_{I_{≤ r}})^⊥`, `f ∈ I_{≤ r}`,
and `e` vanishes on the first `α` coordinates,
`⟨s, c⟩ = (m · p) · (∑ s_i) + ∑_{i ≥ α} s_i e_i` in `ZMod q`. -/
theorem dk_dotProduct_encrypt {q ℓ r α n : ℕ} [Fact (Nat.Prime q)]
    {I : Ideal (MvPolynomial (Fin ℓ) (ZMod q))}
    (z : Fin n → Fin ℓ → ZMod q) {s : Fin n → ZMod q}
    (hs : s ∈ (dkIdealEvalSubspace I r z).euclideanDual)
    (p : ℕ) (m : ℤ) {f : MvPolynomial (Fin ℓ) (ZMod q)}
    (hfI : f ∈ I) (hfdeg : f.totalDegree ≤ r)
    {e : Fin n → ZMod q} (he : ∀ i : Fin n, i.1 < α → e i = 0) :
    s ⬝ᵥ dkEncrypt z p m f e =
      ((m * (p : ℤ) : ℤ) : ZMod q) * (∑ i : Fin n, s i) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ α ≤ i.1), s i * e i := by
  have hfv : (fun i ↦ MvPolynomial.eval (z i) f) ∈ dkIdealEvalSubspace I r z :=
    eval_mem_dkIdealEvalSubspace z hfI hfdeg
  have horth : s ⬝ᵥ (fun i ↦ MvPolynomial.eval (z i) f) = 0 :=
    (Submodule.mem_euclideanDual'.mp hs) _ hfv
  have he_sum : s ⬝ᵥ e =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ α ≤ i.1), s i * e i := by
    unfold dotProduct
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
    rw [he i hi, mul_zero]
  unfold dkEncrypt
  rw [dotProduct_add, dotProduct_add, horth, add_zero, he_sum]
  congr 1
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Nearest-integer decryption correctness (`main.tex:603–607`, repaired for signed noise):
if `s ∈ (V_{I_{≤ r}})^⊥`, `σ_s · p > 0`, integer noise lift `eTot` satisfies
`(eTot : ZMod q) = ∑_{i ≥ α} s_i e_i`, `2 * |eTot| < σ_s · p`, and `-q < 2 * (m · σp + eTot) ≤ q`,
then `dkDecryptRound σp s (dkEncrypt z p m f e) = m % 2`. -/
theorem dk_decrypt_round_encrypt {q ℓ r α n : ℕ} [Fact (Nat.Prime q)]
    {I : Ideal (MvPolynomial (Fin ℓ) (ZMod q))}
    (z : Fin n → Fin ℓ → ZMod q) {s : Fin n → ZMod q}
    (hs : s ∈ (dkIdealEvalSubspace I r z).euclideanDual)
    {p : ℕ} {σs eTot : ℤ} (hσs : (σs : ZMod q) = ∑ i : Fin n, s i)
    (hσp_pos : 0 < σs * (p : ℤ))
    {m : ℤ} {f : MvPolynomial (Fin ℓ) (ZMod q)}
    (hfI : f ∈ I) (hfdeg : f.totalDegree ≤ r)
    {e : Fin n → ZMod q} (he : ∀ i : Fin n, i.1 < α → e i = 0)
    (heTot : (eTot : ZMod q) = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ α ≤ i.1), s i * e i)
    (hnoise : 2 * |eTot| < σs * (p : ℤ))
    (hlo : -(q : ℤ) < 2 * (m * (σs * (p : ℤ)) + eTot))
    (hhi : 2 * (m * (σs * (p : ℤ)) + eTot) ≤ (q : ℤ)) :
    dkDecryptRound (σs * (p : ℤ)) s (dkEncrypt z p m f e) = m % 2 := by
  have hq_pos : (0 : ℤ) < (q : ℤ) := by
    have : 0 < q := (Fact.out : Nat.Prime q).pos
    exact_mod_cast this
  have hdot := dk_dotProduct_encrypt z hs p m hfI hfdeg he
  have hcast : (((s ⬝ᵥ dkEncrypt z p m f e).val : ℤ) : ZMod q) =
      ((m * (σs * (p : ℤ)) + eTot : ℤ) : ZMod q) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hdot, ← hσs, ← heTot]
    push_cast
    ring
  have hmod : ((s ⬝ᵥ dkEncrypt z p m f e).val : ℤ) ≡ m * (σs * (p : ℤ)) + eTot [ZMOD (q : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ q).mp hcast
  unfold dkDecryptRound
  rw [centeredMod_eq_of_modEq hmod, centeredMod_eq_self hq_pos hlo hhi,
    roundInt_div_eq hσp_pos hnoise]

/-- Literal floor decryption correctness under nonnegative noise (`main.tex:605`):
when `0 ≤ eTot < σ_s · p` and `0 ≤ m · σp + eTot < q`, literal floor decryption recovers `m % 2`. -/
theorem dk_decrypt_floor_encrypt_of_nonneg {q ℓ r α n : ℕ} [Fact (Nat.Prime q)]
    {I : Ideal (MvPolynomial (Fin ℓ) (ZMod q))}
    (z : Fin n → Fin ℓ → ZMod q) {s : Fin n → ZMod q}
    (hs : s ∈ (dkIdealEvalSubspace I r z).euclideanDual)
    {p : ℕ} {σs eTot : ℤ} (hσs : (σs : ZMod q) = ∑ i : Fin n, s i)
    (hσp_pos : 0 < σs * (p : ℤ))
    {m : ℤ} {f : MvPolynomial (Fin ℓ) (ZMod q)}
    (hfI : f ∈ I) (hfdeg : f.totalDegree ≤ r)
    {e : Fin n → ZMod q} (he : ∀ i : Fin n, i.1 < α → e i = 0)
    (heTot : (eTot : ZMod q) = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ α ≤ i.1), s i * e i)
    (he0 : 0 ≤ eTot) (he_lt : eTot < σs * (p : ℤ))
    (hsum0 : 0 ≤ m * (σs * (p : ℤ)) + eTot) (hsum_lt : m * (σs * (p : ℤ)) + eTot < (q : ℤ)) :
    dkDecryptFloor (σs * (p : ℤ)) s (dkEncrypt z p m f e) = m % 2 := by
  have hdot := dk_dotProduct_encrypt z hs p m hfI hfdeg he
  have hcast : (((s ⬝ᵥ dkEncrypt z p m f e).val : ℤ) : ZMod q) =
      ((m * (σs * (p : ℤ)) + eTot : ℤ) : ZMod q) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hdot, ← hσs, ← heTot]
    push_cast
    ring
  have hmod : ((s ⬝ᵥ dkEncrypt z p m f e).val : ℤ) ≡ m * (σs * (p : ℤ)) + eTot [ZMOD (q : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ q).mp hcast
  have hval_lt : ((s ⬝ᵥ dkEncrypt z p m f e).val : ℤ) < (q : ℤ) := by
    have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
    exact_mod_cast ZMod.val_lt (s ⬝ᵥ dkEncrypt z p m f e)
  have hval_eq : ((s ⬝ᵥ dkEncrypt z p m f e).val : ℤ) = m * (σs * (p : ℤ)) + eTot := by
    have h1 : ((s ⬝ᵥ dkEncrypt z p m f e).val : ℤ) % (q : ℤ) =
        (m * (σs * (p : ℤ)) + eTot) % (q : ℤ) := hmod
    rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) hval_lt, Int.emod_eq_of_lt hsum0 hsum_lt] at h1
    exact h1
  unfold dkDecryptFloor
  rw [hval_eq, floor_div_eq_of_nonneg hσp_pos he0 he_lt]

/-- Counterexample documenting `main.tex:605` (floor vs. nearest integer under negative noise):
with `q = 101`, `σ_s · p = 10`, message `m = 1`, and noise `e = -1` (satisfying
`|e| = 1 < ⌊10/2⌋ = 5` and `m · 10 + e = 9 < ⌊101/2⌋ = 50`), literal floor decryption returns
`⌊9 / 10⌋ mod 2 = 0 ≠ 1 = m`, whereas nearest-integer decryption `roundInt (9 / 10) mod 2 = 1`. -/
theorem dk_decrypt_floor_counterexample :
    ⌊((9 : ℤ) : ℝ) / (10 : ℝ)⌋ % 2 ≠ (1 : ℤ) % 2 ∧
    roundInt (((9 : ℤ) : ℝ) / (10 : ℝ)) % 2 = (1 : ℤ) % 2 := by
  constructor
  · have hfl : ⌊((9 : ℤ) : ℝ) / (10 : ℝ)⌋ = 0 := by
      rw [Int.floor_eq_iff]; norm_num
    rw [hfl]; decide
  · have hrd : roundInt (((9 : ℤ) : ℝ) / (10 : ℝ)) = 1 := by
      unfold roundInt; rw [Int.floor_eq_iff]; norm_num
    rw [hrd]

/-- Additive homomorphic correctness (`main.tex:611–615`): summing two ciphertexts decrypts to
`(m₁ + m₂) % 2` under the combined noise bound `2 * |e₁ + e₂| < σ_s · p` and no wrap-around. -/
theorem dk_evalAdd_correct {q ℓ r α n : ℕ} [Fact (Nat.Prime q)]
    {I : Ideal (MvPolynomial (Fin ℓ) (ZMod q))}
    (z : Fin n → Fin ℓ → ZMod q) {s : Fin n → ZMod q}
    (hs : s ∈ (dkIdealEvalSubspace I r z).euclideanDual)
    {p : ℕ} {σs e₁Tot e₂Tot : ℤ} (hσs : (σs : ZMod q) = ∑ i : Fin n, s i)
    (hσp_pos : 0 < σs * (p : ℤ))
    {m₁ m₂ : ℤ} {f₁ f₂ : MvPolynomial (Fin ℓ) (ZMod q)}
    (hf₁I : f₁ ∈ I) (hf₁deg : f₁.totalDegree ≤ r)
    (hf₂I : f₂ ∈ I) (hf₂deg : f₂.totalDegree ≤ r)
    {e₁ e₂ : Fin n → ZMod q}
    (he₁ : ∀ i : Fin n, i.1 < α → e₁ i = 0) (he₂ : ∀ i : Fin n, i.1 < α → e₂ i = 0)
    (he₁Tot : (e₁Tot : ZMod q) = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ α ≤ i.1), s i * e₁ i)
    (he₂Tot : (e₂Tot : ZMod q) = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ α ≤ i.1), s i * e₂ i)
    (hnoise : 2 * |e₁Tot + e₂Tot| < σs * (p : ℤ))
    (hlo : -(q : ℤ) < 2 * ((m₁ + m₂) * (σs * (p : ℤ)) + (e₁Tot + e₂Tot)))
    (hhi : 2 * ((m₁ + m₂) * (σs * (p : ℤ)) + (e₁Tot + e₂Tot)) ≤ (q : ℤ)) :
    dkDecryptRound (σs * (p : ℤ)) s (dkEncrypt z p m₁ f₁ e₁ + dkEncrypt z p m₂ f₂ e₂) =
      (m₁ + m₂) % 2 := by
  have hc_eq : dkEncrypt z p m₁ f₁ e₁ + dkEncrypt z p m₂ f₂ e₂ =
      dkEncrypt z p (m₁ + m₂) (f₁ + f₂) (e₁ + e₂) := by
    ext i
    simp only [dkEncrypt, Pi.add_apply, map_add, Int.cast_add, Int.cast_mul]
    ring
  rw [hc_eq]
  refine dk_decrypt_round_encrypt (α := α) z hs hσs hσp_pos (I.add_mem hf₁I hf₂I)
    ((MvPolynomial.totalDegree_add f₁ f₂).trans (max_le hf₁deg hf₂deg))
    (fun i hi ↦ by simp [he₁ i hi, he₂ i hi]) ?_ hnoise hlo hhi
  push_cast
  rw [he₁Tot, he₂Tot, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply]
  ring

/-- Exact Hadamard product expansion for Dowerah–Krishnaswamy multiplication (`main.tex:618–621`):
shows that the linear noise cross-term is `p · (m₁ · e₂ + m₂ · e₁)` (with indices `(1, 2)` and
`(2, 1)`, correcting the typographical swap `m₁ e₁ + m₂ e₂` at `main.tex:620`). -/
theorem dk_hadamard_expansion {R : Type*} [CommRing R] {n : ℕ}
    (p m₁ m₂ : R) (v₁ v₂ e₁ e₂ : Fin n → R) (i : Fin n) :
    hadamardProd
        (fun j ↦ m₁ * p + v₁ j + e₁ j)
        (fun j ↦ m₂ * p + v₂ j + e₂ j) i =
      (m₁ * m₂) * p ^ 2 +
      p * (m₁ * v₂ i + m₂ * v₁ i) + v₁ i * v₂ i +
      p * (m₁ * e₂ i + m₂ * e₁ i) +
      (v₁ i * e₂ i + v₂ i * e₁ i) + e₁ i * e₂ i := by
  simp only [hadamardProd_apply]
  ring

/-- Counterexample documenting the typographical index swap `m₁ e₁ + m₂ e₂` in `main.tex:620`:
when `m₁ = 1, m₂ = 0, e₁ = 0, e₂ = 1`, the true cross-noise term `m₁ e₂ + m₂ e₁ = 1`, whereas the
printed expression `m₁ e₁ + m₂ e₂ = 0 ≠ 1`. -/
theorem dk_mult_noise_index_swap_counterexample :
    let m₁ : ℤ := 1
    let m₂ : ℤ := 0
    let e₁ : ℤ := 0
    let e₂ : ℤ := 1
    m₁ * e₂ + m₂ * e₁ ≠ m₁ * e₁ + m₂ * e₂ := by
  decide

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate witness for Dowerah–Krishnaswamy's scheme over `ZMod 101` with `ℓ = 2`, `r = 1`
(`N = choose 3 2 = 3`), ideal `I = ⟨x₀⟩`, `n = 2` points `z₀ = (1, 0), z₁ = (0, 1)`, `α = 1`,
orthogonal vector `s = (0, 1)` (`σ_s = 1`), `p = 10`, nonzero ideal polynomial `f = 3 x₀`, and
nonzero signed noise `e = (0, -1)`. -/
theorem dowerahKrishnaswamy_nonvacuity_witness :
    have : Fact (Nat.Prime 101) := ⟨by decide⟩
    let z : Fin 2 → Fin 2 → ZMod 101 := ![![1, 0], ![0, 1]]
    let I : Ideal (MvPolynomial (Fin 2) (ZMod 101)) := Ideal.span {MvPolynomial.X 0}
    let s : Fin 2 → ZMod 101 := ![0, 1]
    let f : MvPolynomial (Fin 2) (ZMod 101) := MvPolynomial.C 3 * MvPolynomial.X 0
    let e : Fin 2 → ZMod 101 := ![0, -1]
    Module.finrank (ZMod 101) (MvPolynomial.restrictTotalDegree (Fin 2) (ZMod 101) 1) = 3 ∧
    s ∈ (dkIdealEvalSubspace I 1 z).euclideanDual ∧
    f ∈ I ∧ f.totalDegree ≤ 1 ∧ e ≠ 0 ∧
    dkDecryptRound (1 * 10) s (dkEncrypt z 10 1 f e) = 1 := by
  intro _ z I s f e
  have hdim : Module.finrank (ZMod 101)
      (MvPolynomial.restrictTotalDegree (Fin 2) (ZMod 101) 1) = 3 := by
    rw [finrank_dkPolySpace_eq_choose]
    decide
  have hs : s ∈ (dkIdealEvalSubspace I 1 z).euclideanDual := by
    rw [dkIdealEvalSubspace, Submodule.mem_euclideanDual_span]
    rintro v ⟨g, hgI, _, rfl⟩
    rw [Ideal.mem_span_singleton] at hgI
    rcases hgI with ⟨h, rfl⟩
    simp [dotProduct, s, z, Fin.sum_univ_two]
  have hfI : f ∈ I := Ideal.mul_mem_left I _ (Ideal.subset_span rfl)
  have hfdeg : f.totalDegree ≤ 1 := by
    calc
      f.totalDegree ≤ (MvPolynomial.C (3 : ZMod 101)).totalDegree +
          (MvPolynomial.X (R := ZMod 101) (0 : Fin 2)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ = 1 := by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
  have he_ne : e ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 1
    simp only [e, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1
    exact absurd h1 (by decide)
  have hdec : dkDecryptRound (1 * 10) s (dkEncrypt z 10 1 f e) = 1 := by
    have h1 := dk_decrypt_round_encrypt (q := 101) (α := 1) (p := 10) (σs := 1) (eTot := -1)
      (m := 1) (e := e) z hs
      (by simp [s, Fin.sum_univ_two]) (by omega) hfI hfdeg
      (fun i hi ↦ by
        have hi0 : i = 0 := Fin.ext (by omega)
        subst hi0; rfl)
      (by
        have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ 1 ≤ i.1) = {1} := by decide
        rw [hfilt, Finset.sum_singleton]
        simp [s, e])
      (by norm_num) (by norm_num) (by norm_num)
    simpa using h1
  exact ⟨hdim, hs, hfI, hfdeg, he_ne, hdec⟩

end DowerahKrishnaswamyScheme

end Papers.arxiv_2509_13788
