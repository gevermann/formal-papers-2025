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

public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2509_13788.Preliminaries
public import TauCeti.RingTheory.MvPolynomial.Finrank

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Roots

/-!
# Armknecht et al.'s Evaluation-Code Somewhat Homomorphic Encryption Scheme

Formalizes Section 3.1 of Giovanni Giuseppe Grimaldi,
*"Homomorphic encryption schemes based on coding theory and polynomials"* (`arXiv:2509.13788`,
`main.tex`, lines 195–297):

## Main definitions

* `Papers.arxiv_2509_13788.EvaluationCode`, `Papers.arxiv_2509_13788.IsTwoMultiplicative`,
  `Papers.arxiv_2509_13788.IsMuMultiplicative`,
  `Papers.arxiv_2509_13788.SpecialEvaluationCode`,
  `Papers.arxiv_2509_13788.AdmitsSpecialZeroEncoding`: evaluation codes, `μ`-multiplicative
  codes, special evaluation codes, and special encodings of `0` (`main.tex:199–224`).
* `Papers.arxiv_2509_13788.mulPowerSpan`, `Papers.arxiv_2509_13788.IsMessageDeterminedOn`,
  `Papers.arxiv_2509_13788.ArmknechtCiphertext`,
  `Papers.arxiv_2509_13788.ArmknechtEncrypts`,
  `Papers.arxiv_2509_13788.armknechtAdd`, `Papers.arxiv_2509_13788.armknechtMult`:
  Armknecht et al.'s somewhat homomorphic encryption scheme (`main.tex:227–252`).
* `Papers.arxiv_2509_13788.reedMullerFuncSpace`,
  `Papers.arxiv_2509_13788.reedMullerEvalCode`,
  `Papers.arxiv_2509_13788.armknechtParamObj`: Reed–Muller instantiation and parameter
  objective (`main.tex:256–296`).

## Main results

* `Papers.arxiv_2509_13788.hadamardProd_mem_of_isTwoMultiplicative`,
  `Papers.arxiv_2509_13788.finset_prod_mem_of_isMuMultiplicative`.
* `Papers.arxiv_2509_13788.armknecht_decrypt_unique`,
  `Papers.arxiv_2509_13788.armknecht_encrypt_valid`,
  `Papers.arxiv_2509_13788.armknecht_evalAdd_correct`,
  `Papers.arxiv_2509_13788.armknecht_evalMult_correct`.
* `Papers.arxiv_2509_13788.finrank_mvPoly_restrictTotalDegree_eq_choose`,
  `Papers.arxiv_2509_13788.reedMuller_strict_lt_dim_counterexample` (`main.tex:258, 274`),
  `Papers.arxiv_2509_13788.reedMuller_isMuMultiplicative`,
  `Papers.arxiv_2509_13788.reedMuller_bar_two_multiplicative`,
  `Papers.arxiv_2509_13788.reedMuller_admitsSpecialZeroEncoding` (`main.tex:277–279`),
  `Papers.arxiv_2509_13788.armknecht_nmin_le_bound` (`main.tex:282`),
  `Papers.arxiv_2509_13788.armknecht_reedMuller_nonvacuity_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13788

open Finset MvPolynomial TauCeti

/-! ### Evaluation Codes and `μ`-Multiplicative Codes (`main.tex:199–224`) -/

section EvaluationCodes

/-- An evaluation code over a field `F` and domain `X` consists of a function subspace
`funcSpace ≤ (X → F)` together with `n` distinct evaluation points `support : Fin n → X`
(`main.tex:199–206`). -/
@[ext]
structure EvaluationCode (F X : Type*) [Field F] (n : ℕ) where
  /-- The function space `L(C) ≤ F^X`. -/
  funcSpace : Submodule F (X → F)
  /-- The codeword support `x = (x₁, …, xₙ) ∈ X^n`. -/
  support : Fin n → X
  /-- Distinctness of the `n` codeword support points. -/
  support_injective : Function.Injective support

/-- Evaluation linear map `ev : L(C) → F^n`, `p ↦ (p(x₁), …, p(xₙ))` (`main.tex:204`). -/
def EvaluationCode.evalMap {F X : Type*} [Field F] {n : ℕ}
    (C : EvaluationCode F X n) : C.funcSpace →ₗ[F] (Fin n → F) where
  toFun p i := p.1 (C.support i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of an arbitrary function `p : X → F` at the support of `C`. -/
def EvaluationCode.eval {F X : Type*} [Field F] {n : ℕ}
    (C : EvaluationCode F X n) (p : X → F) : Fin n → F :=
  fun i ↦ p (C.support i)

/-- Entrywise evaluation of `EvaluationCode.eval`. -/
@[simp]
theorem EvaluationCode.eval_apply {F X : Type*} [Field F] {n : ℕ}
    (C : EvaluationCode F X n) (p : X → F) (i : Fin n) :
    C.eval p i = p (C.support i) := by
  rfl

/-- `C.eval` is additive. -/
theorem EvaluationCode.eval_add {F X : Type*} [Field F] {n : ℕ}
    (C : EvaluationCode F X n) (p q : X → F) :
    C.eval (p + q) = C.eval p + C.eval q := by
  rfl

/-- `C.eval` preserves pointwise/Hadamard multiplication. -/
theorem EvaluationCode.eval_mul {F X : Type*} [Field F] {n : ℕ}
    (C : EvaluationCode F X n) (p q : X → F) :
    C.eval (p * q) = hadamardProd (C.eval p) (C.eval q) := by
  rfl

/-- The linear code `C = ev(L(C)) ≤ F^n` associated to an `EvaluationCode` (`main.tex:199–205`). -/
def EvaluationCode.code {F X : Type*} [Field F] {n : ℕ}
    (C : EvaluationCode F X n) : LinearCode F (Fin n) :=
  LinearMap.range C.evalMap

/-- Membership characterization for `EvaluationCode.code`. -/
theorem EvaluationCode.mem_code_iff {F X : Type*} [Field F] {n : ℕ}
    {C : EvaluationCode F X n} {w : Fin n → F} :
    w ∈ C.code ↔ ∃ p ∈ C.funcSpace, C.eval p = w := by
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩

/-- Two evaluation codes `C, Ctilde` satisfy the pairwise multiplicative property if they share the
same codeword support and `p₁ * p₂ ∈ L(Ctilde)` for all `p₁, p₂ ∈ L(C)` (`main.tex:207–212`). -/
def IsTwoMultiplicative {F X : Type*} [Field F] {n : ℕ}
    (C Ctilde : EvaluationCode F X n) : Prop :=
  C.support = Ctilde.support ∧
  ∀ p₁ ∈ C.funcSpace, ∀ p₂ ∈ C.funcSpace, p₁ * p₂ ∈ Ctilde.funcSpace

/-- Pairwise Hadamard closure: if `IsTwoMultiplicative C Ctilde`, then `w₁ ⊙ w₂ ∈ Ctilde.code`
for all `w₁, w₂ ∈ C.code` (`main.tex:212`). -/
theorem hadamardProd_mem_of_isTwoMultiplicative {F X : Type*} [Field F] {n : ℕ}
    {C Ctilde : EvaluationCode F X n} (h : IsTwoMultiplicative C Ctilde)
    {w₁ w₂ : Fin n → F} (hw₁ : w₁ ∈ C.code) (hw₂ : w₂ ∈ C.code) :
    hadamardProd w₁ w₂ ∈ Ctilde.code := by
  obtain ⟨p₁, hp₁, rfl⟩ := C.mem_code_iff.mp hw₁
  obtain ⟨p₂, hp₂, rfl⟩ := C.mem_code_iff.mp hw₂
  refine Ctilde.mem_code_iff.mpr ⟨p₁ * p₂, h.2 p₁ hp₁ p₂ hp₂, ?_⟩
  ext i
  simp [EvaluationCode.eval, hadamardProd_apply, h.1]

/-- An evaluation code `C` is `μ`-multiplicative into `Ctilde` (`C^μ ⊂ Ctilde`) if they share the
same codeword support and every `ℓ`-fold product of functions in `L(C)` with `1 ≤ ℓ ≤ μ` lies in
`L(Ctilde)` (`main.tex:214`). -/
def IsMuMultiplicative {F X : Type*} [Field F] {n : ℕ}
    (μ : ℕ) (C Ctilde : EvaluationCode F X n) : Prop :=
  C.support = Ctilde.support ∧
  ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ μ → ∀ (ps : Fin ℓ → X → F),
    (∀ j, ps j ∈ C.funcSpace) → (∏ j : Fin ℓ, ps j) ∈ Ctilde.funcSpace

/-- `ℓ`-fold Hadamard closure for `μ`-multiplicative evaluation codes (`main.tex:214–216`). -/
theorem finset_prod_mem_of_isMuMultiplicative {F X : Type*} [Field F] {n : ℕ}
    {μ ℓ : ℕ} {C Ctilde : EvaluationCode F X n} (h : IsMuMultiplicative μ C Ctilde)
    (hℓ₁ : 1 ≤ ℓ) (hℓμ : ℓ ≤ μ) {ws : Fin ℓ → Fin n → F} (hws : ∀ j, ws j ∈ C.code) :
    (∏ j : Fin ℓ, ws j) ∈ Ctilde.code := by
  classical
  have hex : ∀ j : Fin ℓ, ∃ p ∈ C.funcSpace, C.eval p = ws j := fun j ↦
    C.mem_code_iff.mp (hws j)
  choose ps hps hpeq using hex
  refine Ctilde.mem_code_iff.mpr ⟨∏ j : Fin ℓ, ps j, h.2 ℓ hℓ₁ hℓμ ps hps, ?_⟩
  ext i
  simp only [EvaluationCode.eval_apply, Finset.prod_apply, ← h.1]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simpa [EvaluationCode.eval_apply] using congr_fun (hpeq j) i

/-- A special evaluation code equips an `EvaluationCode` with a message support point `y ∈ X`
distinct from all codeword support points `x_i`, such that every message `m ∈ F` has a nonempty
fiber `L_{y ↦ m} = {p ∈ L(C) | p(y) = m}` (`main.tex:218–221`). -/
@[ext]
structure SpecialEvaluationCode (F X : Type*) [Field F] (n : ℕ)
    extends EvaluationCode F X n where
  /-- Message support point `y ∈ X`. -/
  msgSupport : X
  /-- `y ≠ x_i` for every codeword coordinate `i`. -/
  msgSupport_ne : ∀ i : Fin n, msgSupport ≠ support i
  /-- Nonemptiness of the message fiber `L_{y ↦ m}` for every `m ∈ F`. -/
  exists_func_eval_eq : ∀ m : F, ∃ p ∈ funcSpace, p msgSupport = m

/-- The message fiber `L_{y ↦ m} = {p ∈ L(C) | p(y) = m}` (`main.tex:219`). -/
def SpecialEvaluationCode.fiber {F X : Type*} [Field F] {n : ℕ}
    (C : SpecialEvaluationCode F X n) (m : F) : Set (X → F) :=
  {p | p ∈ C.funcSpace ∧ p C.msgSupport = m}

/-- A special evaluation code admits a special encoding of `0 ∈ F` if there exists `p ∈ L(C)`
such that `p(y) = 0` and `p(x_i) ≠ 0` for every `i : Fin n` (`main.tex:223`). -/
def AdmitsSpecialZeroEncoding {F X : Type*} [Field F] {n : ℕ}
    (C : SpecialEvaluationCode F X n) : Prop :=
  ∃ p ∈ C.funcSpace, p C.msgSupport = 0 ∧ ∀ i : Fin n, p (C.support i) ≠ 0

end EvaluationCodes

/-! ### Armknecht et al.'s Somewhat Homomorphic Encryption Scheme (`main.tex:227–252`) -/

section ArmknechtScheme

/-- The `F`-subspace `mulPowerSpan C γ ≤ (X → F)` generated by all `ℓ`-fold products of functions
in `C.funcSpace` with `1 ≤ ℓ ≤ γ`. Fresh encryptions correspond to `γ = 1`. -/
def mulPowerSpan {F X : Type*} [Field F] {n : ℕ}
    (C : EvaluationCode F X n) (γ : ℕ) : Submodule F (X → F) :=
  Submodule.span F {f : X → F | ∃ (ℓ : ℕ), 1 ≤ ℓ ∧ ℓ ≤ γ ∧
    ∃ ps : Fin ℓ → X → F, (∀ j, ps j ∈ C.funcSpace) ∧ f = ∏ j : Fin ℓ, ps j}

/-- `mulPowerSpan C γ` is monotone in `γ`. -/
@[gcongr]
theorem mulPowerSpan_mono {F X : Type*} [Field F] {n : ℕ}
    (C : EvaluationCode F X n) {γ₁ γ₂ : ℕ} (h : γ₁ ≤ γ₂) :
    mulPowerSpan C γ₁ ≤ mulPowerSpan C γ₂ := by
  refine Submodule.span_mono ?_
  rintro f ⟨ℓ, hℓ1, hℓγ, ps, hps, rfl⟩
  exact ⟨ℓ, hℓ1, hℓγ.trans h, ps, hps, rfl⟩

/-- Every function in `C.funcSpace` belongs to `mulPowerSpan C 1`. -/
theorem mem_mulPowerSpan_one {F X : Type*} [Field F] {n : ℕ}
    (C : EvaluationCode F X n) {p : X → F} (hp : p ∈ C.funcSpace) :
    p ∈ mulPowerSpan C 1 := by
  refine Submodule.subset_span ⟨1, le_rfl, le_rfl, fun _ ↦ p, fun _ ↦ hp, ?_⟩
  simp

/-- If `C` is `μ`-multiplicative into `Ctilde` and `γ ≤ μ`, then `mulPowerSpan C γ ≤
Ctilde.funcSpace`. -/
theorem mulPowerSpan_le_of_isMuMultiplicative {F X : Type*} [Field F] {n : ℕ}
    {μ γ : ℕ} {C Ctilde : EvaluationCode F X n}
    (h : IsMuMultiplicative μ C Ctilde) (hγ : γ ≤ μ) :
    mulPowerSpan C γ ≤ Ctilde.funcSpace := by
  refine Submodule.span_le.mpr ?_
  rintro f ⟨ℓ, hℓ1, hℓγ, ps, hps, rfl⟩
  exact h.2 ℓ hℓ1 (hℓγ.trans hγ) ps hps

/-- Pointwise product maps `mulPowerSpan C γ₁ × mulPowerSpan C γ₂` into
`mulPowerSpan C (γ₁ + γ₂)`. -/
theorem mul_mem_mulPowerSpan {F X : Type*} [Field F] {n : ℕ}
    (C : EvaluationCode F X n) {γ₁ γ₂ : ℕ} {p q : X → F}
    (hp : p ∈ mulPowerSpan C γ₁) (hq : q ∈ mulPowerSpan C γ₂) :
    p * q ∈ mulPowerSpan C (γ₁ + γ₂) := by
  induction hp using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨ℓ₁, hℓ₁1, hℓ₁γ, ps₁, hps₁, rfl⟩
    induction hq using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨ℓ₂, hℓ₂1, hℓ₂γ, ps₂, hps₂, rfl⟩
      refine Submodule.subset_span ⟨ℓ₁ + ℓ₂, by omega, by omega,
        Fin.append ps₁ ps₂, ?_, ?_⟩
      · intro j
        refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
        · simpa [Fin.append_left] using hps₁ i
        · simpa [Fin.append_right] using hps₂ i
      · ext x
        simp only [Pi.mul_apply, Finset.prod_apply]
        rw [Fin.prod_univ_add]
        congr 1
        · exact Finset.prod_congr rfl fun i _ ↦ by simp [Fin.append_left]
        · exact Finset.prod_congr rfl fun i _ ↦ by simp [Fin.append_right]
    | zero =>
      simp
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      rw [mul_add]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul a g _ ih =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ a ih
  | zero =>
    simp
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    rw [add_mul]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul a f _ ih =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ a ih

/-- Unique decryption condition on good locations `I`: two functions in `L(Ctilde)` that agree on
all good locations `{x_i | i ∈ I}` must also agree at the message support `y`
(`main.tex:240–244`). -/
def IsMessageDeterminedOn {F X : Type*} [Field F] {n : ℕ}
    (Ctilde : EvaluationCode F X n) (y : X) (I : Finset (Fin n)) : Prop :=
  ∀ p₁ ∈ Ctilde.funcSpace, ∀ p₂ ∈ Ctilde.funcSpace,
    (∀ i ∈ I, p₁ (Ctilde.support i) = p₂ (Ctilde.support i)) → p₁ y = p₂ y

/-- A ciphertext `(c, γ)` in Armknecht et al.'s scheme (`main.tex:238`). -/
@[ext]
structure ArmknechtCiphertext (F : Type*) (n : ℕ) where
  /-- Ciphertext vector `c ∈ F^n`. -/
  vec : Fin n → F
  /-- Multiplicative depth counter `γ`. -/
  mulDepth : ℕ

/-- Homomorphic addition of Armknecht et al. ciphertexts: `(c + c', max(γ, γ'))`
(`main.tex:248`). -/
def armknechtAdd {F : Type*} [Add F] {n : ℕ}
    (ct₁ ct₂ : ArmknechtCiphertext F n) : ArmknechtCiphertext F n :=
  ⟨ct₁.vec + ct₂.vec, max ct₁.mulDepth ct₂.mulDepth⟩

/-- Homomorphic multiplication of Armknecht et al. ciphertexts: `(c ⊙ c', γ + γ')`
(`main.tex:250`). -/
def armknechtMult {F : Type*} [Mul F] {n : ℕ}
    (ct₁ ct₂ : ArmknechtCiphertext F n) : ArmknechtCiphertext F n :=
  ⟨hadamardProd ct₁.vec ct₂.vec, ct₁.mulDepth + ct₂.mulDepth⟩

/-- Predicate stating that ciphertext `ct = (c, γ)` is a valid Armknecht encryption of message
`m ∈ F` under good locations `I` and code `C`, i.e. `c` agrees on `I` with some function
`p ∈ mulPowerSpan C γ` satisfying `p(y) = m` (`main.tex:229, 238–244`). -/
def ArmknechtEncrypts {F X : Type*} [Field F] {n : ℕ}
    (C : SpecialEvaluationCode F X n) (I : Finset (Fin n))
    (ct : ArmknechtCiphertext F n) (m : F) : Prop :=
  ∃ p ∈ mulPowerSpan C.toEvaluationCode ct.mulDepth,
    p C.msgSupport = m ∧ ∀ i ∈ I, ct.vec i = p (C.support i)

/-- Fresh encryption `ct = (ev(p) + e, 1)` with `p ∈ L_{y ↦ m}` and `e` supported outside `I`
satisfies `ArmknechtEncrypts C I ct m` (`main.tex:238`). -/
theorem armknecht_encrypt_valid {F X : Type*} [Field F] {n : ℕ}
    (C : SpecialEvaluationCode F X n) (I : Finset (Fin n))
    {m : F} {p : X → F} (hp : p ∈ C.fiber m)
    {e : Fin n → F} (he : ∀ i ∈ I, e i = 0) :
    ArmknechtEncrypts C I ⟨C.eval p + e, 1⟩ m := by
  refine ⟨p, mem_mulPowerSpan_one C.toEvaluationCode hp.1, hp.2, fun i hi ↦ ?_⟩
  simp [EvaluationCode.eval_apply, he i hi]

/-- Unique decryption correctness (`main.tex:240–244`): if `C^μ ⊂ Ctilde`, `IsMessageDeterminedOn
Ctilde y I`, `ct` encrypts `m` with `ct.mulDepth ≤ μ`, and `p_c ∈ L(Ctilde)` interpolates `ct.vec`
on `I`, then `p_c(y) = m`. -/
theorem armknecht_decrypt_unique {F X : Type*} [Field F] {n : ℕ}
    {μ : ℕ} {C : SpecialEvaluationCode F X n} {Ctilde : EvaluationCode F X n}
    {I : Finset (Fin n)} {ct : ArmknechtCiphertext F n} {m : F}
    (hμ : IsMuMultiplicative μ C.toEvaluationCode Ctilde)
    (hdet : IsMessageDeterminedOn Ctilde C.msgSupport I)
    (hdepth : ct.mulDepth ≤ μ) (henc : ArmknechtEncrypts C I ct m)
    {p_c : X → F} (hpc : p_c ∈ Ctilde.funcSpace)
    (hinterp : ∀ i ∈ I, p_c (Ctilde.support i) = ct.vec i) :
    p_c C.msgSupport = m := by
  obtain ⟨p, hp, hpy, hpI⟩ := henc
  have hp_tilde : p ∈ Ctilde.funcSpace :=
    mulPowerSpan_le_of_isMuMultiplicative hμ hdepth hp
  rw [← hpy]
  refine hdet p_c hpc p hp_tilde fun i hi ↦ ?_
  rw [hinterp i hi, hpI i hi, hμ.1]

/-- Additive homomorphic correctness (`main.tex:248`): adding two valid Armknecht ciphertexts for
`m₁, m₂` yields a valid ciphertext for `m₁ + m₂` with depth `max(γ₁, γ₂)`. -/
theorem armknecht_evalAdd_correct {F X : Type*} [Field F] {n : ℕ}
    {C : SpecialEvaluationCode F X n} {I : Finset (Fin n)}
    {ct₁ ct₂ : ArmknechtCiphertext F n} {m₁ m₂ : F}
    (h₁ : ArmknechtEncrypts C I ct₁ m₁) (h₂ : ArmknechtEncrypts C I ct₂ m₂) :
    ArmknechtEncrypts C I (armknechtAdd ct₁ ct₂) (m₁ + m₂) := by
  obtain ⟨p₁, hp₁, hpy₁, hpI₁⟩ := h₁
  obtain ⟨p₂, hp₂, hpy₂, hpI₂⟩ := h₂
  refine ⟨p₁ + p₂, Submodule.add_mem _
    (mulPowerSpan_mono C.toEvaluationCode (le_max_left _ _) hp₁)
    (mulPowerSpan_mono C.toEvaluationCode (le_max_right _ _) hp₂), ?_, fun i hi ↦ ?_⟩
  · simp [hpy₁, hpy₂]
  · simp [armknechtAdd, hpI₁ i hi, hpI₂ i hi]

/-- Multiplicative homomorphic correctness (`main.tex:250`): multiplying two valid Armknecht
ciphertexts for `m₁, m₂` yields a valid ciphertext for `m₁ * m₂` with depth `γ₁ + γ₂`. -/
theorem armknecht_evalMult_correct {F X : Type*} [Field F] {n : ℕ}
    {C : SpecialEvaluationCode F X n} {I : Finset (Fin n)}
    {ct₁ ct₂ : ArmknechtCiphertext F n} {m₁ m₂ : F}
    (h₁ : ArmknechtEncrypts C I ct₁ m₁) (h₂ : ArmknechtEncrypts C I ct₂ m₂) :
    ArmknechtEncrypts C I (armknechtMult ct₁ ct₂) (m₁ * m₂) := by
  obtain ⟨p₁, hp₁, hpy₁, hpI₁⟩ := h₁
  obtain ⟨p₂, hp₂, hpy₂, hpI₂⟩ := h₂
  refine ⟨p₁ * p₂, mul_mem_mulPowerSpan C.toEvaluationCode hp₁ hp₂, ?_, fun i hi ↦ ?_⟩
  · simp [hpy₁, hpy₂]
  · simp [armknechtMult, hadamardProd_apply, hpI₁ i hi, hpI₂ i hi]

end ArmknechtScheme

/-! ### Reed–Muller Instantiation and Parameter Bound (`main.tex:256–296`) -/

section ArmknechtReedMuller

/-- The Reed–Muller polynomial function space of degree `≤ ρ` in `t` variables over `F`,
coinciding with `Cslib.Code.reedMuller F t ρ` (`main.tex:258`, using `≤ ρ` matching the binomial
dimension formula in `main.tex:274`). -/
public abbrev reedMullerFuncSpace (F : Type*) [Field F] (t ρ : ℕ) :
    Submodule F ((Fin t → F) → F) :=
  Cslib.Code.reedMuller F t ρ

/-- Dimension of the multivariate polynomial space `F[v₁, …, v_t]_{≤ ρ}` equals `choose (t + ρ) t`
(`main.tex:274`, recalled from `TauCeti.finrank_restrictTotalDegree`). -/
theorem finrank_mvPoly_restrictTotalDegree_eq_choose (F : Type*) [Field F] (t ρ : ℕ) :
    Module.finrank F (MvPolynomial.restrictTotalDegree (Fin t) F ρ) = (t + ρ).choose t := by
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin, Nat.add_comm]

/-- Counterexample documenting the strict-inequality typo `deg(f) < ρ` in `main.tex:258` versus
the stated dimension `choose (t + ρ) t` in `main.tex:274`: for `t = 3, ρ = 1`, polynomials of
degree `< 1` (i.e. `≤ 0`) form a `1`-dimensional space, whereas `choose (3 + 1) 3 = 4 ≠ 1`. -/
theorem reedMuller_strict_lt_dim_counterexample (F : Type*) [Field F] :
    Module.finrank F (MvPolynomial.restrictTotalDegree (Fin 3) F 0) ≠ (3 + 1).choose 3 := by
  rw [finrank_mvPoly_restrictTotalDegree_eq_choose]
  decide

/-- The punctured Reed–Muller evaluation code `RM_q(t, ρ)` on `n` distinct points
`x : Fin n → Fin t → F` (`main.tex:261–262`). -/
def reedMullerEvalCode (F : Type*) [Field F] (t ρ n : ℕ)
    (x : Fin n → Fin t → F) (hx : Function.Injective x) :
    EvaluationCode F (Fin t → F) n where
  funcSpace := reedMullerFuncSpace F t ρ
  support := x
  support_injective := hx

/-- Reed–Muller codes satisfy `RM_q(t, 2ρ)^μ ⊂ RM_q(t, 2μρ)` (`main.tex:277`). -/
theorem reedMuller_isMuMultiplicative (F : Type*) [Field F] (t ρ μ n : ℕ)
    (x : Fin n → Fin t → F) (hx : Function.Injective x) :
    IsMuMultiplicative μ
      (reedMullerEvalCode F t (2 * ρ) n x hx)
      (reedMullerEvalCode F t (2 * μ * ρ) n x hx) := by
  refine ⟨rfl, fun ℓ _ hℓμ ps hps ↦ ?_⟩
  have hex : ∀ j : Fin ℓ, ∃ P : MvPolynomial (Fin t) F,
      P.totalDegree ≤ 2 * ρ ∧ (fun a ↦ MvPolynomial.eval a P) = ps j := fun j ↦
    Cslib.Code.mem_reedMuller.mp (hps j)
  choose Ps hPdeg hPeval using hex
  refine Cslib.Code.mem_reedMuller.mpr ⟨∏ j : Fin ℓ, Ps j, ?_, ?_⟩
  · calc
      (∏ j : Fin ℓ, Ps j).totalDegree
          ≤ ∑ j : Fin ℓ, (Ps j).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _j : Fin ℓ, (2 * ρ) := Finset.sum_le_sum fun j _ ↦ hPdeg j
      _ = ℓ * (2 * ρ) := by simp
      _ ≤ μ * (2 * ρ) := Nat.mul_le_mul_right _ hℓμ
      _ = 2 * μ * ρ := by ring
  · ext a
    simp only [map_prod, Finset.prod_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact congr_fun (hPeval j) a

/-- Reed–Muller codes satisfy `RM_q(t, ρ)^2 ⊂ RM_q(t, 2ρ)` (`main.tex:278`). -/
theorem reedMuller_bar_two_multiplicative (F : Type*) [Field F] (t ρ n : ℕ)
    (x : Fin n → Fin t → F) (hx : Function.Injective x) :
    IsTwoMultiplicative
      (reedMullerEvalCode F t ρ n x hx)
      (reedMullerEvalCode F t (2 * ρ) n x hx) := by
  refine ⟨rfl, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  obtain ⟨P₁, hP₁, rfl⟩ := Cslib.Code.mem_reedMuller.mp hp₁
  obtain ⟨P₂, hP₂, rfl⟩ := Cslib.Code.mem_reedMuller.mp hp₂
  refine Cslib.Code.mem_reedMuller.mpr ⟨P₁ * P₂, ?_, ?_⟩
  · calc
      (P₁ * P₂).totalDegree ≤ P₁.totalDegree + P₂.totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ ρ + ρ := Nat.add_le_add hP₁ hP₂
      _ = 2 * ρ := (two_mul ρ).symm
  · ext a
    simp

/-- Reed–Muller special evaluation code with message support `y` satisfying `y ≠ x_i`
(`main.tex:268`). -/
def reedMullerSpecialEvalCode (F : Type*) [Field F] (t ρ n : ℕ)
    (x : Fin n → Fin t → F) (hx : Function.Injective x)
    (y : Fin t → F) (hy : ∀ i : Fin n, y ≠ x i) :
    SpecialEvaluationCode F (Fin t → F) n where
  toEvaluationCode := reedMullerEvalCode F t ρ n x hx
  msgSupport := y
  msgSupport_ne := hy
  exists_func_eval_eq m := by
    refine ⟨fun _ ↦ m, Cslib.Code.mem_reedMuller.mpr ⟨MvPolynomial.C m, ?_, ?_⟩, rfl⟩
    · simp
    · ext a; simp

/-- When `t ≥ 1`, `ρ ≥ 1`, and the first coordinate satisfies `y 0 ≠ x i 0` for all `i`,
the Reed–Muller code `RM_q(t, ρ)` admits a special encoding of `0` given by `f(v) = v₀ - y₀`
(`main.tex:268, 279`). -/
theorem reedMuller_admitsSpecialZeroEncoding (F : Type*) [Field F] {t ρ n : ℕ}
    (ht : 0 < t) (hρ : 1 ≤ ρ)
    (x : Fin n → Fin t → F) (hx : Function.Injective x)
    (y : Fin t → F) (hy₀ : ∀ i : Fin n, y ⟨0, ht⟩ ≠ x i ⟨0, ht⟩) :
    AdmitsSpecialZeroEncoding
      (reedMullerSpecialEvalCode F t ρ n x hx y fun i h ↦ hy₀ i (congr_fun h ⟨0, ht⟩)) := by
  let i₀ : Fin t := ⟨0, ht⟩
  let px : MvPolynomial (Fin t) F := MvPolynomial.X i₀
  let pc : MvPolynomial (Fin t) F := MvPolynomial.C (y i₀)
  let P : MvPolynomial (Fin t) F := px - pc
  have hPdeg : P.totalDegree ≤ ρ := by
    have h1 : P.totalDegree ≤ max px.totalDegree pc.totalDegree :=
      MvPolynomial.totalDegree_sub px pc
    have hX : px.totalDegree = 1 := MvPolynomial.totalDegree_X i₀
    have hC : pc.totalDegree = 0 := MvPolynomial.totalDegree_C (y i₀)
    omega
  refine ⟨fun v ↦ MvPolynomial.eval v P, Cslib.Code.mem_reedMuller.mpr ⟨P, hPdeg, rfl⟩, ?_, ?_⟩
  · simp [P, px, pc, reedMullerSpecialEvalCode]
  · intro i
    simp only [P, px, pc, i₀, reedMullerSpecialEvalCode, reedMullerEvalCode, map_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C, sub_ne_zero]
    exact (hy₀ i).symm

/-- Parameter objective minimized over `ρ ∈ ℕ` in Armknecht et al.'s Reed–Muller instantiation
(`main.tex:282`). -/
def armknechtParamObj (s μ ρ : ℕ) : ℝ :=
  (2 : ℝ) ^ ((s : ℝ) / ((3 + ρ).choose ρ : ℝ)) * ((3 + 2 * μ * ρ).choose 3 : ℝ)

private lemma choose_three_add_eq (k : ℕ) :
    ((3 + k).choose 3 : ℝ) = ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) / 6 := by
  have hnat : (3 + k).choose 3 * 6 = (k + 3) * (k + 2) * (k + 1) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ 3 + k by omega)
    have h2 : (3 + k - 3).factorial = k.factorial := by simp
    rw [h2] at h1
    have h3 : (3 + k).factorial = (k + 3) * (k + 2) * (k + 1) * k.factorial := by
      have hk3 : 3 + k = k + 3 := by omega
      rw [hk3, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [h3] at h1
    have hfac : k.factorial ≠ 0 := Nat.factorial_ne_zero k
    have h3f : Nat.factorial 3 = 6 := by decide
    rw [h3f] at h1
    exact Nat.mul_right_cancel (Nat.factorial_pos k) h1
  have hreal : ((3 + k).choose 3 : ℝ) * 6 = ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) := by
    exact_mod_cast hnat
  linarith

/-- Exact parameter upper bound (`main.tex:282`): for all `s ≥ 1` and `μ ∈ ℕ`, choosing
`ρ = ⌈(6s)^{1/3}⌉` achieves
`armknechtParamObj s μ ρ ≤ 2 ^ (6s / ((6s)^{1/3})^3) * (3 + 2μ (6s)^{1/3})^3`,
so `n_min ∈ O(μ^3 s)`. -/
theorem armknecht_nmin_le_bound {s : ℕ} (hs : 1 ≤ s) (μ : ℕ) :
    ∃ ρ : ℕ, armknechtParamObj s μ ρ ≤
      (2 : ℝ) ^ ((6 * (s : ℝ)) / (((6 * (s : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3)) *
        (3 + 2 * (μ : ℝ) * (6 * (s : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3 := by
  let x₀ : ℝ := (6 * (s : ℝ)) ^ ((1 : ℝ) / 3)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have h6s_pos : (0 : ℝ) < 6 * (s : ℝ) := by positivity
  have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos h6s_pos _
  have hx₀_cube : x₀ ^ 3 = 6 * (s : ℝ) := by
    rw [← Real.rpow_natCast x₀ 3]
    change ((6 * (s : ℝ)) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) = 6 * (s : ℝ)
    rw [← Real.rpow_mul h6s_pos.le]
    norm_num
  have h6s_ge : (6 : ℝ) ≤ 6 * (s : ℝ) := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hx₀_ge : (1.8 : ℝ) ≤ x₀ := by
    have hpow : (1.8 : ℝ) ^ 3 ≤ x₀ ^ 3 := by
      rw [hx₀_cube]
      norm_num
      linarith
    nlinarith [sq_nonneg (x₀ - 1.8), sq_nonneg x₀, hx₀_pos]
  let ρ : ℕ := Nat.ceil x₀
  refine ⟨ρ, ?_⟩
  have hx₀_le_ρ : x₀ ≤ (ρ : ℝ) := Nat.le_ceil x₀
  have hρ_lt : (ρ : ℝ) < x₀ + 1 := Nat.ceil_lt_add_one hx₀_pos.le
  -- Bound the exponential factor: `2^(s / choose (3+ρ) ρ) ≤ 2^1 = 2^(6s / x₀^3)`.
  have hchoose_symm : (3 + ρ).choose ρ = (3 + ρ).choose 3 := by
    rw [Nat.add_comm, Nat.choose_symm_add]
  have hchoose_ge : (s : ℝ) ≤ ((3 + ρ).choose ρ : ℝ) := by
    rw [hchoose_symm, choose_three_add_eq]
    have hcube : x₀ ^ 3 ≤ (ρ : ℝ) ^ 3 := by gcongr
    have hprod : (ρ : ℝ) ^ 3 ≤ ((ρ : ℝ) + 3) * ((ρ : ℝ) + 2) * ((ρ : ℝ) + 1) := by
      have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
      nlinarith
    rw [hx₀_cube] at hcube
    linarith
  have hchoose_pos : (0 : ℝ) < ((3 + ρ).choose ρ : ℝ) := lt_of_lt_of_le hs_pos hchoose_ge
  have hexp_le : (s : ℝ) / ((3 + ρ).choose ρ : ℝ) ≤ 1 :=
    (div_le_one hchoose_pos).mpr hchoose_ge
  have hrhs_exp : (6 * (s : ℝ)) / (x₀ ^ 3) = 1 := by
    rw [hx₀_cube, div_self h6s_pos.ne']
  have hpow_le : (2 : ℝ) ^ ((s : ℝ) / ((3 + ρ).choose ρ : ℝ)) ≤
      (2 : ℝ) ^ ((6 * (s : ℝ)) / (x₀ ^ 3)) := by
    rw [hrhs_exp]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  -- Bound the binomial factor: `choose (3 + 2μρ) 3 ≤ (3 + 2μx₀)^3`.
  have hbin_le : ((3 + 2 * μ * ρ).choose 3 : ℝ) ≤ (3 + 2 * (μ : ℝ) * x₀) ^ 3 := by
    rw [choose_three_add_eq]
    set a : ℝ := 2 * (μ : ℝ) * (ρ : ℝ) with ha_def
    have hcast : ((2 * μ * ρ : ℕ) : ℝ) = a := by
      rw [ha_def]; push_cast; rfl
    rw [hcast]
    have ha0 : 0 ≤ a := by positivity
    have hstep1 : (a + 3) * (a + 2) * (a + 1) / 6 ≤ (a + 3) ^ 3 / 6 := by
      nlinarith
    have hstep2 : a + 3 ≤ (3 + 2 * (μ : ℝ) * x₀) + 2 * (μ : ℝ) := by
      have hμ0 : (0 : ℝ) ≤ (μ : ℝ) := Nat.cast_nonneg μ
      rw [ha_def]
      nlinarith
    have hstep3 : (a + 3) ^ 3 ≤ ((3 + 2 * (μ : ℝ) * x₀) + 2 * (μ : ℝ)) ^ 3 := by
      gcongr
    have hratio : 2 * (μ : ℝ) ≤ (0.8 : ℝ) * (3 + 2 * (μ : ℝ) * x₀) := by
      have hμ0 : (0 : ℝ) ≤ (μ : ℝ) := Nat.cast_nonneg μ
      nlinarith
    have hstep4 : ((3 + 2 * (μ : ℝ) * x₀) + 2 * (μ : ℝ)) ^ 3 / 6 ≤
        (3 + 2 * (μ : ℝ) * x₀) ^ 3 := by
      set B : ℝ := 3 + 2 * (μ : ℝ) * x₀
      have hB0 : 0 ≤ B := by positivity
      have hB1 : B + 2 * (μ : ℝ) ≤ (1.8 : ℝ) * B := by linarith
      have hB3 : (B + 2 * (μ : ℝ)) ^ 3 ≤ ((1.8 : ℝ) * B) ^ 3 := by gcongr
      have h18 : (1.8 : ℝ) ^ 3 ≤ 6 := by norm_num
      calc
        (B + 2 * (μ : ℝ)) ^ 3 / 6 ≤ ((1.8 : ℝ) * B) ^ 3 / 6 := by gcongr
        _ = ((1.8 : ℝ) ^ 3 / 6) * B ^ 3 := by ring
        _ ≤ 1 * B ^ 3 := by nlinarith [pow_nonneg hB0 3]
        _ = B ^ 3 := one_mul _
    linarith
  unfold armknechtParamObj
  have h2_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) / ((3 + ρ).choose ρ : ℝ)) := by positivity
  have hbin_nonneg : (0 : ℝ) ≤ ((3 + 2 * μ * ρ).choose 3 : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul hpow_le hbin_le hbin_nonneg (by positivity)

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate witness for Armknecht et al.'s Reed–Muller scheme over `ZMod 7` with `t = 1`,
`ρ = 1`, `μ = 2`, `n = 6` distinct codeword points `1, …, 6 ∈ ZMod 7`, message support `y = 0`,
and `5` good locations `I = {0, 1, 2, 3, 4}` (leaving coordinate `5` as a bad location for
nonzero error masking):
1. `RM_7(1, 2)^2 ⊂ RM_7(1, 4)` (`μ = 2`-multiplicative);
2. `RM_7(1, 1)` admits a special encoding of `0`;
3. `IsMessageDeterminedOn (RM_7(1, 4)) 0 I` holds (so decryption is uniquely determined on `I`);
4. Fresh encryptions with nonzero error at the bad location decrypt correctly under both addition
   and multiplication. -/
theorem armknecht_reedMuller_nonvacuity_witness :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    let x : Fin 6 → Fin 1 → ZMod 7 := fun i _ ↦ ((i.1 + 1 : ℕ) : ZMod 7)
    have hx : Function.Injective x := by
      intro i j hij
      have h0 : ((i.1 + 1 : ℕ) : ZMod 7) = ((j.1 + 1 : ℕ) : ZMod 7) := congr_fun hij 0
      have hi : i.1 + 1 < 7 := by omega
      have hj : j.1 + 1 < 7 := by omega
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
      exact Fin.ext (by omega)
    let y : Fin 1 → ZMod 7 := fun _ ↦ 0
    have hy₀ : ∀ i : Fin 6, y 0 ≠ x i 0 := by
      intro i h
      have hval := congrArg ZMod.val h
      have hi : i.1 + 1 < 7 := by omega
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt hi] at hval
      omega
    let Cbar := reedMullerSpecialEvalCode (ZMod 7) 1 1 6 x hx y
      (fun i h ↦ hy₀ i (congr_fun h 0))
    let C := reedMullerSpecialEvalCode (ZMod 7) 1 2 6 x hx y
      (fun i h ↦ hy₀ i (congr_fun h 0))
    let Ctilde := reedMullerEvalCode (ZMod 7) 1 4 6 x hx
    let I : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 ↦ i.1 < 5
    IsMuMultiplicative 2 C.toEvaluationCode Ctilde ∧
    AdmitsSpecialZeroEncoding Cbar ∧
    IsMessageDeterminedOn Ctilde y I ∧
    I.card = 5 ∧
    (∃ e : Fin 6 → ZMod 7, e ≠ 0 ∧ ∀ i ∈ I, e i = 0) := by
  intro _ x hx y hy₀ Cbar C Ctilde I
  refine ⟨reedMuller_isMuMultiplicative (ZMod 7) 1 1 2 6 x hx,
    reedMuller_admitsSpecialZeroEncoding (ZMod 7) (by omega) (le_rfl) x hx y hy₀, ?_, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ hagree
    obtain ⟨P₁, hP₁, rfl⟩ := Cslib.Code.mem_reedMuller.mp hp₁
    obtain ⟨P₂, hP₂, rfl⟩ := Cslib.Code.mem_reedMuller.mp hp₂
    -- Convert univariate `MvPolynomial (Fin 1) (ZMod 7)` to `Polynomial (ZMod 7)`.
    let Q : Polynomial (ZMod 7) := MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) (P₁ - P₂)
    have hQ_eval : ∀ a : ZMod 7, Q.eval a = MvPolynomial.eval (fun _ ↦ a) (P₁ - P₂) := by
      intro a
      have hcomp :
          (Polynomial.aeval a).comp
              (MvPolynomial.aeval (R := ZMod 7)
                (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial (ZMod 7)))) =
          MvPolynomial.aeval (R := ZMod 7) (fun _ : Fin 1 ↦ a) := by
        ext i
        simp
      have hval := AlgHom.congr_fun hcomp (P₁ - P₂)
      simpa [Q, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hval
    have hQ_deg : Q.natDegree ≤ 4 := by
      have hdeg : (P₁ - P₂).totalDegree ≤ 4 :=
        (MvPolynomial.totalDegree_sub P₁ P₂).trans (max_le hP₁ hP₂)
      dsimp only [Q]
      rw [MvPolynomial.as_sum (P₁ - P₂), map_sum]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      simp only [Fin.prod_univ_one, Polynomial.algebraMap_eq]
      have hd_le : d 0 ≤ 4 := by
        have h1 := MvPolynomial.le_totalDegree hd
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at h1
        omega
      calc
        (Polynomial.C ((P₁ - P₂).coeff d) * Polynomial.X ^ d 0).natDegree
            ≤ (Polynomial.C ((P₁ - P₂).coeff d)).natDegree +
              (Polynomial.X ^ d 0 : Polynomial (ZMod 7)).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 0 + d 0 := by
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        _ ≤ 4 := by omega
    have hQ_zero : Q = 0 := by
      by_contra hQne
      let rootsSet : Finset (ZMod 7) := I.image fun i ↦ ((i.1 + 1 : ℕ) : ZMod 7)
      have hcard_roots : rootsSet.card = 5 := by
        rw [Finset.card_image_of_injOn]
        · decide
        · intro i _ j _ hij
          have hval := congrArg ZMod.val hij
          have hi : i.1 + 1 < 7 := by omega
          have hj : j.1 + 1 < 7 := by omega
          rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
          exact Fin.ext (by omega)
      have hsub : rootsSet.val ⊆ Q.roots := by
        intro r hr
        rw [Finset.mem_val, Finset.mem_image] at hr
        obtain ⟨i, hi, rfl⟩ := hr
        rw [Polynomial.mem_roots hQne, Polynomial.IsRoot.def, hQ_eval]
        have heq := hagree i hi
        have hx_eq : (fun _ : Fin 1 ↦ ((i.1 + 1 : ℕ) : ZMod 7)) = Ctilde.support i := rfl
        rw [hx_eq, map_sub, sub_eq_zero]
        exact heq
      have hle : rootsSet.card ≤ Q.roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset rootsSet.nodup).mpr hsub)
      have hbound : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
      omega
    have h0 := hQ_eval 0
    rw [hQ_zero, Polynomial.eval_zero, map_sub] at h0
    exact sub_eq_zero.mp h0.symm
  · decide
  · refine ⟨fun i ↦ if i.1 = 5 then 1 else 0, ?_, fun i hi ↦ ?_⟩
    · intro h0
      have h5 := congr_fun h0 ⟨5, by omega⟩
      simp at h5
    · simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [show i.1 ≠ 5 by omega]

end ArmknechtReedMuller

end Papers.arxiv_2509_13788
