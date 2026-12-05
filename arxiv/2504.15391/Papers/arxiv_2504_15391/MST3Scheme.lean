module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh, "MST3
   Encryption improvement with three-parameter group of Hermitian function field",
   arXiv:2504.15391, https://arxiv.org/abs/2504.15391. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.PKE.ExplicitCoin
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2504_15391.ThreeParamGroup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.CharP.Lemmas

/-!
# Three-parameter Hermitian MST3 cryptosystem, PKE correctness, and security analysis

This module formalizes the MST3 public-key encryption scheme over the three-parameter Hermitian
extension group `HermitianExtGroup K p n` from Gennady Khalimov and Yevgen Kotukh, *"MST3
Encryption improvement with three-parameter group of Hermitian function field"*
(`arXiv:2504.15391`, Sections "KEY GENERATION", "ENCRYPTION", "COMPUTATIONAL VALIDATION"
Steps 12–18, and "SECURITY ANALYSIS"), instantiates it on the canonical `CslibFrontier`
public-key encryption interfaces `Cslib.Crypto.Protocols.ExplicitCoinPKE` and
`Cslib.Crypto.PKE`, and formalizes the security search-space bounds.

## Formalization note on `f₁`, `f₂`, and `y₃`, `y₄`

Steps 6 and 8 of `arXiv:2504.15391` describe `f₁(S(w₁, w₂, w₂^{q+1}/2)) = S(1, w₂, w₂^{q+1}/2)`
and `f₂(S(w₁, w₂, w₂^{q+1}/2)) = S(1, 0, w₂)` as group homomorphisms, and the Encryption section
writes `y₃ = f₁(w₁'(Q₁))`, `y₄ = f₂(w₂'(Q₂))`. As proved in
`HermitianExtGroup.hom_hermitianSubgroup_to_unitriangular_eq_one`, every group homomorphism
`H(P_∞) →* G₁` is trivial, so `f₁` and `f₂` are not group homomorphisms; moreover, evaluating
literal `f₁(w₁'(Q₁))` and `f₂(w₂'(Q₂))` breaks decryption
(`exists_mst3Decrypt_encryptLiteral_ne`).

By contrast, Step 11 of the paper's own numerical validation evaluates the **componentwise-mapped
cover products** `y₃ = ∏_k f₁(w_{k, Q_{k(1)}})` and `y₄ = ∏_k f₂(w_{k, Q_{k(2)}})`. Under this
componentwise-mapped cover evaluation, phased decryption is algebraically exact for all valid
keys, tame logarithmic signatures, messages, and coins (`mst3Decrypt_encrypt`), yielding a
`0`-correct `ExplicitCoinPKE` (`mst3ExplicitCoinPKE_deltaCorrect_zero`).

## Main definitions

* `Papers.arxiv_2504_15391.CoverIndex`, `mixedRadixVal`: mixed-radix indexing of covers of
  type `(r₁, …, r_s)`.
* `Papers.arxiv_2504_15391.Cover`: factored group cover with ordered evaluation `Cover.eval`,
  componentwise mapping `Cover.map`, pointwise product `Cover.pointwiseMul`, and telescoping
  conjugation `Cover.conjugate`.
* `Papers.arxiv_2504_15391.TameAddLogSig`: tame additive logarithmic signature over `(K, +)`.
* `Papers.arxiv_2504_15391.mst3MapF1`, `mst3MapF2`: the Step 6 and Step 8 coordinate maps.
* `Papers.arxiv_2504_15391.MST3KeySetup`, `MST3PublicKey`, `MST3SecretKey`, `MST3Ciphertext`:
  key generation, public/secret keys, and ciphertexts.
* `Papers.arxiv_2504_15391.mst3Encrypt`, `mst3Decrypt`: encryption and two-phase decryption.
* `Papers.arxiv_2504_15391.mst3ExplicitCoinPKE`: `Cslib.Crypto.Protocols.ExplicitCoinPKE`
  instantiation of the scheme.

## Main results

* `Papers.arxiv_2504_15391.Cover.eval_conjugate`: telescoping identity
  `(A.conjugate τ).eval q = (τ 0)⁻¹ * A.eval q * τ (Fin.last s)`.
* `Papers.arxiv_2504_15391.mst3Decrypt_encrypt`: exact two-phase decryption correctness for
  every valid key setup, message `x`, and coins `(Q₁, Q₂)`.
* `Papers.arxiv_2504_15391.mst3ExplicitCoinPKE_toPKE_correct` and
  `mst3ExplicitCoinPKE_deltaCorrect_zero`: `Cslib.Crypto.PKE.Correct` and `DeltaCorrect 0`.
* `Papers.arxiv_2504_15391.card_coinSpace`, `card_tauParamSpace`,
  `recover_message_from_coins`, and `mst3ExplicitCoinPKE_gammaSpread`: security analysis bounds.
* `Papers.arxiv_2504_15391.exists_mst3Decrypt_encryptLiteral_ne`: disproof of decryption
  correctness under literal `y₃ = f₁(w₁'(Q₁))`, `y₄ = f₂(w₂'(Q₂))` evaluation.
-/

public section

namespace Papers.arxiv_2504_15391

section CoversAndSignatures

/-- Dependent index tuple `(Q_0, …, Q_{s-1})` for a cover of type `r : Fin s → ℕ`. -/
abbrev CoverIndex {s : ℕ} (r : Fin s → ℕ) : Type :=
  ∀ k : Fin s, Fin (r k)

/-- Little-endian mixed-radix integer value `∑_k Q_k · ∏_{j < k} r_j`, matching
`arXiv:2504.15391`, lines 302 and 308 (e.g. `(1, 5, 1)` for `(27, 9, 3)` evaluates to
`1 + 5 · 27 + 1 · 243 = 379`). -/
@[expose] def mixedRadixVal {s : ℕ} (r : Fin s → ℕ) (q : CoverIndex r) : ℕ :=
  ∑ k : Fin s, (q k).1 * ∏ j ∈ Finset.univ.filter (fun j : Fin s ↦ j < k), r j

/-- The mixed-radix value strictly lies below `∏ k, r k`. -/
theorem mixedRadixVal_lt {s : ℕ} (r : Fin s → ℕ) (q : CoverIndex r) :
    mixedRadixVal r q < ∏ k : Fin s, r k := by
  induction s with
  | zero => simp [mixedRadixVal]
  | succ m ih =>
    rw [mixedRadixVal, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hprev : ∑ i : Fin m, (q i.castSucc).1 *
        ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j < i.castSucc), r j =
        mixedRadixVal (fun i : Fin m ↦ r i.castSucc) (fun i ↦ q i.castSucc) := by
      rw [mixedRadixVal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      refine Finset.prod_bij (fun j hj ↦
          ⟨j.1, lt_trans (Finset.mem_filter.mp hj).2 i.2⟩) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨j.castSucc, by simp [Fin.castSucc_lt_castSucc_iff, hj], rfl⟩
      · intro _ _; rfl
    have hlast : ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j < Fin.last m), r j =
        ∏ i : Fin m, r i.castSucc := by
      refine Finset.prod_bij (fun j hj ↦
          ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro i _
        exact ⟨i.castSucc, by simp [Fin.castSucc_lt_last], rfl⟩
      · intro _ _; rfl
    rw [hprev, hlast]
    have hih := ih (fun i ↦ r i.castSucc) (fun i ↦ q i.castSucc)
    have hq_last : (q (Fin.last m)).1 + 1 ≤ r (Fin.last m) := (q (Fin.last m)).2
    have hmul := Nat.mul_le_mul_right (∏ i : Fin m, r i.castSucc) hq_last
    rw [add_mul, one_mul] at hmul
    rw [mul_comm (∏ i : Fin m, r i.castSucc)]
    omega

/-- `mixedRadixVal` is injective on `CoverIndex r`. -/
theorem mixedRadixVal_injective {s : ℕ} (r : Fin s → ℕ) :
    Function.Injective (mixedRadixVal r) := by
  induction s with
  | zero => intro q₁ q₂ _; funext i; exact Fin.elim0 i
  | succ m ih =>
    intro q₁ q₂ heq
    have hdecomp : ∀ q : CoverIndex r, mixedRadixVal r q =
        mixedRadixVal (fun i : Fin m ↦ r i.castSucc) (fun i ↦ q i.castSucc) +
          (q (Fin.last m)).1 * ∏ i : Fin m, r i.castSucc := by
      intro q
      rw [mixedRadixVal, Fin.sum_univ_castSucc]
      have hprev : ∑ i : Fin m, (q i.castSucc).1 *
          ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j < i.castSucc), r j =
          mixedRadixVal (fun i : Fin m ↦ r i.castSucc) (fun i ↦ q i.castSucc) := by
        rw [mixedRadixVal]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        refine Finset.prod_bij (fun j hj ↦
            ⟨j.1, lt_trans (Finset.mem_filter.mp hj).2 i.2⟩) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj
        · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨j.castSucc, by simp [Fin.castSucc_lt_castSucc_iff, hj], rfl⟩
        · intro _ _; rfl
      have hlast : ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j < Fin.last m), r j =
          ∏ i : Fin m, r i.castSucc := by
        refine Finset.prod_bij (fun j hj ↦
            ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro i _
          exact ⟨i.castSucc, by simp [Fin.castSucc_lt_last], rfl⟩
        · intro _ _; rfl
      rw [hprev, hlast]
    rw [hdecomp q₁, hdecomp q₂] at heq
    set P := ∏ i : Fin m, r i.castSucc
    have hlt₁ : mixedRadixVal (fun i : Fin m ↦ r i.castSucc) (fun i ↦ q₁ i.castSucc) < P :=
      mixedRadixVal_lt _ _
    have hlt₂ : mixedRadixVal (fun i : Fin m ↦ r i.castSucc) (fun i ↦ q₂ i.castSucc) < P :=
      mixedRadixVal_lt _ _
    have hP_pos : 0 < P := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt₁
    have hlast_eq : (q₁ (Fin.last m)).1 = (q₂ (Fin.last m)).1 := by
      have hdiv := congrArg (· / P) heq
      rw [Nat.add_mul_div_right _ _ hP_pos, Nat.add_mul_div_right _ _ hP_pos,
        Nat.div_eq_of_lt hlt₁, Nat.div_eq_of_lt hlt₂, zero_add, zero_add] at hdiv
      exact hdiv
    have hinit_val : mixedRadixVal (fun i : Fin m ↦ r i.castSucc) (fun i ↦ q₁ i.castSucc) =
        mixedRadixVal (fun i : Fin m ↦ r i.castSucc) (fun i ↦ q₂ i.castSucc) := by
      rw [hlast_eq] at heq
      exact Nat.add_right_cancel heq
    have hinit_eq := ih (fun i : Fin m ↦ r i.castSucc) hinit_val
    funext k
    refine Fin.lastCases (Fin.ext hlast_eq) (fun i ↦ congrFun hinit_eq i) k

/-- Mixed-radix bijection `CoverIndex r ≃ Fin (∏ k, r k)`. -/
noncomputable def mixedRadixEquiv {s : ℕ} (r : Fin s → ℕ) :
    CoverIndex r ≃ Fin (∏ k : Fin s, r k) :=
  Equiv.ofBijective (fun q ↦ ⟨mixedRadixVal r q, mixedRadixVal_lt r q⟩) <| by
    have hinj : Function.Injective (fun q : CoverIndex r ↦
        (⟨mixedRadixVal r q, mixedRadixVal_lt r q⟩ : Fin (∏ k : Fin s, r k))) :=
      fun _ _ h ↦ mixedRadixVal_injective r (congrArg Fin.val h)
    refine ⟨hinj, (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩ |>.2⟩
    simp [CoverIndex, Fintype.card_pi]

/-- A factored cover `A = [A_0, …, A_{s-1}]` of type `r : Fin s → ℕ` in a carrier `G`. -/
@[ext]
structure Cover (G : Type*) {s : ℕ} (r : Fin s → ℕ) where
  /-- The `k`-th block `A_k : Fin (r k) → G`. -/
  entry : ∀ k : Fin s, Fin (r k) → G

namespace Cover

/-- Ordered left-to-right product evaluation `A'(Q) = ∏_{k=0}^{s-1} A_{k, Q_k}`. -/
def eval {G : Type*} [Monoid G] {s : ℕ} {r : Fin s → ℕ}
    (A : Cover G r) (q : CoverIndex r) : G :=
  (List.ofFn fun k : Fin s ↦ A.entry k (q k)).prod

theorem eval_eq_list_prod {G : Type*} [Monoid G] {s : ℕ} {r : Fin s → ℕ}
    (A : Cover G r) (q : CoverIndex r) :
    A.eval q = (List.ofFn fun k : Fin s ↦ A.entry k (q k)).prod := by rfl

/-- Componentwise map of a cover along any function `f : G → H` (not required to be a group
homomorphism). -/
def map {G H : Type*} {s : ℕ} {r : Fin s → ℕ} (f : G → H) (A : Cover G r) : Cover H r where
  entry k j := f (A.entry k j)

@[simp]
theorem map_entry {G H : Type*} {s : ℕ} {r : Fin s → ℕ} (f : G → H) (A : Cover G r)
    (k : Fin s) (j : Fin (r k)) : (A.map f).entry k j = f (A.entry k j) := by rfl

/-- Pointwise multiplication of two covers of the same type:
`(A ⋆ B)_{k, j} = A_{k, j} · B_{k, j}`. -/
def pointwiseMul {G : Type*} [Mul G] {s : ℕ} {r : Fin s → ℕ}
    (A B : Cover G r) : Cover G r where
  entry k j := A.entry k j * B.entry k j

@[simp]
theorem pointwiseMul_entry {G : Type*} [Mul G] {s : ℕ} {r : Fin s → ℕ}
    (A B : Cover G r) (k : Fin s) (j : Fin (r k)) :
    (A.pointwiseMul B).entry k j = A.entry k j * B.entry k j := by rfl

/-- Telescoping conjugation of a cover by chaining elements `τ : Fin (s + 1) → G`:
`(A.conjugate τ)_{k, j} = τ_k⁻¹ · A_{k, j} · τ_{k+1}` (`arXiv:2504.15391`, Steps 7 & 9). -/
def conjugate {G : Type*} [Group G] {s : ℕ} {r : Fin s → ℕ}
    (A : Cover G r) (τ : Fin (s + 1) → G) : Cover G r where
  entry k j := (τ k.castSucc)⁻¹ * A.entry k j * τ k.succ

@[simp]
theorem conjugate_entry {G : Type*} [Group G] {s : ℕ} {r : Fin s → ℕ}
    (A : Cover G r) (τ : Fin (s + 1) → G) (k : Fin s) (j : Fin (r k)) :
    (A.conjugate τ).entry k j = (τ k.castSucc)⁻¹ * A.entry k j * τ k.succ := by rfl

/-- Helper telescoping product identity on arbitrary vectors `a : Fin s → G`. -/
private theorem list_prod_conjugate {G : Type*} [Group G] :
    ∀ {s : ℕ} (a : Fin s → G) (τ : Fin (s + 1) → G),
      (List.ofFn fun k : Fin s ↦ (τ k.castSucc)⁻¹ * a k * τ k.succ).prod =
        (τ 0)⁻¹ * (List.ofFn a).prod * τ (Fin.last s)
  | 0, _, τ => by simp
  | m + 1, a, τ => by
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
    have hih := list_prod_conjugate (fun k : Fin m ↦ a k.succ) (fun k : Fin (m + 1) ↦ τ k.succ)
    have hfn : (fun k : Fin m ↦ (τ k.succ.castSucc)⁻¹ * a k.succ * τ k.succ.succ) =
        (fun k : Fin m ↦ (τ k.castSucc.succ)⁻¹ * a k.succ * τ k.succ.succ) := by
      funext k; rfl
    rw [hfn, hih]
    have h0 : (Fin.castSucc (0 : Fin (m + 1))) = 0 := rfl
    have h1 : (Fin.succ (0 : Fin (m + 1))) = Fin.succ 0 := rfl
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [h0, hlast]
    group

/-- **Telescoping identity for conjugated covers**:
`(A.conjugate τ).eval q = (τ 0)⁻¹ * A.eval q * τ (Fin.last s)`. -/
theorem eval_conjugate {G : Type*} [Group G] {s : ℕ} {r : Fin s → ℕ}
    (A : Cover G r) (τ : Fin (s + 1) → G) (q : CoverIndex r) :
    (A.conjugate τ).eval q = (τ 0)⁻¹ * A.eval q * τ (Fin.last s) :=
  list_prod_conjugate (fun k ↦ A.entry k (q k)) τ

end Cover

/-- A **tame additive logarithmic signature** of type `r : Fin s → ℕ` in `(K, +)`
(`arXiv:2504.15391`, Steps 1–2, 13, 17): an array of blocks `entry k : Fin (r k) → K` together
with an explicit factorization algorithm `factor` inverting the block sum `∑_k entry k (q k)`. -/
@[ext]
structure TameAddLogSig (K : Type*) [AddCommMonoid K] {s : ℕ} (r : Fin s → ℕ) where
  /-- The `k`-th block of `r k` elements in `K`. -/
  entry : ∀ k : Fin s, Fin (r k) → K
  /-- Explicit factorization algorithm inverting `eval`. -/
  factor : K → Option (CoverIndex r)
  /-- Factorization recovers every index tuple `q` from its block sum. -/
  factor_eval : ∀ q : CoverIndex r, factor (∑ k : Fin s, entry k (q k)) = some q

namespace TameAddLogSig

variable {K : Type*} [AddCommMonoid K] {s : ℕ} {r : Fin s → ℕ}

/-- Block-sum evaluation of an additive logarithmic signature. -/
def eval (v : TameAddLogSig K r) (q : CoverIndex r) : K :=
  ∑ k : Fin s, v.entry k (q k)

theorem eval_eq (v : TameAddLogSig K r) (q : CoverIndex r) :
    v.eval q = ∑ k : Fin s, v.entry k (q k) := by rfl

theorem eval_injective (v : TameAddLogSig K r) : Function.Injective v.eval := by
  intro q₁ q₂ h
  have h1 := v.factor_eval q₁
  have h2 := v.factor_eval q₂
  change v.factor (v.eval q₁) = some q₁ at h1
  change v.factor (v.eval q₂) = some q₂ at h2
  rw [h, h2] at h1
  exact Option.some.inj h1.symm

/-- When `∏ k, r k = Fintype.card K`, a tame additive logarithmic signature is a bijection
`CoverIndex r → K` (a full logarithmic signature of `(K, +)`). -/
theorem eval_bijective_of_card [Fintype K] (v : TameAddLogSig K r)
    (hcard : ∏ k : Fin s, r k = Fintype.card K) : Function.Bijective v.eval := by
  refine ⟨v.eval_injective, (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨v.eval_injective, ?_⟩ |>.2⟩
  simpa [CoverIndex, Fintype.card_pi] using hcard

end TameAddLogSig

end CoversAndSignatures

section MST3Cryptosystem

variable {K : Type*} [Field K] {p n : ℕ} [ExpChar K p]

/-- Step 6 coordinate map `f₁(S(w₁, w₂, w₃)) = S(1, w₂, w₂ ^ (q + 1) / 2)`
(`arXiv:2504.15391`, line 123). -/
def mst3MapF1 (g : HermitianExtGroup K p n) : HermitianExtGroup K p n :=
  ⟨1, g.beta, g.beta ^ (p ^ n + 1) / 2⟩

/-- Step 8 coordinate map `f₂(S(w₁, w₂, w₃)) = S(1, 0, w₂)` (`arXiv:2504.15391`, line 129). -/
def mst3MapF2 (g : HermitianExtGroup K p n) : HermitianExtGroup K p n :=
  ⟨1, 0, g.beta⟩

omit [ExpChar K p] in
@[simp]
theorem mst3MapF1_alpha (g : HermitianExtGroup K p n) : (mst3MapF1 g).alpha = 1 := by rfl

omit [ExpChar K p] in
@[simp]
theorem mst3MapF1_beta (g : HermitianExtGroup K p n) : (mst3MapF1 g).beta = g.beta := by rfl

omit [ExpChar K p] in
@[simp]
theorem mst3MapF1_gamma (g : HermitianExtGroup K p n) :
    (mst3MapF1 g).gamma = g.beta ^ (p ^ n + 1) / 2 := by rfl

omit [ExpChar K p] in
@[simp]
theorem mst3MapF2_alpha (g : HermitianExtGroup K p n) : (mst3MapF2 g).alpha = 1 := by rfl

omit [ExpChar K p] in
@[simp]
theorem mst3MapF2_beta (g : HermitianExtGroup K p n) : (mst3MapF2 g).beta = 0 := by rfl

omit [ExpChar K p] in
@[simp]
theorem mst3MapF2_gamma (g : HermitianExtGroup K p n) : (mst3MapF2 g).gamma = g.beta := by rfl

/-- Every element in the image of `mst3MapF1` lies in `G₁`. -/
theorem mst3MapF1_mem_unitriangular (g : HermitianExtGroup K p n) :
    mst3MapF1 g ∈ HermitianExtGroup.unitriangularSubgroup K p n :=
  HermitianExtGroup.mem_unitriangularSubgroup_iff.mpr (by rfl)

/-- Every element in the image of `mst3MapF2` lies in `Z₀`. -/
theorem mst3MapF2_mem_centerG1 (g : HermitianExtGroup K p n) :
    mst3MapF2 g ∈ HermitianExtGroup.centerG1Subgroup K p n :=
  HermitianExtGroup.mem_centerG1Subgroup_iff.mpr ⟨by rfl, by rfl⟩

end MST3Cryptosystem

/-- Key-generation data for the three-parameter Hermitian MST3 cryptosystem
(`arXiv:2504.15391`, Steps 1–5, lines 110–120). -/
structure MST3KeySetup (K : Type*) [Field K] (p n : ℕ) [ExpChar K p]
    {s₁ s₂ : ℕ} (r₁ : Fin s₁ → ℕ) (r₂ : Fin s₂ → ℕ) where
  /-- First tame additive logarithmic signature `v_(1)` for the `β`-coordinate (Step 1). -/
  v₁ : TameAddLogSig K r₁
  /-- Second tame additive logarithmic signature `v_(2)` for the `γ`-coordinate (Step 2). -/
  v₂ : TameAddLogSig K r₂
  /-- First random cover `w_(1)` of type `r₁` (Step 3). -/
  w₁ : Cover (HermitianExtGroup K p n) r₁
  /-- Second random cover `w_(2)` of type `r₂` (Step 4). -/
  w₂ : Cover (HermitianExtGroup K p n) r₂
  /-- First chaining sequence `τ_{0(1)}, …, τ_{s(1)}` (Step 5). -/
  tau₁ : Fin (s₁ + 1) → HermitianExtGroup K p n
  /-- Second chaining sequence `τ_{0(2)}, …, τ_{s(2)}` (Step 5). -/
  tau₂ : Fin (s₂ + 1) → HermitianExtGroup K p n
  /-- Phase-linking condition `τ_{s(1)} = τ_{0(2)}` (Step 5, line 119). -/
  tau_link : tau₁ (Fin.last s₁) = tau₂ 0

/-- Public key `[w₁, w₂, g₁, g₂]` (together with fixed maps `f₁, f₂`) of the three-parameter
Hermitian MST3 cryptosystem (`arXiv:2504.15391`, line 132). -/
structure MST3PublicKey (K : Type*) [Field K] (p n : ℕ) [ExpChar K p]
    {s₁ s₂ : ℕ} (r₁ : Fin s₁ → ℕ) (r₂ : Fin s₂ → ℕ) where
  /-- First public random cover `w_(1)`. -/
  w₁ : Cover (HermitianExtGroup K p n) r₁
  /-- Second public random cover `w_(2)`. -/
  w₂ : Cover (HermitianExtGroup K p n) r₂
  /-- First derived public cover `g_(1)` (Step 7). -/
  g₁ : Cover (HermitianExtGroup K p n) r₁
  /-- Second derived public cover `g_(2)` (Step 9). -/
  g₂ : Cover (HermitianExtGroup K p n) r₂

/-- Secret key `[v₁, v₂, (τ_{0(1)}, τ_{0(2)}, τ_{s(2)})]` together with the public covers needed
during phased decryption (`arXiv:2504.15391`, line 132, Steps 12–18). -/
structure MST3SecretKey (K : Type*) [Field K] (p n : ℕ) [ExpChar K p]
    {s₁ s₂ : ℕ} (r₁ : Fin s₁ → ℕ) (r₂ : Fin s₂ → ℕ) where
  /-- First secret tame logarithmic signature `v_(1)`. -/
  v₁ : TameAddLogSig K r₁
  /-- Second secret tame logarithmic signature `v_(2)`. -/
  v₂ : TameAddLogSig K r₂
  /-- Initial chaining element `τ_{0(1)}`. -/
  tau₁₀ : HermitianExtGroup K p n
  /-- Phase-2 chaining element `τ_{0(2)} = τ_{s(1)}`. -/
  tau₂₀ : HermitianExtGroup K p n
  /-- Final chaining element `τ_{s(2)}`. -/
  tau₂Last : HermitianExtGroup K p n
  /-- Public key bundled for decryption (`g₁`, `w₁`, `w₂`). -/
  pk : MST3PublicKey K p n r₁ r₂

/-- Ciphertext `(y₁, y₂, y₃, y₄)` of the three-parameter Hermitian MST3 cryptosystem
(`arXiv:2504.15391`, line 153). -/
@[ext]
structure MST3Ciphertext (K : Type*) [Field K] (p n : ℕ) where
  /-- Masked message `y₁ = w₁'(Q₁) · w₂'(Q₂) · x`. -/
  y₁ : HermitianExtGroup K p n
  /-- Combined cover image `y₂ = g₁'(Q₁) · g₂'(Q₂)`. -/
  y₂ : HermitianExtGroup K p n
  /-- Phase-1 de-encapsulation component `y₃ = ∏_k f₁(w_{k, Q_{k(1)}})`. -/
  y₃ : HermitianExtGroup K p n
  /-- Phase-2 de-encapsulation component `y₄ = ∏_k f₂(w_{k, Q_{k(2)}})`. -/
  y₄ : HermitianExtGroup K p n
deriving DecidableEq

section MST3Cryptosystem

variable {K : Type*} [Field K] {p n : ℕ} [ExpChar K p]

namespace MST3KeySetup

variable {s₁ s₂ : ℕ} {r₁ : Fin s₁ → ℕ} {r₂ : Fin s₂ → ℕ}

/-- Group embedding of `v_(1)`: `S(1, v_{kn(1)}, v_{kn(1)} ^ (q + 1) / 2)` (Step 1). -/
def v₁Group (S : MST3KeySetup K p n r₁ r₂) : Cover (HermitianExtGroup K p n) r₁ where
  entry k j := ⟨1, S.v₁.entry k j, S.v₁.entry k j ^ (p ^ n + 1) / 2⟩

/-- Group embedding of `v_(2)`: `S(1, 0, v_{kn(2)})` (Step 2). -/
def v₂Group (S : MST3KeySetup K p n r₁ r₂) : Cover (HermitianExtGroup K p n) r₂ where
  entry k j := ⟨1, 0, S.v₂.entry k j⟩

/-- Derived public cover `g_(1)` (Step 7, line 126):
`g_{kn(1)} = τ_{(k-1)(1)}⁻¹ · f₁(w_{kn(1)}) · v_{kn(1)} · τ_{k(1)}`. -/
def g₁ (S : MST3KeySetup K p n r₁ r₂) : Cover (HermitianExtGroup K p n) r₁ :=
  ((S.w₁.map mst3MapF1).pointwiseMul S.v₁Group).conjugate S.tau₁

/-- Derived public cover `g_(2)` (Step 9, line 130):
`g_{kn(2)} = τ_{(k-1)(2)}⁻¹ · f₂(w_{kn(2)}) · v_{kn(2)} · τ_{k(2)}`. -/
def g₂ (S : MST3KeySetup K p n r₁ r₂) : Cover (HermitianExtGroup K p n) r₂ :=
  ((S.w₂.map mst3MapF2).pointwiseMul S.v₂Group).conjugate S.tau₂

@[simp]
theorem g₁_entry (S : MST3KeySetup K p n r₁ r₂) (k : Fin s₁) (j : Fin (r₁ k)) :
    S.g₁.entry k j = (S.tau₁ k.castSucc)⁻¹ *
      (mst3MapF1 (S.w₁.entry k j) *
        ⟨1, S.v₁.entry k j, S.v₁.entry k j ^ (p ^ n + 1) / 2⟩) * S.tau₁ k.succ := by rfl

@[simp]
theorem g₂_entry (S : MST3KeySetup K p n r₁ r₂) (k : Fin s₂) (j : Fin (r₂ k)) :
    S.g₂.entry k j = (S.tau₂ k.castSucc)⁻¹ *
      (mst3MapF2 (S.w₂.entry k j) * ⟨1, 0, S.v₂.entry k j⟩) * S.tau₂ k.succ := by rfl

/-- Derived public key from a key setup. -/
def publicKey (S : MST3KeySetup K p n r₁ r₂) : MST3PublicKey K p n r₁ r₂ where
  w₁ := S.w₁
  w₂ := S.w₂
  g₁ := S.g₁
  g₂ := S.g₂

@[simp] theorem publicKey_w₁ (S : MST3KeySetup K p n r₁ r₂) : S.publicKey.w₁ = S.w₁ := by rfl

@[simp] theorem publicKey_w₂ (S : MST3KeySetup K p n r₁ r₂) : S.publicKey.w₂ = S.w₂ := by rfl

@[simp] theorem publicKey_g₁ (S : MST3KeySetup K p n r₁ r₂) : S.publicKey.g₁ = S.g₁ := by rfl

@[simp] theorem publicKey_g₂ (S : MST3KeySetup K p n r₁ r₂) : S.publicKey.g₂ = S.g₂ := by rfl

/-- Derived secret key from a key setup. -/
def secretKey (S : MST3KeySetup K p n r₁ r₂) : MST3SecretKey K p n r₁ r₂ where
  v₁ := S.v₁
  v₂ := S.v₂
  tau₁₀ := S.tau₁ 0
  tau₂₀ := S.tau₂ 0
  tau₂Last := S.tau₂ (Fin.last s₂)
  pk := S.publicKey

@[simp]
theorem secretKey_tau₁₀ (S : MST3KeySetup K p n r₁ r₂) :
    S.secretKey.tau₁₀ = S.tau₁ 0 := by rfl

@[simp]
theorem secretKey_tau₂₀ (S : MST3KeySetup K p n r₁ r₂) :
    S.secretKey.tau₂₀ = S.tau₂ 0 := by rfl

@[simp]
theorem secretKey_tau₂Last (S : MST3KeySetup K p n r₁ r₂) :
    S.secretKey.tau₂Last = S.tau₂ (Fin.last s₂) := by rfl

end MST3KeySetup

variable {s₁ s₂ : ℕ} {r₁ : Fin s₁ → ℕ} {r₂ : Fin s₂ → ℕ}

/-- **Encryption algorithm** (`arXiv:2504.15391`, lines 136–153 & Step 11, lines 319–328),
using the componentwise-mapped cover products `y₃ = (w₁.map f₁).eval Q₁` and
`y₄ = (w₂.map f₂).eval Q₂` that match Step 11's numerical calculation and guarantee exact
decryption. -/
def mst3Encrypt (pk : MST3PublicKey K p n r₁ r₂) (x : HermitianExtGroup K p n)
    (Q : CoverIndex r₁ × CoverIndex r₂) : MST3Ciphertext K p n where
  y₁ := pk.w₁.eval Q.1 * pk.w₂.eval Q.2 * x
  y₂ := pk.g₁.eval Q.1 * pk.g₂.eval Q.2
  y₃ := (pk.w₁.map mst3MapF1).eval Q.1
  y₄ := (pk.w₂.map mst3MapF2).eval Q.2

@[simp]
theorem mst3Encrypt_y₁ (pk : MST3PublicKey K p n r₁ r₂) (x : HermitianExtGroup K p n)
    (Q : CoverIndex r₁ × CoverIndex r₂) :
    (mst3Encrypt pk x Q).y₁ = pk.w₁.eval Q.1 * pk.w₂.eval Q.2 * x := by rfl

@[simp]
theorem mst3Encrypt_y₂ (pk : MST3PublicKey K p n r₁ r₂) (x : HermitianExtGroup K p n)
    (Q : CoverIndex r₁ × CoverIndex r₂) :
    (mst3Encrypt pk x Q).y₂ = pk.g₁.eval Q.1 * pk.g₂.eval Q.2 := by rfl

@[simp]
theorem mst3Encrypt_y₃ (pk : MST3PublicKey K p n r₁ r₂) (x : HermitianExtGroup K p n)
    (Q : CoverIndex r₁ × CoverIndex r₂) :
    (mst3Encrypt pk x Q).y₃ = (pk.w₁.map mst3MapF1).eval Q.1 := by rfl

@[simp]
theorem mst3Encrypt_y₄ (pk : MST3PublicKey K p n r₁ r₂) (x : HermitianExtGroup K p n)
    (Q : CoverIndex r₁ × CoverIndex r₂) :
    (mst3Encrypt pk x Q).y₄ = (pk.w₂.map mst3MapF2).eval Q.2 := by rfl

/-- **Two-phase decryption algorithm** (`arXiv:2504.15391`, Steps 12–18, lines 329–373). -/
def mst3Decrypt (sk : MST3SecretKey K p n r₁ r₂) (ct : MST3Ciphertext K p n) :
    Option (HermitianExtGroup K p n) :=
  let D₁ := sk.tau₁₀ * ct.y₂ * sk.tau₂Last⁻¹
  let Dstar₁ := ct.y₃⁻¹ * D₁
  match sk.v₁.factor Dstar₁.beta with
  | none => none
  | some Q₁ =>
    let y₂₁ := (sk.pk.g₁.eval Q₁)⁻¹ * ct.y₂
    let D₂ := sk.tau₂₀ * y₂₁ * sk.tau₂Last⁻¹
    let Dstar₂ := D₂ * ct.y₄⁻¹
    match sk.v₂.factor Dstar₂.gamma with
    | none => none
    | some Q₂ => some ((sk.pk.w₁.eval Q₁ * sk.pk.w₂.eval Q₂)⁻¹ * ct.y₁)

/-- Product of elements in `G₁` stays in `G₁` and sums their `β`-coordinates. -/
private theorem list_prod_unitriangular {l : List (HermitianExtGroup K p n)}
    (hl : ∀ g ∈ l, g.alpha = 1) :
    l.prod.alpha = 1 ∧ l.prod.beta = (l.map HermitianExtGroup.beta).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a.alpha = 1 := hl a (List.mem_cons_self ..)
    have ht := ih fun g hg ↦ hl g (List.mem_cons_of_mem a hg)
    refine ⟨?_, ?_⟩
    · simp [ha, ht.1]
    · simp [ht.1, ht.2]

/-- Product of elements in `Z₀` stays in `Z₀` and sums their `γ`-coordinates. -/
private theorem list_prod_centerG1 {l : List (HermitianExtGroup K p n)}
    (hl : ∀ g ∈ l, g.alpha = 1 ∧ g.beta = 0) :
    l.prod.alpha = 1 ∧ l.prod.beta = 0 ∧ l.prod.gamma = (l.map HermitianExtGroup.gamma).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hl a (List.mem_cons_self ..)
    have ht := ih fun g hg ↦ hl g (List.mem_cons_of_mem a hg)
    refine ⟨?_, ?_, ?_⟩
    · simp [ha.1, ht.1]
    · simp [ha.2, ht.1, ht.2.1]
    · simp [ha.2, ht.1, ht.2.1, ht.2.2]

/-- **Phase 1 recovery identity** (Steps 12–13): stripping `τ_{0(1)}`, `τ_{s(2)}⁻¹`, and `y₃⁻¹`
from `y₂` yields an element of `G₁` whose `β`-coordinate equals `v₁.eval Q₁` identically. -/
theorem mst3_phase1_beta (S : MST3KeySetup K p n r₁ r₂) (x : HermitianExtGroup K p n)
    (Q : CoverIndex r₁ × CoverIndex r₂) :
    let ct := mst3Encrypt S.publicKey x Q
    let D₁ := S.secretKey.tau₁₀ * ct.y₂ * S.secretKey.tau₂Last⁻¹
    (ct.y₃⁻¹ * D₁).beta = S.v₁.eval Q.1 := by
  intro ct D₁
  -- Express `D₁` via the telescoping identities for `g₁` and `g₂` plus `tau_link`.
  have hg₁ : S.publicKey.g₁.eval Q.1 =
      (S.tau₁ 0)⁻¹ * ((S.w₁.map mst3MapF1).pointwiseMul S.v₁Group).eval Q.1 *
        S.tau₁ (Fin.last s₁) :=
    Cover.eval_conjugate _ S.tau₁ Q.1
  have hg₂ : S.publicKey.g₂.eval Q.2 =
      (S.tau₂ 0)⁻¹ * ((S.w₂.map mst3MapF2).pointwiseMul S.v₂Group).eval Q.2 *
        S.tau₂ (Fin.last s₂) :=
    Cover.eval_conjugate _ S.tau₂ Q.2
  have hD₁ : D₁ = ((S.w₁.map mst3MapF1).pointwiseMul S.v₁Group).eval Q.1 *
      ((S.w₂.map mst3MapF2).pointwiseMul S.v₂Group).eval Q.2 := by
    change S.tau₁ 0 * (S.publicKey.g₁.eval Q.1 * S.publicKey.g₂.eval Q.2) *
      (S.tau₂ (Fin.last s₂))⁻¹ = _
    rw [hg₁, hg₂, S.tau_link]
    group
  -- Compute `alpha` and `beta` of each factor.
  have hA := list_prod_unitriangular (K := K) (p := p) (n := n)
    (l := List.ofFn fun k : Fin s₁ ↦
      ((S.w₁.map mst3MapF1).pointwiseMul S.v₁Group).entry k (Q.1 k)) (by
        intro g hg
        rw [List.mem_ofFn] at hg
        obtain ⟨k, rfl⟩ := hg
        simp [MST3KeySetup.v₁Group])
  have hB := list_prod_centerG1 (K := K) (p := p) (n := n)
    (l := List.ofFn fun k : Fin s₂ ↦
      ((S.w₂.map mst3MapF2).pointwiseMul S.v₂Group).entry k (Q.2 k)) (by
        intro g hg
        rw [List.mem_ofFn] at hg
        obtain ⟨k, rfl⟩ := hg
        simp [MST3KeySetup.v₂Group])
  have hy₃ := list_prod_unitriangular (K := K) (p := p) (n := n)
    (l := List.ofFn fun k : Fin s₁ ↦ (S.w₁.map mst3MapF1).entry k (Q.1 k)) (by
      intro g hg
      rw [List.mem_ofFn] at hg
      obtain ⟨k, rfl⟩ := hg
      simp)
  have hD₁_alpha : D₁.alpha = 1 := by
    rw [hD₁]
    change (((S.w₁.map mst3MapF1).pointwiseMul S.v₁Group).eval Q.1).alpha *
      (((S.w₂.map mst3MapF2).pointwiseMul S.v₂Group).eval Q.2).alpha = 1
    rw [Cover.eval, Cover.eval, hA.1, hB.1, mul_one]
  have hD₁_beta : D₁.beta =
      (∑ k : Fin s₁, (S.w₁.entry k (Q.1 k)).beta) + S.v₁.eval Q.1 := by
    rw [hD₁]
    change ((((S.w₂.map mst3MapF2).pointwiseMul S.v₂Group).eval Q.2).alpha : K) *
      (((S.w₁.map mst3MapF1).pointwiseMul S.v₁Group).eval Q.1).beta +
      (((S.w₂.map mst3MapF2).pointwiseMul S.v₂Group).eval Q.2).beta = _
    rw [Cover.eval, Cover.eval, hB.1, hB.2.1, hA.2, Units.val_one, one_mul, add_zero,
      List.map_ofFn, List.sum_ofFn]
    have hpt : (∑ k : Fin s₁,
        (((S.w₁.map mst3MapF1).pointwiseMul S.v₁Group).entry k (Q.1 k)).beta) =
        ∑ k : Fin s₁, ((S.w₁.entry k (Q.1 k)).beta + S.v₁.entry k (Q.1 k)) :=
      Finset.sum_congr rfl fun k _ ↦ by simp [MST3KeySetup.v₁Group]
    change (∑ k : Fin s₁,
        (((S.w₁.map mst3MapF1).pointwiseMul S.v₁Group).entry k (Q.1 k)).beta) = _
    rw [hpt, Finset.sum_add_distrib]
    rfl
  have hy₃_alpha : ct.y₃.alpha = 1 := hy₃.1
  have hy₃_beta : ct.y₃.beta = ∑ k : Fin s₁, (S.w₁.entry k (Q.1 k)).beta := by
    change (List.ofFn fun k : Fin s₁ ↦ (S.w₁.map mst3MapF1).entry k (Q.1 k)).prod.beta = _
    rw [hy₃.2, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [HermitianExtGroup.mul_beta, hD₁_alpha, Units.val_one, one_mul,
    HermitianExtGroup.inv_beta, hy₃_alpha, inv_one, Units.val_one, neg_mul, one_mul,
    hy₃_beta, hD₁_beta]
  ring

/-- **Phase 2 recovery identity** (Steps 14–16): after removing `g₁(Q₁)`, conjugating by
`τ_{0(2)}` and `τ_{s(2)}⁻¹`, and multiplying by `y₄⁻¹`, we obtain `S(1, 0, v₂.eval Q₂)`
identically. -/
theorem mst3_phase2_gamma (S : MST3KeySetup K p n r₁ r₂) (x : HermitianExtGroup K p n)
    (Q : CoverIndex r₁ × CoverIndex r₂) :
    let ct := mst3Encrypt S.publicKey x Q
    let y₂₁ := (S.publicKey.g₁.eval Q.1)⁻¹ * ct.y₂
    let D₂ := S.secretKey.tau₂₀ * y₂₁ * S.secretKey.tau₂Last⁻¹
    (D₂ * ct.y₄⁻¹).gamma = S.v₂.eval Q.2 := by
  intro ct y₂₁ D₂
  have hy₂₁ : y₂₁ = S.publicKey.g₂.eval Q.2 := by
    change (S.publicKey.g₁.eval Q.1)⁻¹ * (S.publicKey.g₁.eval Q.1 * S.publicKey.g₂.eval Q.2) = _
    group
  have hg₂ : S.publicKey.g₂.eval Q.2 =
      (S.tau₂ 0)⁻¹ * ((S.w₂.map mst3MapF2).pointwiseMul S.v₂Group).eval Q.2 *
        S.tau₂ (Fin.last s₂) :=
    Cover.eval_conjugate _ S.tau₂ Q.2
  have hD₂ : D₂ = ((S.w₂.map mst3MapF2).pointwiseMul S.v₂Group).eval Q.2 := by
    change S.tau₂ 0 * y₂₁ * (S.tau₂ (Fin.last s₂))⁻¹ = _
    rw [hy₂₁, hg₂]
    group
  have hB := list_prod_centerG1 (K := K) (p := p) (n := n)
    (l := List.ofFn fun k : Fin s₂ ↦
      ((S.w₂.map mst3MapF2).pointwiseMul S.v₂Group).entry k (Q.2 k)) (by
        intro g hg
        rw [List.mem_ofFn] at hg
        obtain ⟨k, rfl⟩ := hg
        simp [MST3KeySetup.v₂Group])
  have hy₄ := list_prod_centerG1 (K := K) (p := p) (n := n)
    (l := List.ofFn fun k : Fin s₂ ↦ (S.w₂.map mst3MapF2).entry k (Q.2 k)) (by
      intro g hg
      rw [List.mem_ofFn] at hg
      obtain ⟨k, rfl⟩ := hg
      simp)
  have hD₂_beta : D₂.beta = 0 := by rw [hD₂]; exact hB.2.1
  have hD₂_gamma : D₂.gamma = (∑ k : Fin s₂, (S.w₂.entry k (Q.2 k)).beta) + S.v₂.eval Q.2 := by
    rw [hD₂, Cover.eval, hB.2.2, List.map_ofFn, List.sum_ofFn]
    have hpt : (∑ k : Fin s₂,
        (((S.w₂.map mst3MapF2).pointwiseMul S.v₂Group).entry k (Q.2 k)).gamma) =
        ∑ k : Fin s₂, ((S.w₂.entry k (Q.2 k)).beta + S.v₂.entry k (Q.2 k)) :=
      Finset.sum_congr rfl fun k _ ↦ by simp [MST3KeySetup.v₂Group]
    change (∑ k : Fin s₂,
        (((S.w₂.map mst3MapF2).pointwiseMul S.v₂Group).entry k (Q.2 k)).gamma) = _
    rw [hpt, Finset.sum_add_distrib]
    rfl
  have hy₄_alpha : ct.y₄.alpha = 1 := hy₄.1
  have hy₄_beta : ct.y₄.beta = 0 := hy₄.2.1
  have hy₄_gamma : ct.y₄.gamma = ∑ k : Fin s₂, (S.w₂.entry k (Q.2 k)).beta := by
    change (List.ofFn fun k : Fin s₂ ↦ (S.w₂.map mst3MapF2).entry k (Q.2 k)).prod.gamma = _
    rw [hy₄.2.2, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [HermitianExtGroup.mul_gamma, HermitianExtGroup.inv_alpha, HermitianExtGroup.inv_gamma,
    hy₄_alpha, hy₄_beta, hD₂_beta, hD₂_gamma, hy₄_gamma]
  simp

/-- **Main decryption correctness theorem** (`arXiv:2504.15391`, Steps 12–18):
for every valid key setup `S`, message `x : HermitianExtGroup K p n`, and coin pair
`Q : CoverIndex r₁ × CoverIndex r₂`, two-phase decryption recovers `some x` identically. -/
theorem mst3Decrypt_encrypt (S : MST3KeySetup K p n r₁ r₂) (x : HermitianExtGroup K p n)
    (Q : CoverIndex r₁ × CoverIndex r₂) :
    mst3Decrypt S.secretKey (mst3Encrypt S.publicKey x Q) = some x := by
  have h1 := mst3_phase1_beta S x Q
  have h2 := mst3_phase2_gamma S x Q
  have hf₁ : S.v₁.factor
      ((mst3Encrypt S.publicKey x Q).y₃⁻¹ *
        (S.secretKey.tau₁₀ * (mst3Encrypt S.publicKey x Q).y₂ * S.secretKey.tau₂Last⁻¹)).beta =
      some Q.1 := by
    rw [h1]
    exact S.v₁.factor_eval Q.1
  have hf₂ : S.v₂.factor
      ((S.secretKey.tau₂₀ * ((S.publicKey.g₁.eval Q.1)⁻¹ * (mst3Encrypt S.publicKey x Q).y₂) *
        S.secretKey.tau₂Last⁻¹) * (mst3Encrypt S.publicKey x Q).y₄⁻¹).gamma = some Q.2 := by
    rw [h2]
    exact S.v₂.factor_eval Q.2
  dsimp only [mst3Decrypt, MST3KeySetup.secretKey] at hf₁ hf₂ ⊢
  rw [hf₁]
  dsimp only
  rw [hf₂]
  simp only [Option.some.injEq, mst3Encrypt]
  group

end MST3Cryptosystem

section CslibPKEAndSecurity

open Cslib Cslib.Crypto Cslib.Crypto.Protocols

variable {K : Type} [Field K] {p n : ℕ} [ExpChar K p]
variable {s₁ s₂ : ℕ} {r₁ : Fin s₁ → ℕ} {r₂ : Fin s₂ → ℕ}

/-- Instantiation of the three-parameter Hermitian MST3 cryptosystem as a
`Cslib.Crypto.Protocols.ExplicitCoinPKE` with uniform coin sampling over
`CoverIndex r₁ × CoverIndex r₂`. -/
noncomputable def mst3ExplicitCoinPKE
    [Nonempty (CoverIndex r₁)] [Nonempty (CoverIndex r₂)]
    (setupGen : ProbComp (MST3KeySetup K p n r₁ r₂)) :
    ExplicitCoinPKE (MST3PublicKey K p n r₁ r₂) (MST3SecretKey K p n r₁ r₂)
      (HermitianExtGroup K p n) (CoverIndex r₁ × CoverIndex r₂) (MST3Ciphertext K p n) where
  keyGen := (fun S ↦ (S.publicKey, S.secretKey)) <$> setupGen
  sampleCoins := ProbComp.uniform (CoverIndex r₁ × CoverIndex r₂)
  encDet := mst3Encrypt
  dec := mst3Decrypt

/-- The `Cslib.Crypto.PKE` derived from `mst3ExplicitCoinPKE` is perfectly correct
(`Cslib.Crypto.PKE.Correct`). -/
theorem mst3ExplicitCoinPKE_toPKE_correct
    [Nonempty (CoverIndex r₁)] [Nonempty (CoverIndex r₂)]
    (setupGen : ProbComp (MST3KeySetup K p n r₁ r₂)) :
    (mst3ExplicitCoinPKE setupGen).toPKE.Correct := by
  intro keys hkeys m c hc
  rw [mst3ExplicitCoinPKE, ExplicitCoinPKE.toPKE] at hkeys hc ⊢
  simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hkeys
  obtain ⟨S, -, rfl⟩ := hkeys
  simp only [ExplicitCoinPKE.encrypt, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hc
  obtain ⟨Q, -, rfl⟩ := hc
  exact mst3Decrypt_encrypt S m Q

/-- The `ExplicitCoinPKE` instance is `0`-correct
(`Cslib.Crypto.Protocols.ExplicitCoinPKE.DeltaCorrect`). -/
theorem mst3ExplicitCoinPKE_deltaCorrect_zero [Fintype K] [DecidableEq K]
    [Nonempty (CoverIndex r₁)] [Nonempty (CoverIndex r₂)]
    (setupGen : ProbComp (MST3KeySetup K p n r₁ r₂)) :
    let _ : Fintype (HermitianExtGroup K p n) :=
      Fintype.ofEquiv (Kˣ × K × K) HermitianExtGroup.equivProd.symm
    let _ : Nonempty (HermitianExtGroup K p n) := ⟨1⟩
    (mst3ExplicitCoinPKE setupGen).DeltaCorrect 0 := by
  let _ : Fintype (HermitianExtGroup K p n) :=
    Fintype.ofEquiv (Kˣ × K × K) HermitianExtGroup.equivProd.symm
  let _ : Nonempty (HermitianExtGroup K p n) := ⟨1⟩
  refine ExplicitCoinPKE.deltaCorrect_zero_of_perfect _ ?_
  intro pk sk hkeys m Q _
  simp only [mst3ExplicitCoinPKE, ProbComp.eval_map, PMF.mem_support_map_iff] at hkeys
  obtain ⟨S, -, hS⟩ := hkeys
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hS
  exact mst3Decrypt_encrypt S m Q

/-- **Security analysis — coin-space cardinalities** (`arXiv:2504.15391`, lines 378–383):
when `∏ r₁ = q²` and `∏ r₂ = q`, the brute-force spaces for `Q₁` (against `y₃`), `Q₂`
(against `y₄`), and `(Q₁, Q₂)` (against `y₁` or `y₂`) have exact sizes `q²`, `q`, and `q³`. -/
theorem card_coinSpace {q : ℕ}
    (hr₁ : ∏ k : Fin s₁, r₁ k = q ^ 2) (hr₂ : ∏ k : Fin s₂, r₂ k = q) :
    Fintype.card (CoverIndex r₁) = q ^ 2 ∧
      Fintype.card (CoverIndex r₂) = q ∧
      Fintype.card (CoverIndex r₁ × CoverIndex r₂) = q ^ 3 := by
  have h1 : Fintype.card (CoverIndex r₁) = q ^ 2 := by
    simpa [CoverIndex, Fintype.card_pi] using hr₁
  have h2 : Fintype.card (CoverIndex r₂) = q := by
    simpa [CoverIndex, Fintype.card_pi] using hr₂
  refine ⟨h1, h2, ?_⟩
  rw [Fintype.card_prod, h1, h2]
  ring

omit [ExpChar K p] in
/-- **Security analysis — `τ`-parameter space cardinality** (`arXiv:2504.15391`, line 384):
the parameter space `Kˣ × Kˣ` for a single chaining element
`τ_i = S(τ_{i,1}, τ_{i,2}, τ_{i,2}^{q+1}/2)` (`τ_{i,1}, τ_{i,2} ∈ Kˣ`, line 119) has exact size
`(q² - 1)² < (q²)²` over `K = 𝔽_{q²}`. -/
theorem card_tauParamSpace [Finite K] (hK : Nat.card K = (p ^ n) ^ 2) :
    Nat.card (Kˣ × Kˣ) = ((p ^ n) ^ 2 - 1) ^ 2 ∧
      Nat.card (Kˣ × Kˣ) < ((p ^ n) ^ 2) ^ 2 := by
  classical
  have := Fintype.ofFinite K
  have hq : 1 < p ^ n := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  have hu : Nat.card Kˣ = (p ^ n) ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hK]
  rw [Nat.card_prod, hu, ← sq]
  refine ⟨rfl, ?_⟩
  have hle : 1 ≤ (p ^ n) ^ 2 := Nat.one_le_pow 2 (p ^ n) (by omega)
  have hlt : (p ^ n) ^ 2 - 1 < (p ^ n) ^ 2 := by omega
  nlinarith

/-- **Security analysis — sequential coin-recovery reduction** (`arXiv:2504.15391`, lines 382–387):
if `(w₁.map f₁).eval` and `(w₂.map f₂).eval` are injective, then recovering `Q₁` from `y₃`
(search space `q²`) and `Q₂` from `y₄` (search space `q`) uniquely determines `(Q₁, Q₂)` and
immediately recovers the plaintext `x = (w₁'(Q₁) · w₂'(Q₂))⁻¹ · y₁` from `y₁` using only the
public key. -/
theorem recover_message_from_coins (pk : MST3PublicKey K p n r₁ r₂)
    (hinj₁ : Function.Injective (pk.w₁.map mst3MapF1).eval)
    (hinj₂ : Function.Injective (pk.w₂.map mst3MapF2).eval)
    (x : HermitianExtGroup K p n) (Q Q' : CoverIndex r₁ × CoverIndex r₂)
    (hmatch₁ : (pk.w₁.map mst3MapF1).eval Q'.1 = (mst3Encrypt pk x Q).y₃)
    (hmatch₂ : (pk.w₂.map mst3MapF2).eval Q'.2 = (mst3Encrypt pk x Q).y₄) :
    (pk.w₁.eval Q'.1 * pk.w₂.eval Q'.2)⁻¹ * (mst3Encrypt pk x Q).y₁ = x := by
  have hQ₁ : Q'.1 = Q.1 := hinj₁ hmatch₁
  have hQ₂ : Q'.2 = Q.2 := hinj₂ hmatch₂
  rw [hQ₁, hQ₂]
  simp only [mst3Encrypt]
  group

/-- **Ciphertext spreadness** (`Cslib.Crypto.Protocols.ExplicitCoinPKE.GammaSpread`):
when every supported key setup has injective combined cover evaluation
`Q ↦ w₁'(Q₁) · w₂'(Q₂)`, encryption hits any fixed ciphertext with probability at most
`1 / |CoverIndex r₁ × CoverIndex r₂|`, establishing `GammaSpread` with
`γ = log₂ |CoverIndex r₁ × CoverIndex r₂|`. -/
theorem mst3ExplicitCoinPKE_gammaSpread
    [Nonempty (CoverIndex r₁)] [Nonempty (CoverIndex r₂)]
    (setupGen : ProbComp (MST3KeySetup K p n r₁ r₂))
    (hinj : ∀ S ∈ (ProbComp.eval setupGen).support,
      Function.Injective (fun Q : CoverIndex r₁ × CoverIndex r₂ ↦
        S.w₁.eval Q.1 * S.w₂.eval Q.2)) :
    (mst3ExplicitCoinPKE setupGen).GammaSpread
      (Real.logb 2 (Fintype.card (CoverIndex r₁ × CoverIndex r₂) : ℝ)) := by
  classical
  intro pk sk hkeys m ct
  simp only [mst3ExplicitCoinPKE, ProbComp.eval_map, PMF.mem_support_map_iff] at hkeys
  obtain ⟨S, hS_supp, hS_eq⟩ := hkeys
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hS_eq
  have hS_inj := hinj S hS_supp
  set N : ℕ := Fintype.card (CoverIndex r₁ × CoverIndex r₂)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsub :
      {Q : CoverIndex r₁ × CoverIndex r₂ | mst3Encrypt S.publicKey m Q = ct}.Subsingleton := by
    intro Q₁ hQ₁ Q₂ hQ₂
    have hy₁ : (mst3Encrypt S.publicKey m Q₁).y₁ = (mst3Encrypt S.publicKey m Q₂).y₁ := by
      rw [Set.mem_ofPred_eq] at hQ₁ hQ₂
      rw [hQ₁, hQ₂]
    simp only [mst3Encrypt, MST3KeySetup.publicKey] at hy₁
    exact hS_inj (mul_right_cancel hy₁)
  have hprob_le : ((ProbComp.eval (ProbComp.uniform (CoverIndex r₁ × CoverIndex r₂))).toOuterMeasure
      {Q | mst3Encrypt S.publicKey m Q = ct}).toReal ≤ (N : ℝ)⁻¹ := by
    rw [ProbComp.eval_uniform]
    rcases hsub.eq_empty_or_singleton with hemp | ⟨Q₀, hsing⟩
    · rw [hemp]
      simp [inv_nonneg.mpr hN_pos.le]
    · rw [hsing, PMF.toOuterMeasure_apply_singleton,
        Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hlog : (2 : ℝ) ^ (-Real.logb 2 (N : ℝ)) = (N : ℝ)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hN_pos]
  simpa [mst3ExplicitCoinPKE, hlog] using hprob_le

end CslibPKEAndSecurity

section LiteralEncryptionDisproof

variable {K : Type*} [Field K] {p n : ℕ} [ExpChar K p]

/-- Literal encryption interpreting `arXiv:2504.15391` lines 149–150 verbatim as
`y₃ = f₁(w₁'(Q₁))` and `y₄ = f₂(w₂'(Q₂))` rather than the componentwise-mapped cover products. -/
def mst3EncryptLiteral {s₁ s₂ : ℕ} {r₁ : Fin s₁ → ℕ} {r₂ : Fin s₂ → ℕ}
    (pk : MST3PublicKey K p n r₁ r₂) (x : HermitianExtGroup K p n)
    (Q : CoverIndex r₁ × CoverIndex r₂) : MST3Ciphertext K p n where
  y₁ := pk.w₁.eval Q.1 * pk.w₂.eval Q.2 * x
  y₂ := pk.g₁.eval Q.1 * pk.g₂.eval Q.2
  y₃ := mst3MapF1 (pk.w₁.eval Q.1)
  y₄ := mst3MapF2 (pk.w₂.eval Q.2)

@[simp]
theorem mst3EncryptLiteral_y₂ {s₁ s₂ : ℕ} {r₁ : Fin s₁ → ℕ} {r₂ : Fin s₂ → ℕ}
    (pk : MST3PublicKey K p n r₁ r₂) (x : HermitianExtGroup K p n)
    (Q : CoverIndex r₁ × CoverIndex r₂) :
    (mst3EncryptLiteral pk x Q).y₂ = pk.g₁.eval Q.1 * pk.g₂.eval Q.2 := by rfl

@[simp]
theorem mst3EncryptLiteral_y₃ {s₁ s₂ : ℕ} {r₁ : Fin s₁ → ℕ} {r₂ : Fin s₂ → ℕ}
    (pk : MST3PublicKey K p n r₁ r₂) (x : HermitianExtGroup K p n)
    (Q : CoverIndex r₁ × CoverIndex r₂) :
    (mst3EncryptLiteral pk x Q).y₃ = mst3MapF1 (pk.w₁.eval Q.1) := by rfl

@[simp]
theorem mst3EncryptLiteral_y₄ {s₁ s₂ : ℕ} {r₁ : Fin s₁ → ℕ} {r₂ : Fin s₂ → ℕ}
    (pk : MST3PublicKey K p n r₁ r₂) (x : HermitianExtGroup K p n)
    (Q : CoverIndex r₁ × CoverIndex r₂) :
    (mst3EncryptLiteral pk x Q).y₄ = mst3MapF2 (pk.w₂.eval Q.2) := by rfl

/-- **Formalization note disproof** (`arXiv:2504.15391`, Steps 6, 8, and Encryption lines 149–150):
over any finite field `K = 𝔽_{q²}` in odd characteristic, interpreting `y₃ = f₁(w₁'(Q₁))` and
`y₄ = f₂(w₂'(Q₂))` literally causes decryption to fail even when all key-generation elements
belong to `H(P_∞)`. -/
theorem exists_mst3Decrypt_encryptLiteral_ne [Finite K]
    (hK : Nat.card K = (p ^ n) ^ 2) (h2 : (2 : K) ≠ 0) :
    ∃ (r₁ : Fin 2 → ℕ) (r₂ : Fin 1 → ℕ)
      (S : MST3KeySetup K p n r₁ r₂) (x : HermitianExtGroup K p n)
      (Q : CoverIndex r₁ × CoverIndex r₂),
      (∀ k j, S.w₁.entry k j ∈ HermitianExtGroup.hermitianSubgroup K p n) ∧
      (∀ k j, S.w₂.entry k j ∈ HermitianExtGroup.hermitianSubgroup K p n) ∧
      mst3Decrypt S.secretKey (mst3EncryptLiteral S.publicKey x Q) ≠ some x := by
  classical
  have := Fintype.ofFinite K
  have hq_gt : 1 < p ^ n := (Nat.one_lt_pow_iff two_ne_zero).mp (hK ▸ Finite.one_lt_card)
  have hcard_u : 1 < Nat.card Kˣ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hK]
    have : 4 ≤ (p ^ n) ^ 2 := by nlinarith
    omega
  have : Nontrivial Kˣ := Finite.one_lt_card_iff_nontrivial.mp hcard_u
  obtain ⟨α, hα⟩ := exists_ne (1 : Kˣ)
  have h2q : (2 : K) ^ p ^ n = 2 := by
    have h1 : (1 + 1 : K) ^ p ^ n = 1 ^ p ^ n + 1 ^ p ^ n := add_pow_expChar_pow 1 1 p n
    simpa [one_add_one_eq_two] using h1
  have hq : p ^ n ≠ 0 := pow_ne_zero n (expChar_pos K p).ne'
  let r₁ : Fin 2 → ℕ := ![1, 1]
  let r₂ : Fin 1 → ℕ := ![1]
  let q₁ : CoverIndex r₁ := fun k ↦ ⟨0, by fin_cases k <;> decide⟩
  let q₂ : CoverIndex r₂ := fun k ↦ ⟨0, by fin_cases k; decide⟩
  let v₁ : TameAddLogSig K r₁ :=
    { entry := fun _ _ ↦ 0
      factor := fun b ↦ if b = 0 then some q₁ else none
      factor_eval := fun q ↦ by
        have hq_eq : q = q₁ := by
          funext k; apply Fin.ext
          fin_cases k
          · have hlt := (q 0).2; simp [r₁] at hlt; simp [q₁]; omega
          · have hlt := (q 1).2; simp [r₁] at hlt; simp [q₁]; omega
        simp [hq_eq] }
  let v₂ : TameAddLogSig K r₂ :=
    { entry := fun _ _ ↦ 0
      factor := fun c ↦ if c = 0 then some q₂ else none
      factor_eval := fun q ↦ by
        have hq_eq : q = q₂ := by
          funext k; apply Fin.ext
          fin_cases k
          have hlt := (q 0).2; simp [r₂] at hlt; simp [q₂]; omega
        simp [hq_eq] }
  let g₁ : HermitianExtGroup K p n := ⟨1, 1, (2 : K)⁻¹⟩
  let g₂ : HermitianExtGroup K p n := ⟨α, 0, 0⟩
  have hg₁_mem : g₁ ∈ HermitianExtGroup.hermitianSubgroup K p n :=
    (HermitianExtGroup.mem_hermitianSubgroup_iff_of_natCard hK).mpr <| by
      change ((2 : K)⁻¹) ^ p ^ n + (2 : K)⁻¹ = (1 : K) ^ (p ^ n + 1)
      rw [inv_pow, h2q, one_pow]
      field_simp [h2]
      norm_num
  have hg₂_mem : g₂ ∈ HermitianExtGroup.hermitianSubgroup K p n :=
    (HermitianExtGroup.mem_hermitianSubgroup_iff_of_natCard hK).mpr <| by
      change (0 : K) ^ p ^ n + 0 = (0 : K) ^ (p ^ n + 1)
      simp [zero_pow hq]
  let w₁ : Cover (HermitianExtGroup K p n) r₁ :=
    ⟨fun k _ ↦ match k with | ⟨0, _⟩ => g₁ | ⟨1, _⟩ => g₂⟩
  let w₂ : Cover (HermitianExtGroup K p n) r₂ := ⟨fun _ _ ↦ 1⟩
  let S : MST3KeySetup K p n r₁ r₂ :=
    { v₁ := v₁
      v₂ := v₂
      w₁ := w₁
      w₂ := w₂
      tau₁ := fun _ ↦ 1
      tau₂ := fun _ ↦ 1
      tau_link := rfl }
  refine ⟨r₁, r₂, S, 1, (q₁, q₂), ?_, ?_, ?_⟩
  · intro k _
    fin_cases k
    · exact hg₁_mem
    · exact hg₂_mem
  · intro _ _
    exact (HermitianExtGroup.hermitianSubgroup K p n).one_mem
  · -- Compute `Dstar₁.beta = 1 - α ≠ 0`, so `v₁.factor` returns `none ≠ some 1`.
    have hDstar_beta :
        ((mst3EncryptLiteral S.publicKey 1 (q₁, q₂)).y₃⁻¹ *
          (S.secretKey.tau₁₀ * (mst3EncryptLiteral S.publicKey 1 (q₁, q₂)).y₂ *
            S.secretKey.tau₂Last⁻¹)).beta = 1 - (α : K) := by
      have hw₁_eval : S.publicKey.w₁.eval q₁ = g₁ * g₂ := by
        simp [MST3KeySetup.publicKey, Cover.eval, S, w₁, List.ofFn_succ]
      have hg₁_eval : S.publicKey.g₁.eval q₁ =
          (mst3MapF1 g₁ * ⟨1, 0, 0⟩) * (mst3MapF1 g₂ * ⟨1, 0, 0⟩) := by
        simp [MST3KeySetup.publicKey, MST3KeySetup.g₁, MST3KeySetup.v₁Group, Cover.eval,
          Cover.conjugate, Cover.pointwiseMul, Cover.map, S, w₁, v₁, List.ofFn_succ]
      have hg₂_eval : S.publicKey.g₂.eval q₂ = 1 := by
        ext <;> simp [MST3KeySetup.publicKey, MST3KeySetup.g₂, MST3KeySetup.v₂Group, Cover.eval,
          Cover.conjugate, Cover.pointwiseMul, Cover.map, S, w₂, v₂, List.ofFn_succ]
      have hy₂ : (mst3EncryptLiteral S.publicKey 1 (q₁, q₂)).y₂ =
          (mst3MapF1 g₁ * ⟨1, 0, 0⟩) * (mst3MapF1 g₂ * ⟨1, 0, 0⟩) := by
        rw [mst3EncryptLiteral_y₂, hg₁_eval, hg₂_eval, mul_one]
      have hy₃ : (mst3EncryptLiteral S.publicKey 1 (q₁, q₂)).y₃ = mst3MapF1 (g₁ * g₂) := by
        rw [mst3EncryptLiteral_y₃, hw₁_eval]
      have htau : S.secretKey.tau₁₀ = 1 ∧ S.secretKey.tau₂Last = 1 := ⟨rfl, rfl⟩
      rw [htau.1, htau.2, inv_one, one_mul, mul_one, hy₂, hy₃]
      simp [g₁, g₂]
      ring
    have hne0 : (1 : K) - (α : K) ≠ 0 := by
      intro h0
      exact hα (Units.ext (sub_eq_zero.mp h0).symm)
    have hdec_none :
        mst3Decrypt S.secretKey (mst3EncryptLiteral S.publicKey 1 (q₁, q₂)) = none := by
      dsimp only [mst3Decrypt]
      rw [hDstar_beta]
      simp [S, MST3KeySetup.secretKey, v₁, hne0]
    rw [hdec_none]
    simp

end LiteralEncryptionDisproof

end Papers.arxiv_2504_15391
