module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Itzhak Weinberg, "Singularity
   Cipher: A Topology-Driven Cryptographic Scheme Based on Visual Paradox and Klein Bottle
   Illusions", arXiv:2507.21097, https://arxiv.org/abs/2507.21097. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2507_21097.SingularityCipher

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Key-Space and Cryptanalytic Security Analysis

This module formalizes the quantitative key-space analysis and formal cryptanalytic audit of
Section 6 (`main.tex:295–335`) and Section 4.2 (`main.tex:215`) of Abraham Itzhak Weinberg,
*Singularity Cipher: A Topology-Driven Cryptographic Scheme Based on Visual Paradox and Klein
Bottle Illusions* (`arXiv:2507.21097`).

## Main definitions

- `effectiveCipherMap`: maps a two-twist key pair $(T_1, T_2) \in \mathrm{Perm}(\mathcal{A}) \times
  \mathrm{Perm}(\mathcal{A})$ to the composite encryption permutation $T_2 \circ T_1$.
- `keyPairFiberEquiv`: explicit bijection identifying the fiber of all key pairs realizing a fixed
  encryption permutation $\sigma$ with $\mathrm{Perm}(\mathcal{A})$.
- `cyclicShiftPerm`: modular cyclic shift permutation $x \mapsto x + k$ on $\mathbb{Z}/n\mathbb{Z}$.
- `listHammingDist`: symbol-level Hamming distance between lists.

## Main results

- `singleTwistKeySpace_card`, `combinedKeySpace_card`,
  `byteAlphabet_combinedKeySpace_lower_bound`: exact syntactic key-space cardinality
  $|\mathrm{Perm}(\mathcal{A}) \times \mathrm{Perm}(\mathcal{A})| = (n!)^2$ (`main.tex:308`) and
  the byte-alphabet bound $2^{3080} < (256!)^2$ (`main.tex:310`).
- `effectiveKeySpace_card`, `effectiveKeySpace_lt_combined`, `keyPairFiber_card`: formal proof
  that composing two alphabet permutations collapses the effective cipher-map space from $(n!)^2$
  to $n!$, with uniform $n!$-to-$1$ key redundancy for every permutation $\sigma$.
- `single_composite_key_inverts`, `distinct_key_decrypts_identically`: refutation of the claim
  (`main.tex:215, 315`) that decryption requires knowing both $k_1$ and $k_2$ individually.
- `subgroup_effective_eq`, `two_full_cycles_mem_alternatingGroup`,
  `cyclicShift_effective_card`: subgroup collapse, alternating-group collapse for two full
  $n$-cycles (`main.tex:215`), and order-$n$ collapse for modular cyclic shifts.
- `wordEncrypt_hammingDist_eq`, `singularityEncrypt_hammingDist_le`: exact Hamming-distance
  invariance and bounded tile-change propagation in the symbol-wise layer (`main.tex:303`).
- `wordEncrypt_count_eq`, `wordEncrypt_getElem_eq_iff`,
  `known_plaintext_determines_cipher`, `known_plaintext_determines_decrypt`: ciphertext-only
  frequency/equality invariance and full decryption-key recovery from a single known plaintext
  covering at least $n - 1$ distinct symbols (`main.tex:313–318`).
-/

public section

namespace Papers.arxiv_2507_21097

section KeySpaceCardinality

variable {α : Type*}

/-- Number of permutations of a finite alphabet $\mathcal{A}$ of cardinality $n$ is $n!$
(`main.tex:308`). -/
theorem singleTwistKeySpace_card [Fintype α] [DecidableEq α] :
    Fintype.card (Equiv.Perm α) = (Fintype.card α).factorial :=
  Fintype.card_perm

/-- Syntactic key-space cardinality of pairs $(k_1, k_2) \in \mathrm{Perm}(\mathcal{A}) \times
\mathrm{Perm}(\mathcal{A})$ is $(n!)^2$ (`main.tex:308`). -/
theorem combinedKeySpace_card [Fintype α] [DecidableEq α] :
    Fintype.card (Equiv.Perm α × Equiv.Perm α) = (Fintype.card α).factorial ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_perm, sq]

private theorem factorial_pow_step (a d : ℕ) :
    a ^ d * a.factorial ≤ (a + d).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : a + (d + 1) = (a + d) + 1 := by omega
    rw [hstep, Nat.factorial_succ, pow_succ', mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

private theorem factorial_dyadic_step (k : ℕ) :
    2 ^ (k * 2 ^ k) * (2 ^ k).factorial ≤ (2 ^ (k + 1)).factorial := by
  have hpow : (2 ^ k) ^ (2 ^ k) = 2 ^ (k * 2 ^ k) := by rw [← pow_mul]
  have hadd : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by
    rw [pow_succ]
    ring
  rw [← hpow, ← hadd]
  exact factorial_pow_step (2 ^ k) (2 ^ k)

private theorem factorial_dyadic_lift {k e e' : ℕ} (he : k * 2 ^ k + e = e')
    (h : 2 ^ e < (2 ^ k).factorial) :
    2 ^ e' < (2 ^ (k + 1)).factorial := by
  rw [← he, pow_add]
  have hmul : 2 ^ (k * 2 ^ k) * 2 ^ e < 2 ^ (k * 2 ^ k) * (2 ^ k).factorial :=
    Nat.mul_lt_mul_of_pos_left h (by positivity)
  exact lt_of_lt_of_le hmul (factorial_dyadic_step k)

/-- Explicit exponential lower bound $2^{1540} < 256!$ for the $n = 256$ byte alphabet
(`main.tex:310`). -/
theorem byteAlphabet_factorial_lower_bound : 2 ^ 1540 < (256).factorial := by
  have h4 : 2 ^ 4 < (2 ^ 2).factorial := by decide
  have h8 : 2 ^ 12 < (2 ^ 3).factorial := factorial_dyadic_lift (by decide) h4
  have h16 : 2 ^ 36 < (2 ^ 4).factorial := factorial_dyadic_lift (by decide) h8
  have h32 : 2 ^ 100 < (2 ^ 5).factorial := factorial_dyadic_lift (by decide) h16
  have h64 : 2 ^ 260 < (2 ^ 6).factorial := factorial_dyadic_lift (by decide) h32
  have h128 : 2 ^ 644 < (2 ^ 7).factorial := factorial_dyadic_lift (by decide) h64
  have h256 : 2 ^ 1540 < (2 ^ 8).factorial := factorial_dyadic_lift (by decide) h128
  exact h256

/-- Explicit lower bound $2^{3080} < (256!)^2$ on the syntactic key space for $n = 256$
(`main.tex:310`). -/
theorem byteAlphabet_combinedKeySpace_lower_bound : 2 ^ 3080 < (256).factorial ^ 2 := by
  have h := byteAlphabet_factorial_lower_bound
  have hsq : (2 ^ 1540) ^ 2 < (256).factorial ^ 2 :=
    Nat.pow_lt_pow_left h (by decide)
  have hexp : 2 ^ 3080 = (2 ^ 1540) ^ 2 := by
    rw [← pow_mul]
  rw [hexp]
  exact hsq

end KeySpaceCardinality

section EffectiveKeySpaceCollapse

variable {α : Type*}

/-- Effective cipher-map parameterization $\Phi(T_1, T_2) = T_2 \circ T_1$ sending a syntactic
key pair to the resulting symbol-level encryption permutation. -/
def effectiveCipherMap (K : Equiv.Perm α × Equiv.Perm α) : Equiv.Perm α :=
  K.2 * K.1

/-- Action of `effectiveCipherMap K` agrees with `symbolEncrypt K.1 K.2`. -/
theorem effectiveCipherMap_apply (K : Equiv.Perm α × Equiv.Perm α) (c : α) :
    effectiveCipherMap K c = symbolEncrypt K.1 K.2 c :=
  (symbolEncrypt_eq_mul_apply K.1 K.2 c).symm

/-- `effectiveCipherMap` is surjective onto $\mathrm{Perm}(\mathcal{A})$. -/
theorem effectiveCipherMap_surjective :
    Function.Surjective (effectiveCipherMap (α := α)) := by
  intro σ
  refine ⟨(σ, 1), ?_⟩
  change 1 * σ = σ
  simp

/-- The range of `effectiveCipherMap` is all of $\mathrm{Perm}(\mathcal{A})$. -/
theorem range_effectiveCipherMap :
    Set.range (effectiveCipherMap (α := α)) = Set.univ :=
  effectiveCipherMap_surjective.range_eq

/-- Effective cipher-map space cardinality is $n!$ (collapsing from the syntactic $(n!)^2$ count
in `main.tex:308`). -/
theorem effectiveKeySpace_card [Fintype α] [DecidableEq α] :
    Fintype.card (Set.range (effectiveCipherMap (α := α))) = (Fintype.card α).factorial := by
  have heq : Set.range (effectiveCipherMap (α := α)) = Set.univ := range_effectiveCipherMap
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun x ↦ by rw [heq])),
    Fintype.card_congr (Equiv.Set.univ (Equiv.Perm α)), Fintype.card_perm]

/-- For every nontrivial alphabet ($|\mathcal{A}| \ge 2$), the effective cipher-map space is
strictly smaller than the syntactic $(n!)^2$ key-pair space (`main.tex:308`). -/
theorem effectiveKeySpace_lt_combined [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) :
    Fintype.card (Set.range (effectiveCipherMap (α := α))) <
      Fintype.card (Equiv.Perm α × Equiv.Perm α) := by
  rw [effectiveKeySpace_card, combinedKeySpace_card, sq]
  have hfact : 2 ≤ (Fintype.card α).factorial := by
    calc
      2 = Nat.factorial 2 := by decide
      _ ≤ (Fintype.card α).factorial := Nat.factorial_le hcard
  calc
    (Fintype.card α).factorial = (Fintype.card α).factorial * 1 := (mul_one _).symm
    _ < (Fintype.card α).factorial * (Fintype.card α).factorial :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.factorial_pos _)

/-- Explicit bijection between the fiber of all key pairs $(T_1, T_2)$ yielding a target cipher
permutation $\sigma$ and the full group $\mathrm{Perm}(\mathcal{A})$. -/
def keyPairFiberEquiv (σ : Equiv.Perm α) :
    { K : Equiv.Perm α × Equiv.Perm α // effectiveCipherMap K = σ } ≃ Equiv.Perm α where
  toFun K := K.val.2
  invFun T₂ := ⟨(T₂⁻¹ * σ, T₂), by
    change T₂ * (T₂⁻¹ * σ) = σ
    simp⟩
  left_inv := by
    rintro ⟨⟨T₁, T₂⟩, hK⟩
    apply Subtype.ext
    apply Prod.ext
    · change T₂⁻¹ * σ = T₁
      have hmul : T₂ * T₁ = σ := hK
      rw [← hmul]
      simp
    · rfl
  right_inv _ := rfl

/-- Uniform $n!$-to-$1$ key redundancy: every effective encryption permutation $\sigma$ is realized
by exactly $n!$ distinct syntactic key pairs $(T_1, T_2)$. -/
theorem keyPairFiber_card [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    Fintype.card { K : Equiv.Perm α × Equiv.Perm α // effectiveCipherMap K = σ } =
      (Fintype.card α).factorial := by
  rw [Fintype.card_congr (keyPairFiberEquiv σ), Fintype.card_perm]

/-- Knowing only the single composite permutation $\sigma = T_2 \circ T_1$ (with the second twist
set to the identity) encrypts and decrypts identically to $K = (T_1, T_2)$, showing that
individual knowledge of $T_1$ and $T_2$ is unnecessary (`main.tex:215, 315`). -/
theorem single_composite_key_inverts {n w : ℕ} (hw : 0 < w) (hn : n ≤ 2 ^ w)
    (e : α ≃ Fin n) (K : Equiv.Perm α × Equiv.Perm α) :
    (∀ m : List α,
      singularityEncrypt w e (K.2 * K.1, 1) m = singularityEncrypt w e K m) ∧
    (∀ m : List α,
      singularityDecrypt w hw e (K.2 * K.1, 1) (singularityEncrypt w e K m) = some m) := by
  have hcomp : (1 : Equiv.Perm α) * (K.2 * K.1) = K.2 * K.1 := one_mul _
  refine ⟨fun m ↦ singularityEncrypt_congr_comp w e (K := (K.2 * K.1, 1)) (K' := K) hcomp m,
    fun m ↦ ?_⟩
  rw [singularityDecrypt_congr_comp w hw e (K := (K.2 * K.1, 1)) (K' := K) hcomp]
  exact singularityDecrypt_singularityEncrypt hw hn e K m

/-- Formal refutation of the claim (`main.tex:215, 315`) that the cipher is reversible only with
both original keys $k_1$ and $k_2$: on every alphabet with $|\mathcal{A}| \ge 2$ and for every
key pair $K = (T_1, T_2)$, there exists a key pair $K' = (T_1', T_2')$ differing in **both**
components ($T_1' \ne T_1$ and $T_2' \ne T_2$) that produces identical visual cipher images and
decrypts every ciphertext of $K$ identically. -/
theorem distinct_key_decrypts_identically [Fintype α] {n w : ℕ} (hw : 0 < w)
    (hn : n ≤ 2 ^ w) (hcard : 2 ≤ Fintype.card α) (e : α ≃ Fin n)
    (K : Equiv.Perm α × Equiv.Perm α) :
    ∃ K' : Equiv.Perm α × Equiv.Perm α,
      K'.1 ≠ K.1 ∧ K'.2 ≠ K.2 ∧
      (∀ m : List α, singularityEncrypt w e K' m = singularityEncrypt w e K m) ∧
      (∀ m : List α, singularityDecrypt w hw e K' (singularityEncrypt w e K m) = some m) := by
  classical
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := hnt
  let τ : Equiv.Perm α := Equiv.swap a b
  have hτ_ne : τ ≠ 1 := by
    intro h1
    have ha := congrArg (fun σ : Equiv.Perm α ↦ σ a) h1
    simp [τ] at ha
    exact hab ha.symm
  refine ⟨(τ⁻¹ * K.1, K.2 * τ), ?_, ?_, ?_, ?_⟩
  · intro h1
    have hinv : τ⁻¹ = 1 := mul_right_cancel (h1.trans (one_mul K.1).symm)
    exact hτ_ne (inv_eq_one.mp hinv)
  · intro h2
    have h1 : τ = 1 := mul_left_cancel (h2.trans (mul_one K.2).symm)
    exact hτ_ne h1
  · intro m
    apply singularityEncrypt_congr_comp
    simp [mul_assoc]
  · intro m
    have hcomp : (K.2 * τ) * (τ⁻¹ * K.1) = K.2 * K.1 := by simp [mul_assoc]
    rw [singularityDecrypt_congr_comp w hw e (K := (τ⁻¹ * K.1, K.2 * τ)) (K' := K) hcomp]
    exact singularityDecrypt_singularityEncrypt hw hn e K m

end EffectiveKeySpaceCollapse

section SubgroupAndCycleCollapse

variable {α : Type*}

/-- For any subgroup $H \le \mathrm{Perm}(\mathcal{A})$, composing two twists drawn from $H$
produces exactly the set $H$ (not a larger product space). -/
theorem subgroup_effective_eq (H : Subgroup (Equiv.Perm α)) :
    { σ : Equiv.Perm α | ∃ T₁ ∈ H, ∃ T₂ ∈ H, T₂ * T₁ = σ } = (H : Set (Equiv.Perm α)) := by
  ext σ
  constructor
  · rintro ⟨T₁, h₁, T₂, h₂, rfl⟩
    exact H.mul_mem h₂ h₁
  · intro hσ
    exact ⟨σ, hσ, 1, H.one_mem, one_mul σ⟩

/-- If both twists $T_1, T_2 \in \mathrm{Perm}(\mathcal{A})$ are full $n$-cycles on a finite
alphabet of size $n$ (`main.tex:215`), then their composition $T_2 \circ T_1$ always has sign $+1$
(even permutation), regardless of the parity of $n$. -/
theorem two_full_cycles_even_sign [Fintype α] [DecidableEq α]
    {T₁ T₂ : Equiv.Perm α}
    (h₁ : T₁.IsCycle) (hc₁ : T₁.support.card = Fintype.card α)
    (h₂ : T₂.IsCycle) (hc₂ : T₂.support.card = Fintype.card α) :
    Equiv.Perm.sign (T₂ * T₁) = 1 := by
  rw [map_mul, h₂.sign, h₁.sign, hc₁, hc₂, neg_mul_neg, ← pow_add, ← two_mul, pow_mul]
  have hsq : ((-1 : ℤˣ) ^ 2) = 1 := by decide
  rw [hsq, one_pow]

/-- Consequently, composing any two full $n$-cycles always lands in the alternating group
$A_n \le S_n$, missing every odd permutation (at most $n!/2$ distinct ciphers for $n \ge 2$). -/
theorem two_full_cycles_mem_alternatingGroup [Fintype α] [DecidableEq α]
    {T₁ T₂ : Equiv.Perm α}
    (h₁ : T₁.IsCycle) (hc₁ : T₁.support.card = Fintype.card α)
    (h₂ : T₂.IsCycle) (hc₂ : T₂.support.card = Fintype.card α) :
    T₂ * T₁ ∈ alternatingGroup α := by
  rw [Equiv.Perm.mem_alternatingGroup]
  exact two_full_cycles_even_sign h₁ hc₁ h₂ hc₂

/-- Modular cyclic shift permutation $x \mapsto x + k$ on $\mathbb{Z}/n\mathbb{Z}$. -/
def cyclicShiftPerm (n : ℕ) (k : ZMod n) : Equiv.Perm (ZMod n) where
  toFun x := x + k
  invFun x := x - k
  left_inv x := by simp
  right_inv x := by simp

/-- Composition of two modular cyclic shifts equals a single cyclic shift by $k_1 + k_2$
(and in particular commutes). -/
theorem cyclicShiftPerm_mul (n : ℕ) (k₁ k₂ : ZMod n) :
    cyclicShiftPerm n k₂ * cyclicShiftPerm n k₁ = cyclicShiftPerm n (k₁ + k₂) := by
  ext x
  change (x + k₁) + k₂ = x + (k₁ + k₂)
  ring

/-- Modular cyclic shifts commute. -/
theorem cyclicShiftPerm_comm (n : ℕ) (k₁ k₂ : ZMod n) :
    cyclicShiftPerm n k₂ * cyclicShiftPerm n k₁ = cyclicShiftPerm n k₁ * cyclicShiftPerm n k₂ := by
  rw [cyclicShiftPerm_mul, cyclicShiftPerm_mul, add_comm]

/-- `cyclicShiftPerm n` is injective on keys $k \in \mathbb{Z}/n\mathbb{Z}$. -/
theorem cyclicShiftPerm_injective (n : ℕ) : Function.Injective (cyclicShiftPerm n) := by
  intro k₁ k₂ h
  have h0 := congrArg (fun σ : Equiv.Perm (ZMod n) ↦ σ 0) h
  simpa [cyclicShiftPerm] using h0

/-- When both twists are modular cyclic shifts on $\mathbb{Z}/n\mathbb{Z}$, the effective cipher
space has cardinality exactly $n$ (not $n^2$ and not $(n!)^2$). -/
theorem cyclicShift_effective_card (n : ℕ) [NeZero n] :
    Fintype.card
      (Set.range (fun k : ZMod n × ZMod n ↦ cyclicShiftPerm n k.2 * cyclicShiftPerm n k.1)) =
      n := by
  have hrange :
      Set.range (fun k : ZMod n × ZMod n ↦ cyclicShiftPerm n k.2 * cyclicShiftPerm n k.1) =
        Set.range (cyclicShiftPerm n) := by
    ext σ
    constructor
    · rintro ⟨⟨k₁, k₂⟩, rfl⟩
      exact ⟨k₁ + k₂, (cyclicShiftPerm_mul n k₁ k₂).symm⟩
    · rintro ⟨k, rfl⟩
      refine ⟨(k, 0), ?_⟩
      dsimp only
      rw [cyclicShiftPerm_mul, add_zero]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun x ↦ by rw [hrange])),
    Set.card_range_of_injective (cyclicShiftPerm_injective n), ZMod.card]

end SubgroupAndCycleCollapse

section DiffusionAndFrequencyAnalysis

variable {α : Type*}

/-- Position-by-position Hamming distance between two lists (for equal-length inputs, counts the
number of indices where the lists differ). -/
def listHammingDist [DecidableEq α] : List α → List α → ℕ
  | [], [] => 0
  | a :: as, b :: bs => (if a = b then 0 else 1) + listHammingDist as bs
  | _, _ => 0

/-- `listHammingDist` of two empty lists is `0`. -/
@[simp]
theorem listHammingDist_nil [DecidableEq α] :
    listHammingDist ([] : List α) [] = 0 := by
  rfl

/-- `listHammingDist` of an empty list and a nonempty list defaults to `0`. -/
@[simp]
theorem listHammingDist_nil_cons [DecidableEq α] (b : α) (bs : List α) :
    listHammingDist ([] : List α) (b :: bs) = 0 := by
  rfl

/-- `listHammingDist` of a nonempty list and an empty list defaults to `0`. -/
@[simp]
theorem listHammingDist_cons_nil [DecidableEq α] (a : α) (as : List α) :
    listHammingDist (a :: as) ([] : List α) = 0 := by
  rfl

/-- Step equation for `listHammingDist` on cons lists. -/
@[simp]
theorem listHammingDist_cons [DecidableEq α] (a b : α) (as bs : List α) :
    listHammingDist (a :: as) (b :: bs) =
      (if a = b then 0 else 1) + listHammingDist as bs := by
  rfl

/-- `listHammingDist` is additive across equal-length list concatenation. -/
theorem listHammingDist_append [DecidableEq α] {u₁ u₂ v₁ v₂ : List α}
    (h : u₁.length = u₂.length) :
    listHammingDist (u₁ ++ v₁) (u₂ ++ v₂) = listHammingDist u₁ u₂ + listHammingDist v₁ v₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil => simp
    | cons _ _ => simp at h
  | cons a as ih =>
    cases u₂ with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, listHammingDist_cons, ih h]
      omega

/-- `listHammingDist` of two lists is bounded above by the length of the first list when they
have equal length. -/
theorem listHammingDist_le_length [DecidableEq α] {u v : List α} (h : u.length = v.length) :
    listHammingDist u v ≤ u.length := by
  induction u generalizing v with
  | nil =>
    cases v <;> simp at h ⊢
  | cons a as ih =>
    cases v with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have hrest := ih h
      simp only [listHammingDist_cons, List.length_cons]
      split_ifs <;> omega

/-- Mapping an injective function preserves `listHammingDist` identically. -/
theorem listHammingDist_map_injective {β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (u v : List α) :
    listHammingDist (u.map f) (v.map f) = listHammingDist u v := by
  induction u generalizing v with
  | nil =>
    cases v <;> rfl
  | cons a as ih =>
    cases v with
    | nil => rfl
    | cons b bs =>
      simp only [List.map_cons, listHammingDist_cons, hf.eq_iff, ih]

/-- Symbol-wise topological encryption preserves exact Hamming distance (`main.tex:83, 212, 303`):
modifying $d$ plaintext symbols alters exactly $d$ ciphertext symbols, with zero cross-symbol
diffusion. -/
theorem wordEncrypt_hammingDist_eq [DecidableEq α] (T₁ T₂ : Equiv.Perm α) (m₁ m₂ : List α) :
    listHammingDist (wordEncrypt T₁ T₂ m₁) (wordEncrypt T₁ T₂ m₂) = listHammingDist m₁ m₂ := by
  induction m₁ generalizing m₂ with
  | nil =>
    cases m₂ <;> simp
  | cons a as ih =>
    cases m₂ with
    | nil => simp
    | cons b bs =>
      simp only [wordEncrypt_cons, listHammingDist_cons,
        (symbolEncrypt_injective T₁ T₂).eq_iff, ih]

private theorem listHammingDist_assembleImage (bs₁ bs₂ : List Bool) :
    listHammingDist (assembleImage bs₁) (assembleImage bs₂) = listHammingDist bs₁ bs₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ <;> simp
  | cons b₁ t₁ ih =>
    cases bs₂ with
    | nil => simp
    | cons b₂ t₂ =>
      simp only [assembleImage_cons, listHammingDist_cons, renderBit_injective.eq_iff, ih]

private theorem toBinary_hammingDist_le {n : ℕ} [DecidableEq α] (w : ℕ) (e : α ≃ Fin n)
    (c₁ c₂ : List α) (hlen : c₁.length = c₂.length) :
    listHammingDist (toBinary w e c₁) (toBinary w e c₂) ≤ w * listHammingDist c₁ c₂ := by
  induction c₁ generalizing c₂ with
  | nil =>
    cases c₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases c₂ with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [toBinary_cons, toBinary_cons,
        listHammingDist_append (by simp), listHammingDist_cons]
      have htail := ih bs hlen
      by_cases hab : a = b
      · subst hab
        have hzero : listHammingDist (natToBits w (e a).val) (natToBits w (e a).val) = 0 := by
          have hself : ∀ l : List Bool, listHammingDist l l = 0 := by
            intro l
            induction l with
            | nil => rfl
            | cons x xs ihx => simp [ihx]
          exact hself _
        simp only [hzero, zero_add, ↓reduceIte]
        exact htail
      · have hhead : listHammingDist (natToBits w (e a).val) (natToBits w (e b).val) ≤ w := by
          simpa using listHammingDist_le_length
            (u := natToBits w (e a).val) (v := natToBits w (e b).val) (by simp)
        simp only [hab, ↓reduceIte, mul_add, mul_one]
        omega

/-- Tile-level diffusion bound for the symbol-wise Singularity Cipher (`main.tex:303`): for any
equal-length plaintexts $m_1, m_2$, the visual cipher images differ in at most
$w \cdot d_H(m_1, m_2)$ tiles (in particular, changing 1 plaintext symbol alters at most $w$
visual tiles, independent of message length). -/
theorem singularityEncrypt_hammingDist_le {n : ℕ} [DecidableEq α] (w : ℕ) (e : α ≃ Fin n)
    (K : Equiv.Perm α × Equiv.Perm α) (m₁ m₂ : List α) (hlen : m₁.length = m₂.length) :
    listHammingDist (singularityEncrypt w e K m₁) (singularityEncrypt w e K m₂) ≤
      w * listHammingDist m₁ m₂ := by
  rw [singularityEncrypt_eq_layers, singularityEncrypt_eq_layers, listHammingDist_assembleImage]
  have hlen' : (wordEncrypt K.1 K.2 m₁).length = (wordEncrypt K.1 K.2 m₂).length := by
    simpa using hlen
  calc
    listHammingDist (toBinary w e (wordEncrypt K.1 K.2 m₁))
        (toBinary w e (wordEncrypt K.1 K.2 m₂))
      ≤ w * listHammingDist (wordEncrypt K.1 K.2 m₁) (wordEncrypt K.1 K.2 m₂) :=
        toBinary_hammingDist_le w e _ _ hlen'
    _ = w * listHammingDist m₁ m₂ := by
        rw [wordEncrypt_hammingDist_eq]

/-- Ciphertext-only frequency invariance (`main.tex:313`): symbol-wise encryption preserves exact
symbol multiplicities up to relabeling by $E(c) = T_2(T_1(c))$. -/
theorem wordEncrypt_count_eq [DecidableEq α] (T₁ T₂ : Equiv.Perm α) (c : α) (m : List α) :
    (wordEncrypt T₁ T₂ m).count (symbolEncrypt T₁ T₂ c) = m.count c := by
  induction m with
  | nil => simp
  | cons a t ih =>
    simp only [wordEncrypt_cons, List.count_cons, beq_iff_eq,
      (symbolEncrypt_injective T₁ T₂).eq_iff, ih]

/-- Ciphertext-only equality-pattern invariance (`main.tex:313`): two ciphertext positions hold
equal symbols if and only if the corresponding plaintext positions hold equal symbols. -/
theorem wordEncrypt_getElem_eq_iff (T₁ T₂ : Equiv.Perm α) (m : List α) {i j : ℕ}
    (hi : i < m.length) (hj : j < m.length) :
    (wordEncrypt T₁ T₂ m)[i]'(by simpa using hi) = (wordEncrypt T₁ T₂ m)[j]'(by simpa using hj) ↔
      m[i] = m[j] := by
  rw [wordEncrypt_getElem T₁ T₂ m i hi, wordEncrypt_getElem T₁ T₂ m j hj]
  exact (symbolEncrypt_injective T₁ T₂).eq_iff

/-- Known-plaintext complete key recovery (`main.tex:313–318`): if a single known plaintext
$m \in \mathcal{A}^*$ contains at least $|\mathcal{A}| - 1$ distinct alphabet symbols, then its
visual cipher image uniquely determines the full effective permutation $T_2 \circ T_1$. -/
theorem known_plaintext_determines_cipher [Fintype α] [DecidableEq α]
    {n w : ℕ} (hw : 0 < w) (hn : n ≤ 2 ^ w) (e : α ≃ Fin n)
    {K K' : Equiv.Perm α × Equiv.Perm α} {m : List α}
    (hcov : Fintype.card α - 1 ≤ m.toFinset.card)
    (heq : singularityEncrypt w e K' m = singularityEncrypt w e K m) :
    K'.2 * K'.1 = K.2 * K.1 := by
  rw [singularityEncrypt_eq_layers, singularityEncrypt_eq_layers] at heq
  have hbin : toBinary w e (wordEncrypt K'.1 K'.2 m) = toBinary w e (wordEncrypt K.1 K.2 m) :=
    assembleImage_injective heq
  have hword : wordEncrypt K'.1 K'.2 m = wordEncrypt K.1 K.2 m :=
    toBinary_injective hw hn e hbin
  have hagree : ∀ x ∈ m.toFinset, (K'.2 * K'.1) x = (K.2 * K.1) x := by
    intro x hx
    have hmem : x ∈ m := List.mem_toFinset.mp hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have hi' : i < (wordEncrypt K'.1 K'.2 m).length := by simpa using hi
    have hget := congrArg (fun l : List α ↦ l[i]?) hword
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem (by simpa using hi)] at hget
    have hval := Option.some.inj hget
    rw [wordEncrypt_getElem K'.1 K'.2 m i hi, wordEncrypt_getElem K.1 K.2 m i hi,
      symbolEncrypt_eq_mul_apply, symbolEncrypt_eq_mul_apply] at hval
    exact hval
  ext x
  by_cases hx : x ∈ m.toFinset
  · exact hagree x hx
  · have hsub : m.toFinset ⊆ Finset.univ.erase x := by
      intro y hy
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ y⟩
      intro hyx
      subst hyx
      exact hx hy
    have hcard_erase : (Finset.univ.erase x).card = Fintype.card α - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    have hset_eq : m.toFinset = Finset.univ.erase x :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    by_contra hne
    let y : α := (K.2 * K.1).symm ((K'.2 * K'.1) x)
    have hy_map : (K.2 * K.1) y = (K'.2 * K'.1) x := by
      simp [y]
    have hyx : y ≠ x := by
      intro heq_yx
      have : (K.2 * K.1) x = (K'.2 * K'.1) x := by
        simpa [heq_yx] using hy_map
      exact hne this.symm
    have hy_mem : y ∈ m.toFinset := by
      rw [hset_eq]
      exact Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩
    have hy_agree : (K'.2 * K'.1) y = (K.2 * K.1) y := hagree y hy_mem
    have hinj : (K'.2 * K'.1) y = (K'.2 * K'.1) x := hy_agree.trans hy_map
    exact hyx ((K'.2 * K'.1).injective hinj)

/-- Corollary: a single known plaintext covering at least $|\mathcal{A}| - 1$ distinct symbols
uniquely determines Algorithm 2 decryption on **all** visual cipher images (`main.tex:313–318`). -/
theorem known_plaintext_determines_decrypt [Fintype α] [DecidableEq α]
    {n w : ℕ} (hw : 0 < w) (hn : n ≤ 2 ^ w) (e : α ≃ Fin n)
    {K K' : Equiv.Perm α × Equiv.Perm α} {m : List α}
    (hcov : Fintype.card α - 1 ≤ m.toFinset.card)
    (heq : singularityEncrypt w e K' m = singularityEncrypt w e K m)
    (img : List Dissection2D) :
    singularityDecrypt w hw e K' img = singularityDecrypt w hw e K img := by
  have hcomp := known_plaintext_determines_cipher hw hn e hcov heq
  exact singularityDecrypt_congr_comp w hw e hcomp img

end DiffusionAndFrequencyAnalysis

section NonVacuityWitnesses

/-- Concrete non-degenerate joint witness on the $n = 256$ Klein-bottle byte alphabet ($w = 8$):
verifies the cardinality $256$, the syntactic key-space bound $2^{3080} < (256!)^2$, the strict
collapse of the effective cipher space, and the existence of a componentwise-distinct key pair
decrypting identically. -/
theorem byteKlein_security_joint_witness :
    Fintype.card (ZMod (2 * 8) × ZMod 16) = 256 ∧
      2 ^ 3080 <
        Fintype.card (Equiv.Perm (ZMod (2 * 8) × ZMod 16) × Equiv.Perm (ZMod (2 * 8) × ZMod 16)) ∧
      Fintype.card (Set.range (effectiveCipherMap (α := ZMod (2 * 8) × ZMod 16))) <
        Fintype.card (Equiv.Perm (ZMod (2 * 8) × ZMod 16) × Equiv.Perm (ZMod (2 * 8) × ZMod 16)) ∧
      (∃ K' : Equiv.Perm (ZMod (2 * 8) × ZMod 16) × Equiv.Perm (ZMod (2 * 8) × ZMod 16),
        K'.1 ≠ kleinTwist 8 16 3 5 ∧ K'.2 ≠ kleinTwist 8 16 1 7 ∧
        (∀ m : List (ZMod (2 * 8) × ZMod 16),
          singularityDecrypt 8 (Nat.succ_pos 7) kleinByteEquiv K'
            (singularityEncrypt 8 kleinByteEquiv
              (kleinTwist 8 16 3 5, kleinTwist 8 16 1 7) m) = some m)) := by
  have hcard : Fintype.card (ZMod (2 * 8) × ZMod 16) = 256 := by
    rw [Fintype.card_prod, ZMod.card]
  refine ⟨hcard, ?_, ?_, ?_⟩
  · rw [combinedKeySpace_card, hcard]
    exact byteAlphabet_combinedKeySpace_lower_bound
  · exact effectiveKeySpace_lt_combined (by omega)
  · obtain ⟨K', h1, h2, _, hdec⟩ :=
      distinct_key_decrypts_identically (w := 8) (Nat.succ_pos 7) (by decide)
        (by omega) kleinByteEquiv (kleinTwist 8 16 3 5, kleinTwist 8 16 1 7)
    exact ⟨K', h1, h2, hdec⟩

end NonVacuityWitnesses

end Papers.arxiv_2507_21097

end
