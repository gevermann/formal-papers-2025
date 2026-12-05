module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feiran Yang, "Improving Efficiency in
   Federated Learning with Optimized Homomorphic Encryption", arXiv:2504.03002,
   https://arxiv.org/abs/2504.03002. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Selective-HE Federated Learning (`arXiv:2504.03002`)

Core mathematical definitions from Section 3 (Preliminaries) and Section 5 (Algorithm) of
Feiran Yang, *Improving Efficiency in Federated Learning with Optimized Homomorphic Encryption*
(`arXiv:2504.03002`).

## Main definitions

* `Papers.arxiv_2504_03002.localObjective`, `Papers.arxiv_2504_03002.dataWeight`,
  `Papers.arxiv_2504_03002.globalObjective`: local and globally weighted FL objectives
  (Definition 3.2, `main.tex:130-140`).
* `Papers.arxiv_2504_03002.SensitivityMap`, `Papers.arxiv_2504_03002.encIndices`,
  `Papers.arxiv_2504_03002.plainIndices`: parameter sensitivity maps and selective encryption
  threshold partitions (Definitions 3.9, 3.11, and 3.12, `main.tex:194-231`).
* `Papers.arxiv_2504_03002.selectiveCost`, `Papers.arxiv_2504_03002.fullEncryptionCost`:
  communication cost models for selective and full parameter encryption (Lemma 3.13,
  `main.tex:233-239`).
* `Papers.arxiv_2504_03002.HomomorphicScheme`,
  `Papers.arxiv_2504_03002.HomomorphicScheme.Correct`:
  general homomorphic encryption scheme `(KeyGen, Enc, Dec, Eval)` with circuit correctness
  (Definition 3.7, `main.tex:171-182`).
* `Papers.arxiv_2504_03002.LinearHEScheme`, `Papers.arxiv_2504_03002.LinearHEScheme.Correct`,
  `Papers.arxiv_2504_03002.LinearHEScheme.weightedAggregate`,
  `Papers.arxiv_2504_03002.LinearHEScheme.hashWeightedAggregate`:
  additively and scalarly homomorphic encryption with weighted and hash-weighted ciphertext
  aggregation (Section 5.2 and Step 4, `main.tex:324-405`, `main.tex:520-546`).
* `Papers.arxiv_2504_03002.SelectiveUpdate`, `Papers.arxiv_2504_03002.aggregateSelective`,
  `Papers.arxiv_2504_03002.reconstructGlobalUpdate`:
  split encrypted/plaintext client updates and server aggregation (Steps 3.4 and 4,
  `main.tex:489-546`).
* `Papers.arxiv_2504_03002.clipGradient`: Euclidean `L₂`-norm gradient clipping operator
  (Definition 3.19, `main.tex:286-296`).
-/

public section

namespace Papers.arxiv_2504_03002

/-! ### Section 3.1: Federated Learning Objectives -/

section FederatedLearning

variable {ι W Z : Type*}

/-- Local empirical objective function of a federated learning client holding finite dataset `D`
under loss `loss : W → Z → ℝ` (Definition 3.2, `main.tex:130-140`):
`F_i(w) = (1 / |D_i|) * ∑_{z ∈ D_i} loss w z`. -/
noncomputable def localObjective (loss : W → Z → ℝ) (D : Finset Z) (w : W) : ℝ :=
  (∑ z ∈ D, loss w z) / (D.card : ℝ)

/-- Data-proportional aggregation weight of client `i` among clients `s`
(Definition 3.2, `main.tex:139`):
`π_i = |D_i| / ∑_{j ∈ s} |D_j|`. -/
noncomputable def dataWeight (s : Finset ι) (D : ι → Finset Z) (i : ι) : ℝ :=
  ((D i).card : ℝ) / ∑ j ∈ s, ((D j).card : ℝ)

/-- Global federated learning objective function weighted by `wgt`
(Definition 3.2, `main.tex:137`):
`F(w) = ∑_{i ∈ s} π_i * F_i(w)`. -/
noncomputable def globalObjective (s : Finset ι) (wgt : ι → ℝ) (loss : W → Z → ℝ)
    (D : ι → Finset Z) (w : W) : ℝ :=
  ∑ i ∈ s, wgt i * localObjective loss (D i) w

/-- Data-proportional aggregation weights are nonnegative. -/
theorem dataWeight_nonneg (s : Finset ι) (D : ι → Finset Z) (i : ι) :
    0 ≤ dataWeight s D i := by
  unfold dataWeight
  positivity

/-- Data-proportional aggregation weights are at most `1` for every participating client. -/
theorem dataWeight_le_one {s : Finset ι} {D : ι → Finset Z} {i : ι} (hi : i ∈ s) :
    dataWeight s D i ≤ 1 := by
  unfold dataWeight
  have hle : ((D i).card : ℝ) ≤ ∑ j ∈ s, ((D j).card : ℝ) :=
    Finset.single_le_sum (fun j _ => Nat.cast_nonneg (D j).card) hi
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j (_ : j ∈ s) =>
      (Nat.cast_nonneg (D j).card : (0 : ℝ) ≤ _)) with hzero | hpos
  · rw [← hzero, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr hle

/-- Data-proportional weights sum to `1` whenever the total dataset size is positive. -/
theorem sum_dataWeight_eq_one {s : Finset ι} {D : ι → Finset Z}
    (hpos : 0 < ∑ j ∈ s, (D j).card) :
    ∑ i ∈ s, dataWeight s D i = 1 := by
  unfold dataWeight
  rw [← Finset.sum_div]
  have hne : (∑ j ∈ s, ((D j).card : ℝ)) ≠ 0 := by
    have hcast : (0 : ℝ) < ∑ j ∈ s, ((D j).card : ℝ) := by
      exact_mod_cast hpos
    exact hcast.ne'
  exact div_self hne

/-- With data-proportional weights on nonempty client datasets, the weighted global objective equals
the pooled empirical average across all clients (Definition 3.2, `main.tex:130-140`). -/
theorem globalObjective_dataWeight_eq_pooled {s : Finset ι} {D : ι → Finset Z}
    (hnonempty : ∀ i ∈ s, (D i).Nonempty) (loss : W → Z → ℝ) (w : W) :
    globalObjective s (dataWeight s D) loss D w =
      (∑ i ∈ s, ∑ z ∈ D i, loss w z) / ∑ j ∈ s, ((D j).card : ℝ) := by
  unfold globalObjective dataWeight localObjective
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hcard : ((D i).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (hnonempty i hi)).ne'
  field_simp [hcard]

end FederatedLearning

/-! ### Sections 3.2.1–3.2.2: Sensitivity Maps and Selective Parameter Encryption -/

section SelectiveEncryption

/-- A sensitivity map assigns a real sensitivity score to each coordinate of a `d`-dimensional
model parameter vector `w ∈ ℝ^d` (Definition 3.9, `main.tex:194-200`). -/
abbrev SensitivityMap (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)

/-- The set of coordinate indices exceeding threshold `τ`, selected for homomorphic encryption
(Definitions 3.11 and 3.12, `main.tex:212-231`):
`I_enc(τ) = { j | S(w)_j > τ }`. -/
noncomputable def encIndices {d : ℕ} (S : SensitivityMap d) (w : EuclideanSpace ℝ (Fin d))
    (τ : ℝ) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter fun j => τ < S w j

/-- The set of coordinate indices at or below threshold `τ`, transmitted in plaintext or with
lighter protection (Definitions 3.11 and 3.12, `main.tex:212-231`):
`I_plain(τ) = { j | S(w)_j ≤ τ }`. -/
noncomputable def plainIndices {d : ℕ} (S : SensitivityMap d) (w : EuclideanSpace ℝ (Fin d))
    (τ : ℝ) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter fun j => S w j ≤ τ

/-- Membership characterization for `encIndices`. -/
theorem mem_encIndices_iff {d : ℕ} (S : SensitivityMap d) (w : EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (j : Fin d) :
    j ∈ encIndices S w τ ↔ τ < S w j := by
  classical
  simp [encIndices]

/-- Membership characterization for `plainIndices`. -/
theorem mem_plainIndices_iff {d : ℕ} (S : SensitivityMap d) (w : EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (j : Fin d) :
    j ∈ plainIndices S w τ ↔ S w j ≤ τ := by
  classical
  simp [plainIndices]

/-- The encrypted and plaintext index sets are disjoint. -/
theorem disjoint_encIndices_plainIndices {d : ℕ} (S : SensitivityMap d)
    (w : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    Disjoint (encIndices S w τ) (plainIndices S w τ) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rw [mem_encIndices_iff] at hj1
  rw [mem_plainIndices_iff] at hj2
  linarith

/-- The encrypted and plaintext index sets cover all coordinates `{0, ..., d - 1}`. -/
theorem encIndices_union_plainIndices {d : ℕ} (S : SensitivityMap d)
    (w : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    encIndices S w τ ∪ plainIndices S w τ = Finset.univ := by
  ext j
  simp only [Finset.mem_union, mem_encIndices_iff, mem_plainIndices_iff, Finset.mem_univ, iff_true]
  exact lt_or_ge τ (S w j)

/-- The cardinalities of the encrypted and plaintext index sets sum to the parameter dimension `d`.
-/
theorem card_encIndices_add_card_plainIndices {d : ℕ} (S : SensitivityMap d)
    (w : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    (encIndices S w τ).card + (plainIndices S w τ).card = d := by
  have h := Finset.card_union_of_disjoint (disjoint_encIndices_plainIndices S w τ)
  rw [encIndices_union_plainIndices, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- Per-coordinate communication cost under selective parameter encryption
(Lemma 3.13, `main.tex:233-239`). -/
noncomputable def selectiveCoordCost {d : ℕ} (S : SensitivityMap d) (w : EuclideanSpace ℝ (Fin d))
    (τ cEnc cPlain : ℝ) (j : Fin d) : ℝ := by
  classical
  exact if j ∈ encIndices S w τ then cEnc else cPlain

/-- Per-coordinate cost on an encrypted coordinate equals `cEnc`. -/
theorem selectiveCoordCost_of_mem {d : ℕ} {S : SensitivityMap d} {w : EuclideanSpace ℝ (Fin d)}
    {τ cEnc cPlain : ℝ} {j : Fin d} (hj : j ∈ encIndices S w τ) :
    selectiveCoordCost S w τ cEnc cPlain j = cEnc := by
  classical
  simp only [selectiveCoordCost, hj, ↓reduceIte]

/-- Per-coordinate cost on a plaintext coordinate equals `cPlain`. -/
theorem selectiveCoordCost_of_not_mem {d : ℕ} {S : SensitivityMap d} {w : EuclideanSpace ℝ (Fin d)}
    {τ cEnc cPlain : ℝ} {j : Fin d} (hj : j ∉ encIndices S w τ) :
    selectiveCoordCost S w τ cEnc cPlain j = cPlain := by
  classical
  simp only [selectiveCoordCost, hj, ↓reduceIte]

/-- Total communication cost under selective parameter encryption
(Lemma 3.13, `main.tex:236`): `∑_j cost_j`. -/
noncomputable def selectiveCost {d : ℕ} (S : SensitivityMap d) (w : EuclideanSpace ℝ (Fin d))
    (τ cEnc cPlain : ℝ) : ℝ :=
  ∑ j : Fin d, selectiveCoordCost S w τ cEnc cPlain j

/-- Total communication cost is the sum of per-coordinate selective costs over `Fin d`. -/
theorem selectiveCost_eq_sum {d : ℕ} (S : SensitivityMap d) (w : EuclideanSpace ℝ (Fin d))
    (τ cEnc cPlain : ℝ) :
    selectiveCost S w τ cEnc cPlain = ∑ j : Fin d, selectiveCoordCost S w τ cEnc cPlain j := by
  rw [selectiveCost]

/-- Total communication cost when encrypting all `d` parameters (Lemma 3.13, `main.tex:238`):
`d * C_enc`. -/
def fullEncryptionCost (d : ℕ) (cEnc : ℝ) : ℝ :=
  (d : ℝ) * cEnc

/-- Full encryption cost equals `d * cEnc`. -/
theorem fullEncryptionCost_eq (d : ℕ) (cEnc : ℝ) :
    fullEncryptionCost d cEnc = (d : ℝ) * cEnc := by
  rw [fullEncryptionCost]

end SelectiveEncryption

/-! ### Section 3.2 & Section 5.2: Homomorphic Encryption Schemes -/

section HomomorphicSchemes

/-- A general homomorphic encryption scheme `(KeyGen, Enc, Dec, Eval)` over security parameter
`λ : ℕ`, key spaces `(PK, SK, EK)`, plaintext space `M`, and ciphertext space `C`
(Definition 3.7, `main.tex:171-182`). -/
@[ext]
structure HomomorphicScheme (PK SK EK M C : Type*) where
  /-- Key generation producing `(pk, sk, ek)` from security parameter `λ`. -/
  keyGen : ℕ → PMF (PK × SK × EK)
  /-- Probabilistic encryption of a plaintext `m` under public key `pk`. -/
  encrypt : PK → M → PMF C
  /-- Deterministic decryption of a ciphertext `ct` under secret key `sk`. -/
  decrypt : SK → C → M
  /-- Homomorphic evaluation of an `n`-ary operation `op` on ciphertexts under evaluation key `ek`.
  -/
  eval : EK → ∀ {n : ℕ}, ((Fin n → M) → M) → (Fin n → C) → PMF C

namespace HomomorphicScheme

variable {PK SK EK M C : Type*}

/-- Perfect encryption and evaluation correctness of a `HomomorphicScheme`
(Definition 3.7, `main.tex:178-180`; Theorem 3.14, `main.tex:247-255`). -/
structure Correct (E : HomomorphicScheme PK SK EK M C) : Prop where
  /-- Fresh ciphertexts decrypt to the encrypted plaintext under every supported key triple. -/
  decrypt_encrypt : ∀ (lam : ℕ) (keys : PK × SK × EK),
    keys ∈ (E.keyGen lam).support →
    ∀ (m : M) (ct : C), ct ∈ (E.encrypt keys.1 m).support →
      E.decrypt keys.2.1 ct = m
  /-- Evaluating `op` on ciphertexts decrypts to `op` applied to their decryptions. -/
  decrypt_eval : ∀ (lam : ℕ) (keys : PK × SK × EK),
    keys ∈ (E.keyGen lam).support →
    ∀ {n : ℕ} (op : (Fin n → M) → M) (cts : Fin n → C) (ctEval : C),
      ctEval ∈ (E.eval keys.2.2 op cts).support →
      E.decrypt keys.2.1 ctEval = op (fun i => E.decrypt keys.2.1 (cts i))

end HomomorphicScheme

/-- An additively and scalarly homomorphic encryption scheme over a semiring of public aggregation
weights `R` and `R`-module plaintext space `M` (Definitions 3.5–3.6 and Section 5.2 / Step 4,
`main.tex:154-169`, `main.tex:324-405`, `main.tex:520-546`). -/
@[ext]
structure LinearHEScheme (R : Type*) [Semiring R] (PK SK M C : Type*)
    [AddCommMonoid M] [Module R M] where
  /-- Key generation producing `(pk, sk)` from security parameter `λ`. -/
  keyGen : ℕ → PMF (PK × SK)
  /-- Probabilistic encryption of a plaintext `m` under public key `pk`. -/
  encrypt : PK → M → PMF C
  /-- Decryption of a ciphertext `ct` under secret key `sk`. -/
  decrypt : SK → C → M
  /-- Zero ciphertext representing an encryption of `0 : M`. -/
  zeroCt : PK → C
  /-- Homomorphic addition `⊕` of two ciphertexts. -/
  addCt : PK → C → C → C
  /-- Homomorphic scalar multiplication by a public weight `α : R`. -/
  smulCt : PK → R → C → C

namespace LinearHEScheme

variable {R : Type*} [Semiring R] {PK SK M C : Type*} [AddCommMonoid M] [Module R M]

/-- Correctness of a `LinearHEScheme`: encryption recovery plus homomorphic linearity of
`zeroCt`, `addCt`, and `smulCt` on supported key pairs (Theorem 6.1, `main.tex:571-619`). -/
structure Correct (E : LinearHEScheme R PK SK M C) : Prop where
  /-- Fresh ciphertexts decrypt to the encrypted plaintext. -/
  decrypt_encrypt : ∀ (lam : ℕ) (keys : PK × SK),
    keys ∈ (E.keyGen lam).support →
    ∀ (m : M) (ct : C), ct ∈ (E.encrypt keys.1 m).support →
      E.decrypt keys.2 ct = m
  /-- The zero ciphertext decrypts to `0`. -/
  decrypt_zero : ∀ (lam : ℕ) (keys : PK × SK),
    keys ∈ (E.keyGen lam).support →
    E.decrypt keys.2 (E.zeroCt keys.1) = 0
  /-- Homomorphic addition decrypts to plaintext addition. -/
  decrypt_add : ∀ (lam : ℕ) (keys : PK × SK),
    keys ∈ (E.keyGen lam).support →
    ∀ (c₁ c₂ : C),
      E.decrypt keys.2 (E.addCt keys.1 c₁ c₂) = E.decrypt keys.2 c₁ + E.decrypt keys.2 c₂
  /-- Homomorphic scalar multiplication decrypts to plaintext scalar multiplication. -/
  decrypt_smul : ∀ (lam : ℕ) (keys : PK × SK),
    keys ∈ (E.keyGen lam).support →
    ∀ (α : R) (c : C),
      E.decrypt keys.2 (E.smulCt keys.1 α c) = α • E.decrypt keys.2 c

/-- Fold homomorphic addition over a list of ciphertexts starting from `zeroCt`. -/
def sumCtList (E : LinearHEScheme R PK SK M C) (pk : PK) : List C → C
  | [] => E.zeroCt pk
  | c :: cs => E.addCt pk c (E.sumCtList pk cs)

@[simp]
theorem sumCtList_nil (E : LinearHEScheme R PK SK M C) (pk : PK) :
    E.sumCtList pk [] = E.zeroCt pk := by
  rw [sumCtList]

@[simp]
theorem sumCtList_cons (E : LinearHEScheme R PK SK M C) (pk : PK) (c : C) (cs : List C) :
    E.sumCtList pk (c :: cs) = E.addCt pk c (E.sumCtList pk cs) := by
  rw [sumCtList]

/-- Weighted homomorphic aggregation of `n` client ciphertexts using public weights `α`
(Step 4, `main.tex:527`; Theorem 6.1, `main.tex:579-593`):
`HE.Aggregate(pk, {c_i}, {α_i}) = ⨁_{i=0}^{n-1} (α_i ⊙ c_i)`. -/
def weightedAggregate (E : LinearHEScheme R PK SK M C) (pk : PK) {n : ℕ}
    (α : Fin n → R) (cts : Fin n → C) : C :=
  E.sumCtList pk ((List.finRange n).map fun i => E.smulCt pk (α i) (cts i))

/-- Expansion of `weightedAggregate` as a list fold of scalarly weighted ciphertexts. -/
theorem weightedAggregate_eq_sumCtList (E : LinearHEScheme R PK SK M C) (pk : PK) {n : ℕ}
    (α : Fin n → R) (cts : Fin n → C) :
    E.weightedAggregate pk α cts =
      E.sumCtList pk ((List.finRange n).map fun i => E.smulCt pk (α i) (cts i)) := by
  rw [weightedAggregate]

/-- Hash-weighted homomorphic aggregation from Section 5.2 (`main.tex:385-389`):
`c_agg = ⨁_{i=0}^{n-1} (H(c_i) ⊙ c_i)` where `hash : C → R`. -/
def hashWeightedAggregate (E : LinearHEScheme R PK SK M C) (pk : PK) {n : ℕ}
    (hash : C → R) (cts : Fin n → C) : C :=
  E.weightedAggregate pk (fun i => hash (cts i)) cts

/-- Hash-weighted aggregation is weighted aggregation with weights `i ↦ hash (cts i)`. -/
theorem hashWeightedAggregate_eq_weightedAggregate (E : LinearHEScheme R PK SK M C) (pk : PK)
    {n : ℕ} (hash : C → R) (cts : Fin n → C) :
    E.hashWeightedAggregate pk hash cts = E.weightedAggregate pk (fun i => hash (cts i)) cts := by
  rw [hashWeightedAggregate]

end LinearHEScheme

/-- A selectively encrypted client update splitting coordinates `Fin d` into an encrypted sensitive
part (for `j ∈ encSet`) and a plaintext part (for `j ∉ encSet`) (Steps 3.4 and 4,
`main.tex:489-546`). -/
@[ext]
structure SelectiveUpdate (d : ℕ) (M C : Type*) (encSet : Finset (Fin d)) where
  /-- Encrypted representation of each sensitive coordinate `j ∈ encSet`. -/
  encPart : (j : Fin d) → j ∈ encSet → C
  /-- Plaintext representation of each non-sensitive coordinate `j ∉ encSet`. -/
  plainPart : (j : Fin d) → j ∉ encSet → M

/-- Aggregate `n` selectively encrypted client updates with public weights `α`: sensitive
coordinates are combined homomorphically via `weightedAggregate`, while non-sensitive coordinates
are combined directly in plaintext (Step 4, `main.tex:520-546`). -/
@[expose, simps]
def aggregateSelective {R : Type*} [Semiring R] {PK SK M C : Type*}
    [AddCommMonoid M] [Module R M] (E : LinearHEScheme R PK SK M C) (pk : PK)
    {d n : ℕ} {encSet : Finset (Fin d)} (α : Fin n → R)
    (updates : Fin n → SelectiveUpdate d M C encSet) :
    SelectiveUpdate d M C encSet where
  encPart j hj := E.weightedAggregate pk α (fun i => (updates i).encPart j hj)
  plainPart j hj := ∑ i : Fin n, α i • (updates i).plainPart j hj

/-- Reconstruct a full plaintext vector in `Fin d → M` from a `SelectiveUpdate` by decrypting the
sensitive coordinates with `sk` and keeping the plaintext coordinates (Steps 3.4 and 4,
`main.tex:540-546`). -/
def reconstructGlobalUpdate {R : Type*} [Semiring R] {PK SK M C : Type*}
    [AddCommMonoid M] [Module R M] (E : LinearHEScheme R PK SK M C) (sk : SK)
    {d : ℕ} {encSet : Finset (Fin d)} (u : SelectiveUpdate d M C encSet) : Fin d → M :=
  fun j =>
    if hj : j ∈ encSet then
      E.decrypt sk (u.encPart j hj)
    else
      u.plainPart j hj

/-- Reconstructing an encrypted coordinate decrypts its ciphertext entry. -/
theorem reconstructGlobalUpdate_of_mem {R : Type*} [Semiring R] {PK SK M C : Type*}
    [AddCommMonoid M] [Module R M] (E : LinearHEScheme R PK SK M C) (sk : SK)
    {d : ℕ} {encSet : Finset (Fin d)} (u : SelectiveUpdate d M C encSet)
    {j : Fin d} (hj : j ∈ encSet) :
    reconstructGlobalUpdate E sk u j = E.decrypt sk (u.encPart j hj) := by
  simp only [reconstructGlobalUpdate, hj, ↓reduceDIte]

/-- Reconstructing a plaintext coordinate returns its plaintext entry unchanged. -/
theorem reconstructGlobalUpdate_of_not_mem {R : Type*} [Semiring R] {PK SK M C : Type*}
    [AddCommMonoid M] [Module R M] (E : LinearHEScheme R PK SK M C) (sk : SK)
    {d : ℕ} {encSet : Finset (Fin d)} (u : SelectiveUpdate d M C encSet)
    {j : Fin d} (hj : j ∉ encSet) :
    reconstructGlobalUpdate E sk u j = u.plainPart j hj := by
  simp only [reconstructGlobalUpdate, hj, ↓reduceDIte]

end HomomorphicSchemes

/-! ### Section 3.2.3: Gradient Clipping -/

section GradientClipping

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `L₂`-norm gradient clipping to radius `C` (Definition 3.19, `main.tex:286-296`):
leaves `g` unchanged if `‖g‖ ≤ C` and rescales `g` to `(C / ‖g‖) • g` otherwise. -/
noncomputable def clipGradient (C : ℝ) (g : E) : E :=
  if ‖g‖ ≤ C then g else (C / ‖g‖) • g

/-- Clipping leaves vectors already within radius `C` unchanged. -/
theorem clipGradient_eq_self_of_norm_le {C : ℝ} {g : E} (hg : ‖g‖ ≤ C) :
    clipGradient C g = g := by
  simp only [clipGradient, hg, ↓reduceIte]

/-- For every nonnegative clipping bound `C`, the clipped gradient satisfies
`‖clipGradient C g‖ ≤ C` (Definition 3.19, `main.tex:289`). -/
theorem norm_clipGradient_le {C : ℝ} (hC : 0 ≤ C) (g : E) :
    ‖clipGradient C g‖ ≤ C := by
  unfold clipGradient
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖g‖ := lt_of_le_of_lt hC (not_le.mp h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hC hpos.le),
      div_mul_cancel₀ C hpos.ne']

/-- Any two gradients clipped to radius `C ≥ 0` differ in norm by at most `2 * C`, giving the
replacement-adjacency `L₂`-sensitivity bound used in DP-FL (Definition 3.19, `main.tex:286-296`). -/
theorem norm_clipGradient_sub_le {C : ℝ} (hC : 0 ≤ C) (g₁ g₂ : E) :
    ‖clipGradient C g₁ - clipGradient C g₂‖ ≤ 2 * C := by
  calc ‖clipGradient C g₁ - clipGradient C g₂‖
      ≤ ‖clipGradient C g₁‖ + ‖clipGradient C g₂‖ := norm_sub_le _ _
    _ ≤ C + C := add_le_add (norm_clipGradient_le hC g₁) (norm_clipGradient_le hC g₂)
    _ = 2 * C := by ring

end GradientClipping

end Papers.arxiv_2504_03002
