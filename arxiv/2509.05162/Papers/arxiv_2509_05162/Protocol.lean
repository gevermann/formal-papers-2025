module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Bottoni, Giulio Zizzo, Stefano
   Braghin, Alberto Trombetta, "Verifiability and Privacy in Federated Learning through
   Context-Hiding Multi-Key Homomorphic Authenticators", arXiv:2509.05162,
   https://arxiv.org/abs/2509.05162. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05162.HomomorphicAuthenticator
public import Papers.arxiv_2509_05162.SecureAggregation

import Mathlib.Tactic.Ring

/-!
# Verifiable Federated Learning Protocol and Communication Complexity (Sections 4.1 & 5.3)

Formalizes the four-phase Secure and Verifiable Federated Aggregation Protocol of Algorithm 1
(`algo:phases`, `main.tex:193-261`) and Section 4.1 (`subsec:protocol`, Equations (1)–(12),
`main.tex:190-338`), together with the repaired masked-update authentication variant and the
communication overhead analysis of Section 5.3 (`main.tex:447-472`, Table 2) of Bottoni,
Zizzo, Braghin, and Trombetta (`arXiv:2509.05162`).

## Main definitions

- `Papers.arxiv_2509_05162.matrixCol`, `Papers.arxiv_2509_05162.federatedAverage`:
  column extraction `x_j^(k) ∈ R^d` (`main.tex:292`) and federated average
  `(∑_{k ∈ S} X^(k)) / |S|` (`main.tex:251,334`).
- `Papers.arxiv_2509_05162.aggregatorUnmask`, `Papers.arxiv_2509_05162.aggregatorEval`:
  Phase 2 server aggregation (`main.tex:231,235,316,319`).
- `Papers.arxiv_2509_05162.verifyColumn`, `Papers.arxiv_2509_05162.verifyAllColumns`,
  `Papers.arxiv_2509_05162.clientFinalize`: Phase 3 client verification, rejection on any
  failing column, and post-acceptance averaging (`main.tex:245-258,326-337`).
- `Papers.arxiv_2509_05162.clientAuthBytes`, `Papers.arxiv_2509_05162.elementwiseAuthBytes`:
  communication overhead comparison between column-vector and element-wise authentication
  (`main.tex:447-472`).

## Main results

- `Papers.arxiv_2509_05162.honestExecution_verifyAll_eq_true`,
  `Papers.arxiv_2509_05162.honestExecution_finalize_eq_average`: honest execution of
  Algorithm 1 verifies every column and outputs the exact federated average.
- `Papers.arxiv_2509_05162.repairedExecution_verifyAll_eq_true`,
  `Papers.arxiv_2509_05162.repairedExecution_finalize_eq_average`: authenticating the masked
  columns `c_j^(k)` preserves exact verification against the unmasked aggregate and exact
  federated averaging (because pairwise masks cancel column-wise).
- `Papers.arxiv_2509_05162.clientFinalize_eq_none_of_column_reject`: any single failing
  column causes Phase 3 to reject the round (`main.tex:254-257,337`).
- `Papers.arxiv_2509_05162.elementwiseAuthBytes_eq_mul_clientAuthBytes`: column-vector
  authentication saves a factor of `d` over element-wise authentication while keeping
  server-to-client authenticator count independent of `d` and `|S|`.
-/

public section

namespace Papers.arxiv_2509_05162

section MatrixOperations

variable {Id R F : Type*}

/-- The `j`-th column `x_j ∈ R^d` of a `d × m` model update matrix (`main.tex:292`). -/
def matrixCol {d m : ℕ} (M : Matrix (Fin d) (Fin m) R) (j : Fin m) : Fin d → R :=
  fun i ↦ M i j

/-- Entry evaluation of `matrixCol`. -/
@[simp] theorem matrixCol_apply {d m : ℕ} (M : Matrix (Fin d) (Fin m) R) (j : Fin m) (i : Fin d) :
    matrixCol M j i = M i j := by rfl

/-- Column extraction commutes with finite sums of matrices. -/
theorem matrixCol_sum {d m : ℕ} [AddCommMonoid R] (S : Finset Id)
    (X : Id → Matrix (Fin d) (Fin m) R) (j : Fin m) :
    matrixCol (∑ k ∈ S, X k) j = ∑ k ∈ S, matrixCol (X k) j := by
  funext i
  simp [matrixCol, Matrix.sum_apply, Finset.sum_apply]

/-- Column extraction over subtype `S` agrees with the sum over `S`. -/
theorem sum_subtype_matrixCol {d m : ℕ} [AddCommMonoid R] (S : Finset Id)
    (X : Id → Matrix (Fin d) (Fin m) R) (j : Fin m) :
    ∑ k : S, matrixCol (X k.1) j = matrixCol (∑ k ∈ S, X k) j := by
  rw [Finset.univ_eq_attach, Finset.sum_attach S (fun k ↦ matrixCol (X k) j), matrixCol_sum]

/-- Two matrices are equal iff all of their columns are equal. -/
theorem matrix_eq_iff_col_eq {d m : ℕ} (A B : Matrix (Fin d) (Fin m) R) :
    A = B ↔ ∀ j : Fin m, matrixCol A j = matrixCol B j := by
  constructor
  · intro h j; subst h; rfl
  · intro h
    ext i j
    exact congrFun (h j) i

/-- Entry-wise federated average `(∑_{k ∈ S} X^(k)) / |S|` (`main.tex:251,334`). -/
def federatedAverage {d m : ℕ} [DivisionRing F] (S : Finset Id)
    (X : Id → Matrix (Fin d) (Fin m) F) : Matrix (Fin d) (Fin m) F :=
  fun i j ↦ (∑ k ∈ S, X k i j) / (S.card : F)

/-- Column-wise sum of masked matrices equals the column-wise sum of unmasked matrices. -/
theorem sum_subtype_matrixCol_maskMatrix {d m : ℕ} [LinearOrder Id] [AddCommGroup R]
    (S : Finset Id) (pad : Id → Id → Matrix (Fin d) (Fin m) R)
    (hsymm : ∀ u ∈ S, ∀ v ∈ S, pad u v = pad v u)
    (X : Id → Matrix (Fin d) (Fin m) R) (j : Fin m) :
    ∑ k : S, matrixCol (maskMatrix S pad X k.1) j = ∑ k : S, matrixCol (X k.1) j := by
  rw [sum_subtype_matrixCol, sum_subtype_matrixCol, ← unmaskMatrix_eq_sum,
    unmaskMatrix_maskMatrix S pad hsymm X]

end MatrixOperations

section ProtocolPhases

variable {Id R F PP MSK SK VK Sig : Type*}

/-- Phase 2 (Eq. (3)/(9), `main.tex:231,316`): aggregator unmasks the matrix updates. -/
def aggregatorUnmask {d m : ℕ} [AddCommMonoid R] (S : Finset Id)
    (C : Id → Matrix (Fin d) (Fin m) R) : Matrix (Fin d) (Fin m) R :=
  unmaskMatrix S C

/-- Phase 2 (Eq. (4)/(10), `main.tex:235,319`): aggregator homomorphically evaluates the
column authenticators for each column `j ∈ Fin m`. -/
def aggregatorEval {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig)
    (pp : PP) (S : Finset Id) (σ : Fin m → S → Sig) (j : Fin m) : Sig :=
  scheme.eval pp S (σ j)

/-- Phase 3 (Eq. (5)/(11), `main.tex:246,326`): client verifies column `j` of the broadcast
aggregate matrix against the broadcast column authenticator `σAgg j` using bulletin-board keys
`vk : S → VK`. -/
def verifyColumn {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig)
    (pp : PP) (S : Finset Id) (vk : S → VK)
    (XAgg : Matrix (Fin d) (Fin m) R) (σAgg : Fin m → Sig) (j : Fin m) : Bool :=
  scheme.ver pp S vk (matrixCol XAgg j) (σAgg j)

/-- Column verification delegates directly to `scheme.ver` on column `j`. -/
theorem verifyColumn_eq_ver {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig)
    (pp : PP) (S : Finset Id) (vk : S → VK)
    (XAgg : Matrix (Fin d) (Fin m) R) (σAgg : Fin m → Sig) (j : Fin m) :
    verifyColumn scheme pp S vk XAgg σAgg j = scheme.ver pp S vk (matrixCol XAgg j) (σAgg j) := by
  rfl

/-- Phase 3 (`main.tex:248-257,331-337`): accepts iff every column `j ∈ Fin m` verifies. -/
def verifyAllColumns {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig)
    (pp : PP) (S : Finset Id) (vk : S → VK)
    (XAgg : Matrix (Fin d) (Fin m) R) (σAgg : Fin m → Sig) : Bool :=
  decide (∀ j : Fin m, verifyColumn scheme pp S vk XAgg σAgg j = true)

/-- Characterization of `verifyAllColumns = true` as universal column verification. -/
theorem verifyAllColumns_eq_true_iff {d m : ℕ}
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig)
    (pp : PP) (S : Finset Id) (vk : S → VK)
    (XAgg : Matrix (Fin d) (Fin m) R) (σAgg : Fin m → Sig) :
    verifyAllColumns scheme pp S vk XAgg σAgg = true ↔
      ∀ j : Fin m, verifyColumn scheme pp S vk XAgg σAgg j = true := by
  simp [verifyAllColumns]

/-- Phase 3 completion (`main.tex:248-258,331-337`): if all columns verify, accept and output
the averaged matrix `XAgg / |S|`; otherwise reject (`none`). -/
def clientFinalize {d m : ℕ} [DivisionRing F]
    (scheme : MKHomAuth Id (Fin d → F) PP MSK SK VK Sig)
    (pp : PP) (S : Finset Id) (vk : S → VK)
    (XAgg : Matrix (Fin d) (Fin m) F) (σAgg : Fin m → Sig) :
    Option (Matrix (Fin d) (Fin m) F) :=
  if verifyAllColumns scheme pp S vk XAgg σAgg then
    some (fun i j ↦ XAgg i j / (S.card : F))
  else
    none

/-- If any column fails verification, Phase 3 rejects the aggregation round (`main.tex:254-257`). -/
theorem clientFinalize_eq_none_of_column_reject {d m : ℕ} [DivisionRing F]
    (scheme : MKHomAuth Id (Fin d → F) PP MSK SK VK Sig)
    (pp : PP) (S : Finset Id) (vk : S → VK)
    (XAgg : Matrix (Fin d) (Fin m) F) (σAgg : Fin m → Sig)
    {j : Fin m} (hrej : verifyColumn scheme pp S vk XAgg σAgg j = false) :
    clientFinalize scheme pp S vk XAgg σAgg = none := by
  have hall : verifyAllColumns scheme pp S vk XAgg σAgg = false := by
    cases h : verifyAllColumns scheme pp S vk XAgg σAgg
    · rfl
    · have hj := (verifyAllColumns_eq_true_iff scheme pp S vk XAgg σAgg).mp h j
      rw [hrej] at hj
      exact absurd hj (by decide)
  simp [clientFinalize, hall]

/-- Whenever verification passes and `XAgg = ∑ k ∈ S, X k`, Phase 3 outputs the exact
federated average `federatedAverage S X` (`main.tex:251,334`). -/
theorem clientFinalize_eq_average_of_accepted_aggregate {d m : ℕ} [DivisionRing F]
    (scheme : MKHomAuth Id (Fin d → F) PP MSK SK VK Sig)
    (pp : PP) (S : Finset Id) (vk : S → VK)
    (X : Id → Matrix (Fin d) (Fin m) F)
    (XAgg : Matrix (Fin d) (Fin m) F) (σAgg : Fin m → Sig)
    (hacc : verifyAllColumns scheme pp S vk XAgg σAgg = true)
    (hagg : XAgg = ∑ k ∈ S, X k) :
    clientFinalize scheme pp S vk XAgg σAgg = some (federatedAverage S X) := by
  subst hagg
  simp only [clientFinalize, hacc, ↓reduceIte, Matrix.sum_apply]
  rfl

/-- **Honest Execution Column Verification (Algorithm 1, `main.tex:193-261`)**:
When clients mask `X` with symmetric pairwise pads and authenticate each unmasked column
`x_j^(k)`, honest Phase 2 aggregation passes Phase 3 verification on every column `j`. -/
theorem honestExecution_verifyColumn_eq_true {d m : ℕ} [LinearOrder Id] [AddCommGroup R]
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig)
    (hcorr : scheme.HomomorphicCorrect)
    {q : PP × MSK} (hq : q ∈ scheme.setup.support)
    (S : Finset Id) (keys : S → SK × VK)
    (hkeys : ∀ u : S, keys u ∈ (scheme.keyGen q.1 q.2 u.1).support)
    (pad : Id → Id → Matrix (Fin d) (Fin m) R)
    (hsymm : ∀ u ∈ S, ∀ v ∈ S, pad u v = pad v u)
    (X : Id → Matrix (Fin d) (Fin m) R)
    (σ : Fin m → S → Sig)
    (hσ : ∀ j (u : S), σ j u ∈ (scheme.auth q.1 (keys u).1 (matrixCol (X u.1) j)).support)
    (j : Fin m) :
    verifyColumn scheme q.1 S (fun u ↦ (keys u).2)
      (aggregatorUnmask S (maskMatrix S pad X))
      (aggregatorEval scheme q.1 S σ) j = true := by
  simp only [verifyColumn, aggregatorUnmask, aggregatorEval]
  rw [unmaskMatrix_maskMatrix S pad hsymm X, ← sum_subtype_matrixCol]
  exact hcorr.ver_eval hq S keys hkeys (fun u ↦ matrixCol (X u.1) j) (σ j) (hσ j)

/-- **Honest Execution Full Verification (Algorithm 1, `main.tex:193-261`)**. -/
theorem honestExecution_verifyAll_eq_true {d m : ℕ} [LinearOrder Id] [AddCommGroup R]
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig)
    (hcorr : scheme.HomomorphicCorrect)
    {q : PP × MSK} (hq : q ∈ scheme.setup.support)
    (S : Finset Id) (keys : S → SK × VK)
    (hkeys : ∀ u : S, keys u ∈ (scheme.keyGen q.1 q.2 u.1).support)
    (pad : Id → Id → Matrix (Fin d) (Fin m) R)
    (hsymm : ∀ u ∈ S, ∀ v ∈ S, pad u v = pad v u)
    (X : Id → Matrix (Fin d) (Fin m) R)
    (σ : Fin m → S → Sig)
    (hσ : ∀ j (u : S), σ j u ∈ (scheme.auth q.1 (keys u).1 (matrixCol (X u.1) j)).support) :
    verifyAllColumns scheme q.1 S (fun u ↦ (keys u).2)
      (aggregatorUnmask S (maskMatrix S pad X))
      (aggregatorEval scheme q.1 S σ) = true :=
  (verifyAllColumns_eq_true_iff _ _ _ _ _ _).mpr fun j ↦
    honestExecution_verifyColumn_eq_true scheme hcorr hq S keys hkeys pad hsymm X σ hσ j

/-- **Honest Execution End-to-End Correctness (Algorithm 1, `main.tex:193-261,334`)**:
Honest execution of Phases 0–3 accepts and yields the exact federated average
`(∑_{k ∈ S} X^(k)) / |S|`. -/
theorem honestExecution_finalize_eq_average {d m : ℕ} [LinearOrder Id] [DivisionRing F]
    (scheme : MKHomAuth Id (Fin d → F) PP MSK SK VK Sig)
    (hcorr : scheme.HomomorphicCorrect)
    {q : PP × MSK} (hq : q ∈ scheme.setup.support)
    (S : Finset Id) (keys : S → SK × VK)
    (hkeys : ∀ u : S, keys u ∈ (scheme.keyGen q.1 q.2 u.1).support)
    (pad : Id → Id → Matrix (Fin d) (Fin m) F)
    (hsymm : ∀ u ∈ S, ∀ v ∈ S, pad u v = pad v u)
    (X : Id → Matrix (Fin d) (Fin m) F)
    (σ : Fin m → S → Sig)
    (hσ : ∀ j (u : S), σ j u ∈ (scheme.auth q.1 (keys u).1 (matrixCol (X u.1) j)).support) :
    clientFinalize scheme q.1 S (fun u ↦ (keys u).2)
      (aggregatorUnmask S (maskMatrix S pad X))
      (aggregatorEval scheme q.1 S σ) = some (federatedAverage S X) :=
  clientFinalize_eq_average_of_accepted_aggregate scheme q.1 S (fun u ↦ (keys u).2) X _ _
    (honestExecution_verifyAll_eq_true scheme hcorr hq S keys hkeys pad hsymm X σ hσ)
    (unmaskMatrix_maskMatrix S pad hsymm X)

/-- **Repaired Phase-1 Column Verification (`Auth(sk_k, c_j^(k))`)**:
When clients authenticate their *masked* columns `c_j^(k)` instead of unmasked `x_j^(k)`,
pairwise mask cancellation (`∑_{k ∈ S} c_j^(k) = ∑_{k ∈ S} x_j^(k)`) ensures that Phase 2
homomorphic aggregation still verifies against the unmasked aggregate matrix. -/
theorem repairedExecution_verifyColumn_eq_true {d m : ℕ} [LinearOrder Id] [AddCommGroup R]
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig)
    (hcorr : scheme.HomomorphicCorrect)
    {q : PP × MSK} (hq : q ∈ scheme.setup.support)
    (S : Finset Id) (keys : S → SK × VK)
    (hkeys : ∀ u : S, keys u ∈ (scheme.keyGen q.1 q.2 u.1).support)
    (pad : Id → Id → Matrix (Fin d) (Fin m) R)
    (hsymm : ∀ u ∈ S, ∀ v ∈ S, pad u v = pad v u)
    (X : Id → Matrix (Fin d) (Fin m) R)
    (σ : Fin m → S → Sig)
    (hσ : ∀ j (u : S),
      σ j u ∈ (scheme.auth q.1 (keys u).1 (matrixCol (maskMatrix S pad X u.1) j)).support)
    (j : Fin m) :
    verifyColumn scheme q.1 S (fun u ↦ (keys u).2)
      (aggregatorUnmask S (maskMatrix S pad X))
      (aggregatorEval scheme q.1 S σ) j = true := by
  simp only [verifyColumn, aggregatorUnmask, aggregatorEval]
  rw [unmaskMatrix_maskMatrix S pad hsymm X, ← sum_subtype_matrixCol,
    ← sum_subtype_matrixCol_maskMatrix S pad hsymm X j]
  exact hcorr.ver_eval hq S keys hkeys (fun u ↦ matrixCol (maskMatrix S pad X u.1) j) (σ j) (hσ j)

/-- **Repaired Phase-1 Full Verification (`Auth(sk_k, c_j^(k))`)**. -/
theorem repairedExecution_verifyAll_eq_true {d m : ℕ} [LinearOrder Id] [AddCommGroup R]
    (scheme : MKHomAuth Id (Fin d → R) PP MSK SK VK Sig)
    (hcorr : scheme.HomomorphicCorrect)
    {q : PP × MSK} (hq : q ∈ scheme.setup.support)
    (S : Finset Id) (keys : S → SK × VK)
    (hkeys : ∀ u : S, keys u ∈ (scheme.keyGen q.1 q.2 u.1).support)
    (pad : Id → Id → Matrix (Fin d) (Fin m) R)
    (hsymm : ∀ u ∈ S, ∀ v ∈ S, pad u v = pad v u)
    (X : Id → Matrix (Fin d) (Fin m) R)
    (σ : Fin m → S → Sig)
    (hσ : ∀ j (u : S),
      σ j u ∈ (scheme.auth q.1 (keys u).1 (matrixCol (maskMatrix S pad X u.1) j)).support) :
    verifyAllColumns scheme q.1 S (fun u ↦ (keys u).2)
      (aggregatorUnmask S (maskMatrix S pad X))
      (aggregatorEval scheme q.1 S σ) = true :=
  (verifyAllColumns_eq_true_iff _ _ _ _ _ _).mpr fun j ↦
    repairedExecution_verifyColumn_eq_true scheme hcorr hq S keys hkeys pad hsymm X σ hσ j

/-- **Repaired Phase-1 End-to-End Correctness**: Authenticating masked columns yields the exact
same verified federated average `federatedAverage S X`. -/
theorem repairedExecution_finalize_eq_average {d m : ℕ} [LinearOrder Id] [DivisionRing F]
    (scheme : MKHomAuth Id (Fin d → F) PP MSK SK VK Sig)
    (hcorr : scheme.HomomorphicCorrect)
    {q : PP × MSK} (hq : q ∈ scheme.setup.support)
    (S : Finset Id) (keys : S → SK × VK)
    (hkeys : ∀ u : S, keys u ∈ (scheme.keyGen q.1 q.2 u.1).support)
    (pad : Id → Id → Matrix (Fin d) (Fin m) F)
    (hsymm : ∀ u ∈ S, ∀ v ∈ S, pad u v = pad v u)
    (X : Id → Matrix (Fin d) (Fin m) F)
    (σ : Fin m → S → Sig)
    (hσ : ∀ j (u : S),
      σ j u ∈ (scheme.auth q.1 (keys u).1 (matrixCol (maskMatrix S pad X u.1) j)).support) :
    clientFinalize scheme q.1 S (fun u ↦ (keys u).2)
      (aggregatorUnmask S (maskMatrix S pad X))
      (aggregatorEval scheme q.1 S σ) = some (federatedAverage S X) :=
  clientFinalize_eq_average_of_accepted_aggregate scheme q.1 S (fun u ↦ (keys u).2) X _ _
    (repairedExecution_verifyAll_eq_true scheme hcorr hq S keys hkeys pad hsymm X σ hσ)
    (unmaskMatrix_maskMatrix S pad hsymm X)

end ProtocolPhases

section CommunicationOverhead

/-- Number of authenticators transmitted by one client for a `d × m` update matrix
(one per column, independent of column length `d`; Section 5.3, `main.tex:451`). -/
def clientToServerAuthCount (m : ℕ) : ℕ := m

/-- Number of aggregated authenticators broadcast by the server per client
(one per column, independent of `d` and active client count `|S|`; `main.tex:454,470`). -/
def serverToClientAuthCount (m : ℕ) : ℕ := m

/-- Authenticator payload transmitted per client under column-vector authentication
(`main.tex:451`). -/
def clientAuthBytes (m sigBytes : ℕ) : ℕ := m * sigBytes

/-- Authenticator payload under naive per-element authentication for a `d × m` matrix. -/
def elementwiseAuthBytes (d m sigBytes : ℕ) : ℕ := d * m * sigBytes

/-- Column-vector authentication reduces authenticator communication by an exact factor of `d`
compared to authenticating individual matrix entries (`main.tex:101,310,451`). -/
theorem elementwiseAuthBytes_eq_mul_clientAuthBytes (d m sigBytes : ℕ) :
    elementwiseAuthBytes d m sigBytes = d * clientAuthBytes m sigBytes := by
  simp only [elementwiseAuthBytes, clientAuthBytes]
  ring

/-- For column length `d ≥ 1`, column-vector authentication never exceeds element-wise
authentication. -/
theorem clientAuthBytes_le_elementwiseAuthBytes {d : ℕ} (hd : 1 ≤ d) (m sigBytes : ℕ) :
    clientAuthBytes m sigBytes ≤ elementwiseAuthBytes d m sigBytes := by
  rw [elementwiseAuthBytes_eq_mul_clientAuthBytes]
  exact Nat.le_mul_of_pos_left _ hd

/-- For `bilinearMKHomAuth`, each client's column authenticator and each server-aggregated column
authenticator occupy `3` group elements (`Λ, R, S ∈ G₁`), so the total authenticator group-element
count for `m` columns is `3 * m`, independent of `d` and `|S|` (`main.tex:173,451,454`). -/
theorem bilinear_total_auth_group_elements (m : ℕ) :
    clientAuthBytes m bilinearSigGroupElements = 3 * m := by
  rw [clientAuthBytes, bilinearSigGroupElements_eq, mul_comm]

end CommunicationOverhead

end Papers.arxiv_2509_05162
