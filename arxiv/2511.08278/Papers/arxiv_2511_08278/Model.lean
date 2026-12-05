module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Haobo Jia, Zhuqing Jia, "Robust
   Dynamic Coded Distributed Storage with Partially Storage Constrained Servers",
   arXiv:2511.08278 (v1), https://arxiv.org/abs/2511.08278v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_08278/README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional

/-!
# System Model and Linear-Programming Bounds for Partially Storage-Constrained RDCDS

Information-theoretic system model, read/update operations, operational trajectories, steady-state
and update-threshold predicates, and linear-programming feasible sets for Robust Dynamic Coded
Distributed Storage (RDCDS) with partially storage-constrained servers, formalized from
`rdcds.tex` (`arXiv:2511.08278v1`).

## Main declarations

- `RDCDSParams`, `RDCDSParams.N_pos`, `RDCDSParams.Kc_pos`, `RDCDSParams.Rr_pos`,
  `RDCDSParams.L_pos`, `RDCDSParams.omega`, `RDCDSParams.omega_lt_Rr`,
  `RDCDSParams.omega_le_Rr`, `RDCDSParams.omega_lt_N`.
- `StorageState`, `ReadStep`, `ReadStep.downloadCost`, `ReadStep.downloadCost_nonneg`,
  `UpdateStep`, `UpdateStep.uploadCost`, `UpdateStep.uploadCost_nonneg`.
- `OperationStep`, `RDCDSTrajectory`, `SteadyStateAt`, `SteadyStateAt.elim`,
  `HasUpdateThreshold`.
- `feasibleDSet`, `feasibleUSet`, `minDownloadLP`, `minUploadLP`, `minDownloadLP_bddBelow`,
  `minUploadLP_bddBelow`, `feasibleDSet_nonempty`, `feasibleUSet_nonempty`,
  `minDownloadLP_nonneg`, `minUploadLP_nonneg`, `minDownloadLP_le_of_mem`, `le_minDownloadLP`,
  `minUploadLP_le_of_mem`, `le_minUploadLP`.

## Source correspondence

In `rdcds.tex` (`arXiv:2511.08278v1`):
- Section II (`Problem Statement`): `RDCDSParams`, `StorageState`, `ReadStep`,
  `ReadStep.downloadCost`, `UpdateStep`, `UpdateStep.uploadCost`, `OperationStep`,
  `RDCDSTrajectory`, `SteadyStateAt`, `HasUpdateThreshold`. Note that `ReadStep.stor_eq` models the
  prose specification that every server's storage is untouched by a read operation.
- Section III (`Main Results`): `RDCDSParams.omega`, `feasibleDSet`,
  `feasibleUSet`, `minDownloadLP`, `minUploadLP`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory InformationTheory

namespace Papers.arxiv_2511_08278

private lemma log_card_field_pos (F : Type*) [Field F] [Fintype F] :
    0 < Real.log (Fintype.card F) :=
  Real.log_pos (by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F))

section Params

/-- System parameters `(N, K_c, R_r, S, L)` for a partially storage-constrained Robust Dynamic
Coded Distributed Storage (RDCDS) system with `N` servers, read threshold `R_r`, `S` constrained
servers each storing at most `1 / K_c` of the message, and message length `L`. -/
structure RDCDSParams where
  /-- Total number of servers `N`. -/
  N : ℕ
  /-- Inverse storage-constraint parameter `K_c ≥ 1` for the first `S` servers. -/
  K_c : ℕ
  /-- Read threshold `R_r` (minimum number of servers required to recover the message). -/
  R_r : ℕ
  /-- Number of storage-constrained servers `S ≤ N` (indexed by `n.val < S`). -/
  S : ℕ
  /-- Message length `L ≥ 1` in field symbols. -/
  L : ℕ
  /-- The inverse storage parameter `K_c` is positive. -/
  hKc : 1 ≤ K_c
  /-- The read threshold `R_r` is positive. -/
  hRr_pos : 1 ≤ R_r
  /-- The read threshold `R_r` does not exceed the total number of servers `N`. -/
  hRr_le : R_r ≤ N
  /-- The number of storage-constrained servers `S` does not exceed `N`. -/
  hS_le : S ≤ N
  /-- The message length `L` is positive. -/
  hL_pos : 1 ≤ L

namespace RDCDSParams

/-- Total number of servers `N` is positive. -/
lemma N_pos (p : RDCDSParams) : 0 < p.N := lt_of_lt_of_le p.hRr_pos p.hRr_le

/-- Inverse storage constraint parameter `K_c` is positive. -/
lemma Kc_pos (p : RDCDSParams) : 0 < p.K_c := p.hKc

/-- Read threshold `R_r` is positive. -/
lemma Rr_pos (p : RDCDSParams) : 0 < p.R_r := p.hRr_pos

/-- Message length `L` is positive. -/
lemma L_pos (p : RDCDSParams) : 0 < p.L := p.hL_pos

/-- Effective security-capacity parameter `Ω`: equals `R_r - S - 1` when `S < K_c` and
`R_r - K_c` when `S ≥ K_c`. -/
def omega (p : RDCDSParams) : ℕ :=
  if p.S < p.K_c then p.R_r - p.S - 1 else p.R_r - p.K_c

/-- Definitional unfolding of `RDCDSParams.omega`. -/
lemma omega_def (p : RDCDSParams) :
    p.omega = if p.S < p.K_c then p.R_r - p.S - 1 else p.R_r - p.K_c := rfl

/-- When `S < K_c`, `p.omega` simplifies to `p.R_r - p.S - 1`. -/
lemma omega_eq_of_lt {p : RDCDSParams} (h : p.S < p.K_c) :
    p.omega = p.R_r - p.S - 1 := by
  rw [omega_def]; split_ifs; rfl

/-- When `K_c ≤ S`, `p.omega` simplifies to `p.R_r - p.K_c`. -/
lemma omega_eq_of_ge {p : RDCDSParams} (h : p.K_c ≤ p.S) :
    p.omega = p.R_r - p.K_c := by
  rw [omega_def]; split_ifs with hlt
  · exact (not_lt_of_ge h hlt).elim
  · rfl

/-- The effective parameter `p.omega` is strictly less than the read threshold `p.R_r`. -/
lemma omega_lt_Rr (p : RDCDSParams) : p.omega < p.R_r := by
  rw [omega_def]
  have hRr := p.hRr_pos
  have hKc := p.hKc
  split_ifs <;> omega

/-- The effective parameter `p.omega` does not exceed the read threshold `p.R_r`. -/
lemma omega_le_Rr (p : RDCDSParams) : p.omega ≤ p.R_r :=
  p.omega_lt_Rr.le

/-- The effective parameter `p.omega` is strictly less than `p.N`. -/
lemma omega_lt_N (p : RDCDSParams) : p.omega < p.N :=
  lt_of_lt_of_le p.omega_lt_Rr p.hRr_le

end RDCDSParams
end Params

section ProtocolModel

universe u v s w

/-- Valid storage configuration of a `(K_c, R_r, N, S)` partially storage-constrained coded
distributed storage system at a fixed time slot, carrying a uniform `L`-symbol message over `F`,
`R_r`-recoverability, and the `1 / K_c` `q`-ary storage bound on the first `S` servers. -/
structure StorageState (p : RDCDSParams) (F : Type u) [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (Ω : Type v) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Storage : Fin p.N → Type s)
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)] where
  /-- Random message vector of `p.L` symbols over `F`. -/
  msg : Ω → (Fin p.L → F)
  /-- Random variable representing the contents stored at server `n`. -/
  stor : ∀ n : Fin p.N, Ω → Storage n
  /-- Measurability of the message random variable. -/
  measurable_msg : Measurable msg
  /-- Measurability of each server's storage random variable. -/
  measurable_stor : ∀ n, Measurable (stor n)
  /-- The message is uniformly distributed over `Fin p.L → F`. -/
  unif_msg : P.map msg = (PMF.uniformFintype (Fin p.L → F)).toMeasure
  /-- `R_r`-recoverability: any `p.R_r` servers deterministically determine the message. -/
  recover : ∀ R : Finset (Fin p.N), R.card = p.R_r →
    condEntropyRVReal msg (fun ω (n : R) ↦ stor n.1 ω) P = 0
  /-- `(K_c, S)`-storage constraint: each of the first `p.S` servers stores at most `p.L / p.K_c`
  `q`-ary units. -/
  storageBound : ∀ n : Fin p.N, n.val < p.S →
    shannonEntropyRVReal (stor n) P / Real.log (Fintype.card F) ≤ (p.L : ℝ) / p.K_c

/-- A valid read operation transitioning from storage state `st₀` to `st₁`, downloading symbols
from available servers `[N] \ drop` (with at least `R_r` available servers) to recover the
message deterministically while leaving all storage and the message unchanged. -/
structure ReadStep {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Storage : Fin p.N → Type s}
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)]
    (st₀ st₁ : StorageState p F Ω P Storage) (Download : Fin p.N → Type w)
    [∀ n, Fintype (Download n)] [∀ n, MeasurableSpace (Download n)]
    [∀ n, MeasurableSingletonClass (Download n)] where
  /-- Set of unavailable (dropout) servers during this read operation. -/
  drop : Finset (Fin p.N)
  /-- At most `p.N - p.R_r` servers drop out, leaving at least `p.R_r` available servers. -/
  drop_card_le : drop.card ≤ p.N - p.R_r
  /-- Downloaded random variable from server `n`. -/
  dl : ∀ n : Fin p.N, Ω → Download n
  /-- Measurability of each server's downloaded random variable. -/
  measurable_dl : ∀ n, Measurable (dl n)
  /-- Determinacy: downloaded symbols from each available server are a deterministic function of
  its storage. -/
  det : ∀ n : Fin p.N, n ∉ drop → condEntropyRVReal (dl n) (st₀.stor n) P = 0
  /-- Correctness: the message is a deterministic function of the downloads from all available
  servers. -/
  correct :
    condEntropyRVReal st₀.msg (fun ω (n : ↥(Finset.univ \ drop)) ↦ dl n.1 ω) P = 0
  /-- Every server's storage is untouched by the read operation. -/
  stor_eq : ∀ n : Fin p.N, st₁.stor n = st₀.stor n
  /-- The stored message is unchanged by the read operation. -/
  msg_eq : st₁.msg = st₀.msg

/-- Normalized `q`-ary download cost of a read step. -/
noncomputable def ReadStep.downloadCost {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Storage : Fin p.N → Type s}
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)]
    {st₀ st₁ : StorageState p F Ω P Storage} {Download : Fin p.N → Type w}
    [∀ n, Fintype (Download n)] [∀ n, MeasurableSpace (Download n)]
    [∀ n, MeasurableSingletonClass (Download n)]
    (r : ReadStep st₀ st₁ Download) : ℝ :=
  (∑ n ∈ Finset.univ \ r.drop,
    shannonEntropyRVReal (r.dl n) P / Real.log (Fintype.card F)) / (p.L : ℝ)

/-- Definitional unfolding of `ReadStep.downloadCost`. -/
lemma ReadStep.downloadCost_def {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Storage : Fin p.N → Type s}
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)]
    {st₀ st₁ : StorageState p F Ω P Storage} {Download : Fin p.N → Type w}
    [∀ n, Fintype (Download n)] [∀ n, MeasurableSpace (Download n)]
    [∀ n, MeasurableSingletonClass (Download n)]
    (r : ReadStep st₀ st₁ Download) :
    r.downloadCost =
      (∑ n ∈ Finset.univ \ r.drop,
        shannonEntropyRVReal (r.dl n) P / Real.log (Fintype.card F)) / (p.L : ℝ) := rfl

/-- The normalized download cost of a read step is nonnegative. -/
lemma ReadStep.downloadCost_nonneg {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Storage : Fin p.N → Type s}
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)]
    {st₀ st₁ : StorageState p F Ω P Storage} {Download : Fin p.N → Type w}
    [∀ n, Fintype (Download n)] [∀ n, MeasurableSpace (Download n)]
    [∀ n, MeasurableSingletonClass (Download n)]
    (r : ReadStep st₀ st₁ Download) : 0 ≤ r.downloadCost := by
  rw [ReadStep.downloadCost_def]
  refine div_nonneg (Finset.sum_nonneg fun n _ ↦ ?_) (Nat.cast_nonneg _)
  exact div_nonneg (shannonEntropyReal_nonneg _) (log_card_field_pos F).le

/-- A valid update operation transitioning from storage state `st₀` to `st₁` via an additive
uniform increment `incr` and `X`-secure coded uploads `ul` to available servers `[N] \ drop`. -/
structure UpdateStep {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Storage : Fin p.N → Type s}
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)]
    (st₀ st₁ : StorageState p F Ω P Storage) (Upload : Fin p.N → Type w)
    [∀ n, Fintype (Upload n)] [∀ n, MeasurableSpace (Upload n)]
    [∀ n, MeasurableSingletonClass (Upload n)] where
  /-- Set of unavailable (dropout) servers during this update operation. -/
  drop : Finset (Fin p.N)
  /-- Security level `X` (maximum number of colluding available servers learning nothing). -/
  X : ℕ
  /-- The security level satisfies `X < p.R_r`. -/
  X_lt : X < p.R_r
  /-- Uniformly distributed additive message increment generated by the user. -/
  incr : Ω → (Fin p.L → F)
  /-- Measurability of the increment random variable. -/
  measurable_incr : Measurable incr
  /-- The increment is uniformly distributed over `Fin p.L → F`. -/
  unif_incr : P.map incr = (PMF.uniformFintype (Fin p.L → F)).toMeasure
  /-- Coded increment uploaded by the user to server `n`. -/
  ul : ∀ n : Fin p.N, Ω → Upload n
  /-- Measurability of each server's uploaded random variable. -/
  measurable_ul : ∀ n, Measurable (ul n)
  /-- Correctness: the updated message equals `st₀.msg + incr`. -/
  correct : ∀ ω, st₁.msg ω = st₀.msg ω + incr ω
  /-- `X`-security: the increment is independent of the coded uploads to any `X` available
  servers. -/
  xSecure : ∀ 𝒳 : Finset (Fin p.N), Disjoint 𝒳 drop → 𝒳.card = X →
    mutualInfoRV incr (fun ω (n : 𝒳) ↦ ul n.1 ω) P = 0
  /-- Storage transition: updated storage at each available server is a deterministic function of
  its prior storage and uploaded coded increment. -/
  stor_trans : ∀ n : Fin p.N, n ∉ drop →
    condEntropyRVReal (st₁.stor n) (fun ω ↦ (st₀.stor n ω, ul n ω)) P = 0
  /-- Dropout storage preservation: storage at dropout servers is untouched. -/
  stor_drop : ∀ n : Fin p.N, n ∈ drop → st₁.stor n = st₀.stor n
  /-- Independence: the increment and all available coded uploads are independent of the current
  server storage. -/
  indep : mutualInfoRV
    (fun ω ↦ (incr ω, fun (n : ↥(Finset.univ \ drop)) ↦ ul n.1 ω))
    (fun ω n ↦ st₀.stor n ω) P = 0

/-- Normalized `q`-ary upload cost of an update step. -/
noncomputable def UpdateStep.uploadCost {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Storage : Fin p.N → Type s}
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)]
    {st₀ st₁ : StorageState p F Ω P Storage} {Upload : Fin p.N → Type w}
    [∀ n, Fintype (Upload n)] [∀ n, MeasurableSpace (Upload n)]
    [∀ n, MeasurableSingletonClass (Upload n)]
    (u : UpdateStep st₀ st₁ Upload) : ℝ :=
  (∑ n ∈ Finset.univ \ u.drop,
    shannonEntropyRVReal (u.ul n) P / Real.log (Fintype.card F)) / (p.L : ℝ)

/-- Definitional unfolding of `UpdateStep.uploadCost`. -/
lemma UpdateStep.uploadCost_def {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Storage : Fin p.N → Type s}
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)]
    {st₀ st₁ : StorageState p F Ω P Storage} {Upload : Fin p.N → Type w}
    [∀ n, Fintype (Upload n)] [∀ n, MeasurableSpace (Upload n)]
    [∀ n, MeasurableSingletonClass (Upload n)]
    (u : UpdateStep st₀ st₁ Upload) :
    u.uploadCost =
      (∑ n ∈ Finset.univ \ u.drop,
        shannonEntropyRVReal (u.ul n) P / Real.log (Fintype.card F)) / (p.L : ℝ) := rfl

/-- The normalized upload cost of an update step is nonnegative. -/
lemma UpdateStep.uploadCost_nonneg {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Storage : Fin p.N → Type s}
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)]
    {st₀ st₁ : StorageState p F Ω P Storage} {Upload : Fin p.N → Type w}
    [∀ n, Fintype (Upload n)] [∀ n, MeasurableSpace (Upload n)]
    [∀ n, MeasurableSingletonClass (Upload n)]
    (u : UpdateStep st₀ st₁ Upload) : 0 ≤ u.uploadCost := by
  rw [UpdateStep.uploadCost_def]
  refine div_nonneg (Finset.sum_nonneg fun n _ ↦ ?_) (Nat.cast_nonneg _)
  exact div_nonneg (shannonEntropyReal_nonneg _) (log_card_field_pos F).le

/-- One operational transition step between two storage states, either a read operation or an
update operation, with communication alphabets in universe `w`. -/
inductive OperationStep {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Storage : Fin p.N → Type s}
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)]
    (st₀ st₁ : StorageState p F Ω P Storage) : Type (max u v (w + 1)) where
  /-- Read transition step from `st₀` to `st₁`. -/
  | read {Download : Fin p.N → Type w} [∀ n, Fintype (Download n)]
      [∀ n, MeasurableSpace (Download n)] [∀ n, MeasurableSingletonClass (Download n)]
      (r : ReadStep st₀ st₁ Download) : OperationStep st₀ st₁
  /-- Update transition step from `st₀` to `st₁`. -/
  | update {Upload : Fin p.N → Type w} [∀ n, Fintype (Upload n)]
      [∀ n, MeasurableSpace (Upload n)] [∀ n, MeasurableSingletonClass (Upload n)]
      (u : UpdateStep st₀ st₁ Upload) : OperationStep st₀ st₁

/-- A discrete-time operational trajectory of an RDCDS system over time slots `t ∈ ℕ`. -/
structure RDCDSTrajectory (p : RDCDSParams) (F : Type u) [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (Ω : Type v) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Storage : Fin p.N → Type s)
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)] where
  /-- Storage state at each discrete time slot `t`. -/
  state : ℕ → StorageState p F Ω P Storage
  /-- Read or update transition at each time slot `t`. -/
  step : ∀ t : ℕ, OperationStep.{u, v, s, w} (state t) (state (t + 1))

/-- Steady-state condition at horizon `t₀`: every `p.omega`-element subset `A` of servers has been
covered by the dropout set `u.drop` together with a security set `𝒳` of size `u.X` at some update
step `s ≤ t₀`. -/
def SteadyStateAt {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Storage : Fin p.N → Type s}
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)]
    (traj : RDCDSTrajectory.{u, v, s, w} p F Ω P Storage) (t₀ : ℕ) : Prop :=
  ∀ A : Finset (Fin p.N), A.card = p.omega →
    ∃ s ≤ t₀, OperationStep.casesOn (motive := fun _ ↦ Prop) (traj.step s)
      (fun _ ↦ False)
      (fun u ↦ ∃ 𝒳 : Finset (Fin p.N),
        Disjoint 𝒳 u.drop ∧ 𝒳.card = u.X ∧ A ⊆ 𝒳 ∪ u.drop)

/-- Definitional unfolding of `SteadyStateAt`. -/
lemma steadyStateAt_def {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Storage : Fin p.N → Type s}
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)]
    (traj : RDCDSTrajectory.{u, v, s, w} p F Ω P Storage) (t₀ : ℕ) :
    SteadyStateAt traj t₀ ↔
      ∀ A : Finset (Fin p.N), A.card = p.omega →
        ∃ s ≤ t₀, OperationStep.casesOn (motive := fun _ ↦ Prop) (traj.step s)
          (fun _ ↦ False)
          (fun u ↦ ∃ 𝒳 : Finset (Fin p.N),
            Disjoint 𝒳 u.drop ∧ 𝒳.card = u.X ∧ A ⊆ 𝒳 ∪ u.drop) := Iff.rfl

/-- Eliminator for `SteadyStateAt`: given `h : SteadyStateAt traj t₀` and `A.card = p.omega`,
extracts an update time `s ≤ t₀`, the corresponding `UpdateStep`, and a covering set `𝒳`. -/
theorem SteadyStateAt.elim {C : Prop} {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Storage : Fin p.N → Type s}
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)]
    {traj : RDCDSTrajectory.{u, v, s, w} p F Ω P Storage} {t₀ : ℕ}
    (h : SteadyStateAt traj t₀) {A : Finset (Fin p.N)} (hA : A.card = p.omega)
    (hc : ∀ (s : ℕ), s ≤ t₀ → ∀ {Upload : Fin p.N → Type w}
      [∀ n, Fintype (Upload n)] [∀ n, MeasurableSpace (Upload n)]
      [∀ n, MeasurableSingletonClass (Upload n)]
      (u : UpdateStep (traj.state s) (traj.state (s + 1)) Upload),
      traj.step s = OperationStep.update u →
      ∀ 𝒳 : Finset (Fin p.N), Disjoint 𝒳 u.drop → 𝒳.card = u.X → A ⊆ 𝒳 ∪ u.drop → C) :
    C := by
  obtain ⟨s, hs, hstep⟩ := (steadyStateAt_def traj t₀).1 h A hA
  cases h_eq : traj.step s with
  | read _ =>
    rw [h_eq] at hstep
    exact False.elim hstep
  | update u =>
    rw [h_eq] at hstep
    obtain ⟨𝒳, hdisj, hcard, hsub⟩ := hstep
    exact hc s hs u h_eq 𝒳 hdisj hcard hsub

/-- Operational feasibility predicate for update threshold `R_u` at security level `X`:
`X < p.R_r`, `R_u ≤ p.N`, and for every dropout realization `D` leaving at least `R_u` available
servers (`R_u ≤ p.N - D.card`), there exists a valid storage transition executing an `X`-secure
update step with dropout set `D`. -/
def HasUpdateThreshold (p : RDCDSParams) (F : Type u) [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (X R_u : ℕ) : Prop :=
  X < p.R_r ∧ R_u ≤ p.N ∧
  ∀ D : Finset (Fin p.N), R_u ≤ p.N - D.card →
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Storage : Fin p.N → Type u) (_ : ∀ n, Fintype (Storage n))
      (_ : ∀ n, MeasurableSpace (Storage n)) (_ : ∀ n, MeasurableSingletonClass (Storage n))
      (st₀ st₁ : StorageState p F Ω P Storage)
      (Upload : Fin p.N → Type u) (_ : ∀ n, Fintype (Upload n))
      (_ : ∀ n, MeasurableSpace (Upload n)) (_ : ∀ n, MeasurableSingletonClass (Upload n))
      (u : UpdateStep st₀ st₁ Upload), u.drop = D ∧ u.X = X

/-- Definitional unfolding of `HasUpdateThreshold`. -/
lemma hasUpdateThreshold_def (p : RDCDSParams) (F : Type u) [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (X R_u : ℕ) :
    HasUpdateThreshold p F X R_u ↔
      X < p.R_r ∧ R_u ≤ p.N ∧
      ∀ D : Finset (Fin p.N), R_u ≤ p.N - D.card →
        ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (Storage : Fin p.N → Type u) (_ : ∀ n, Fintype (Storage n))
          (_ : ∀ n, MeasurableSpace (Storage n)) (_ : ∀ n, MeasurableSingletonClass (Storage n))
          (st₀ st₁ : StorageState p F Ω P Storage)
          (Upload : Fin p.N → Type u) (_ : ∀ n, Fintype (Upload n))
          (_ : ∀ n, MeasurableSpace (Upload n)) (_ : ∀ n, MeasurableSingletonClass (Upload n))
          (u : UpdateStep st₀ st₁ Upload), u.drop = D ∧ u.X = X := Iff.rfl

end ProtocolModel

section LinearPrograms

/-- Feasible set `𝒟` of normalized per-server download cost vectors for dropout set `D_drop`. -/
def feasibleDSet (p : RDCDSParams) (D_drop : Finset (Fin p.N)) : Set (Fin p.N → ℝ) :=
  { d | (∀ n, 0 ≤ d n) ∧
        (∀ 𝒳 : Finset (Fin p.N), Disjoint 𝒳 D_drop → 𝒳.card = p.omega →
          1 ≤ ∑ n ∈ (Finset.univ \ D_drop) \ 𝒳, d n) ∧
        (∀ n : Fin p.N, n.val < p.S → n ∉ D_drop → d n ≤ 1 / (p.K_c : ℝ)) }

/-- Definitional unfolding of `feasibleDSet`. -/
lemma feasibleDSet_def (p : RDCDSParams) (D_drop : Finset (Fin p.N)) :
    feasibleDSet p D_drop =
      { d | (∀ n, 0 ≤ d n) ∧
            (∀ 𝒳 : Finset (Fin p.N), Disjoint 𝒳 D_drop → 𝒳.card = p.omega →
              1 ≤ ∑ n ∈ (Finset.univ \ D_drop) \ 𝒳, d n) ∧
            (∀ n : Fin p.N, n.val < p.S → n ∉ D_drop → d n ≤ 1 / (p.K_c : ℝ)) } := rfl

/-- Membership characterization for `feasibleDSet`. -/
@[simp, grind =]
lemma mem_feasibleDSet_iff {p : RDCDSParams} {D_drop : Finset (Fin p.N)}
    {d : Fin p.N → ℝ} :
    d ∈ feasibleDSet p D_drop ↔
      (∀ n, 0 ≤ d n) ∧
      (∀ 𝒳 : Finset (Fin p.N), Disjoint 𝒳 D_drop → 𝒳.card = p.omega →
        1 ≤ ∑ n ∈ (Finset.univ \ D_drop) \ 𝒳, d n) ∧
      (∀ n : Fin p.N, n.val < p.S → n ∉ D_drop → d n ≤ 1 / (p.K_c : ℝ)) := Iff.rfl

/-- Feasible set `𝒰` of normalized per-server upload cost vectors for dropout set `D_drop` and
security level `X`. -/
def feasibleUSet (p : RDCDSParams) (D_drop : Finset (Fin p.N)) (X : ℕ) : Set (Fin p.N → ℝ) :=
  { u | (∀ n, 0 ≤ u n) ∧
        (∀ ℛ 𝒳 : Finset (Fin p.N), Disjoint ℛ D_drop → ℛ.card = p.R_r - D_drop.card →
          𝒳 ⊆ ℛ → 𝒳.card = X → 1 ≤ ∑ n ∈ ℛ \ 𝒳, u n) ∧
        (∀ n : Fin p.N, n.val < p.S → n ∉ D_drop → u n ≤ 1 / (p.K_c : ℝ)) }

/-- Definitional unfolding of `feasibleUSet`. -/
lemma feasibleUSet_def (p : RDCDSParams) (D_drop : Finset (Fin p.N)) (X : ℕ) :
    feasibleUSet p D_drop X =
      { u | (∀ n, 0 ≤ u n) ∧
            (∀ ℛ 𝒳 : Finset (Fin p.N), Disjoint ℛ D_drop → ℛ.card = p.R_r - D_drop.card →
              𝒳 ⊆ ℛ → 𝒳.card = X → 1 ≤ ∑ n ∈ ℛ \ 𝒳, u n) ∧
            (∀ n : Fin p.N, n.val < p.S → n ∉ D_drop → u n ≤ 1 / (p.K_c : ℝ)) } := rfl

/-- Membership characterization for `feasibleUSet`. -/
@[simp, grind =]
lemma mem_feasibleUSet_iff {p : RDCDSParams} {D_drop : Finset (Fin p.N)} {X : ℕ}
    {u : Fin p.N → ℝ} :
    u ∈ feasibleUSet p D_drop X ↔
      (∀ n, 0 ≤ u n) ∧
      (∀ ℛ 𝒳 : Finset (Fin p.N), Disjoint ℛ D_drop → ℛ.card = p.R_r - D_drop.card →
        𝒳 ⊆ ℛ → 𝒳.card = X → 1 ≤ ∑ n ∈ ℛ \ 𝒳, u n) ∧
      (∀ n : Fin p.N, n.val < p.S → n ∉ D_drop → u n ≤ 1 / (p.K_c : ℝ)) := Iff.rfl

/-- Lower-bound linear program value for the normalized download cost under dropout set `D_drop`.
-/
noncomputable def minDownloadLP (p : RDCDSParams) (D_drop : Finset (Fin p.N)) : ℝ :=
  sInf { ∑ n ∈ Finset.univ \ D_drop, d n | d ∈ feasibleDSet p D_drop }

/-- Definitional unfolding of `minDownloadLP`. -/
lemma minDownloadLP_def (p : RDCDSParams) (D_drop : Finset (Fin p.N)) :
    minDownloadLP p D_drop =
      sInf { ∑ n ∈ Finset.univ \ D_drop, d n | d ∈ feasibleDSet p D_drop } := rfl

/-- Lower-bound linear program value for the normalized upload cost under dropout set `D_drop` and
security level `X`. -/
noncomputable def minUploadLP (p : RDCDSParams) (D_drop : Finset (Fin p.N)) (X : ℕ) : ℝ :=
  sInf { ∑ n ∈ Finset.univ \ D_drop, u n | u ∈ feasibleUSet p D_drop X }

/-- Definitional unfolding of `minUploadLP`. -/
lemma minUploadLP_def (p : RDCDSParams) (D_drop : Finset (Fin p.N)) (X : ℕ) :
    minUploadLP p D_drop X =
      sInf { ∑ n ∈ Finset.univ \ D_drop, u n | u ∈ feasibleUSet p D_drop X } := rfl

/-- The objective image of `feasibleDSet` is bounded below by `0`. -/
theorem minDownloadLP_bddBelow (p : RDCDSParams) (D_drop : Finset (Fin p.N)) :
    BddBelow { ∑ n ∈ Finset.univ \ D_drop, d n | d ∈ feasibleDSet p D_drop } :=
  ⟨0, by rintro _ ⟨d, hd, rfl⟩; exact Finset.sum_nonneg fun n _ ↦ hd.1 n⟩

/-- The objective image of `feasibleUSet` is bounded below by `0`. -/
theorem minUploadLP_bddBelow (p : RDCDSParams) (D_drop : Finset (Fin p.N)) (X : ℕ) :
    BddBelow { ∑ n ∈ Finset.univ \ D_drop, u n | u ∈ feasibleUSet p D_drop X } :=
  ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact Finset.sum_nonneg fun n _ ↦ hu.1 n⟩

/-- The linear-programming download lower bound is nonnegative. -/
theorem minDownloadLP_nonneg (p : RDCDSParams) (D_drop : Finset (Fin p.N)) :
    0 ≤ minDownloadLP p D_drop :=
  Real.sInf_nonneg <| by rintro _ ⟨d, hd, rfl⟩; exact Finset.sum_nonneg fun n _ ↦ hd.1 n

/-- The linear-programming upload lower bound is nonnegative. -/
theorem minUploadLP_nonneg (p : RDCDSParams) (D_drop : Finset (Fin p.N)) (X : ℕ) :
    0 ≤ minUploadLP p D_drop X :=
  Real.sInf_nonneg <| by rintro _ ⟨u, hu, rfl⟩; exact Finset.sum_nonneg fun n _ ↦ hu.1 n

private noncomputable def canonicalLPWitness (p : RDCDSParams) (n : Fin p.N) : ℝ :=
  if n.val < p.S then 1 / (p.K_c : ℝ) else 1

private lemma canonicalLPWitness_nonneg (p : RDCDSParams) (n : Fin p.N) :
    0 ≤ canonicalLPWitness p n := by
  dsimp [canonicalLPWitness]; split_ifs <;> positivity

private lemma canonicalLPWitness_constrained (p : RDCDSParams) {n : Fin p.N} (hn : n.val < p.S) :
    canonicalLPWitness p n ≤ 1 / (p.K_c : ℝ) := by
  simp [canonicalLPWitness, hn]

private lemma one_div_Kc_le_canonicalLPWitness (p : RDCDSParams) (n : Fin p.N) :
    1 / (p.K_c : ℝ) ≤ canonicalLPWitness p n := by
  dsimp [canonicalLPWitness]; split_ifs
  · exact le_rfl
  · exact div_le_one_of_le₀ (by exact_mod_cast p.hKc) (by positivity)

private lemma one_le_sum_canonicalLPWitness (p : RDCDSParams)
    (hp : p.S < p.R_r ∨ p.K_c ≤ p.R_r) {A : Finset (Fin p.N)}
    (hA : p.R_r - p.omega ≤ A.card) :
    1 ≤ ∑ n ∈ A, canonicalLPWitness p n := by
  by_cases hlt : p.S < p.K_c
  · have hSRr : p.S < p.R_r := hp.elim id (lt_of_lt_of_le hlt)
    have hcard : p.S + 1 ≤ A.card := by rw [p.omega_eq_of_lt hlt] at hA; omega
    have hsub_le : (A.filter (fun n : Fin p.N ↦ n.val < p.S)).card ≤ p.S := by
      let f : { n : Fin p.N // n.val < p.S } → Fin p.S := fun n ↦ ⟨n.1.val, n.2⟩
      have hinj : Function.Injective f := fun a b hab ↦
        Subtype.ext (Fin.ext (congrArg (Fin.val (n := p.S)) hab))
      calc (A.filter (fun n : Fin p.N ↦ n.val < p.S)).card
          ≤ (Finset.univ.filter (fun n : Fin p.N ↦ n.val < p.S)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A))
        _ = Fintype.card { n : Fin p.N // n.val < p.S } := by rw [← Fintype.card_subtype]
        _ ≤ p.S := by simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj
    have hnot_sub : ¬ A ⊆ A.filter (fun n : Fin p.N ↦ n.val < p.S) := fun hsub ↦ by
      have hle := (Finset.card_le_card hsub).trans hsub_le; omega
    obtain ⟨n₀, hn₀A, hn₀_not⟩ := Finset.not_subset.1 hnot_sub
    have hn₀_ge : ¬ n₀.val < p.S := by simpa [Finset.mem_filter, hn₀A] using hn₀_not
    have hval : canonicalLPWitness p n₀ = 1 := by simp [canonicalLPWitness, hn₀_ge]
    calc (1 : ℝ) = canonicalLPWitness p n₀ := hval.symm
      _ ≤ ∑ n ∈ A, canonicalLPWitness p n :=
        Finset.single_le_sum (fun n _ ↦ canonicalLPWitness_nonneg p n) hn₀A
  · have hge : p.K_c ≤ p.S := le_of_not_gt hlt
    have hKcRr : p.K_c ≤ p.R_r := hp.elim (fun h ↦ hge.trans h.le) id
    have hcard : p.K_c ≤ A.card := by rw [p.omega_eq_of_ge hge] at hA; omega
    have hKc_pos : (0 : ℝ) < p.K_c := by exact_mod_cast p.Kc_pos
    have hcard_real : (p.K_c : ℝ) ≤ A.card := by exact_mod_cast hcard
    calc (1 : ℝ) = (p.K_c : ℝ) * (1 / (p.K_c : ℝ)) := by field_simp
      _ ≤ (A.card : ℝ) * (1 / (p.K_c : ℝ)) := by gcongr
      _ = ∑ _n ∈ A, (1 / (p.K_c : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ A, canonicalLPWitness p n :=
          Finset.sum_le_sum fun n _ ↦ one_div_Kc_le_canonicalLPWitness p n

/-- Nonemptiness of the download LP feasible set `feasibleDSet` whenever at least `p.R_r` servers
are available and the system parameters permit recoverability (`p.S < p.R_r ∨ p.K_c ≤ p.R_r`). -/
theorem feasibleDSet_nonempty {p : RDCDSParams} {D_drop : Finset (Fin p.N)}
    (hdrop : D_drop.card ≤ p.N - p.R_r) (hp : p.S < p.R_r ∨ p.K_c ≤ p.R_r) :
    (feasibleDSet p D_drop).Nonempty := by
  refine ⟨canonicalLPWitness p, ?_⟩
  rw [mem_feasibleDSet_iff]
  refine ⟨canonicalLPWitness_nonneg p, ?_, fun n hn _ ↦ canonicalLPWitness_constrained p hn⟩
  intro 𝒳 hdisj hcard
  have hsub : 𝒳 ⊆ Finset.univ \ D_drop := Finset.subset_sdiff.2 ⟨Finset.subset_univ 𝒳, hdisj⟩
  have hRr_le : p.R_r ≤ p.N - D_drop.card := by have := p.hRr_le; omega
  have hA : p.R_r - p.omega ≤ ((Finset.univ \ D_drop) \ 𝒳).card := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_sdiff_of_subset (Finset.subset_univ D_drop),
      Finset.card_univ, Fintype.card_fin, hcard]
    omega
  exact one_le_sum_canonicalLPWitness p hp hA

/-- Nonemptiness of the upload LP feasible set `feasibleUSet` whenever `D_drop.card + X ≤ p.omega`
and the system parameters permit recoverability (`p.S < p.R_r ∨ p.K_c ≤ p.R_r`). -/
theorem feasibleUSet_nonempty {p : RDCDSParams} {D_drop : Finset (Fin p.N)} {X : ℕ}
    (hDX : D_drop.card + X ≤ p.omega) (hp : p.S < p.R_r ∨ p.K_c ≤ p.R_r) :
    (feasibleUSet p D_drop X).Nonempty := by
  refine ⟨canonicalLPWitness p, ?_⟩
  rw [mem_feasibleUSet_iff]
  refine ⟨canonicalLPWitness_nonneg p, ?_, fun n hn _ ↦ canonicalLPWitness_constrained p hn⟩
  intro ℛ 𝒳 _ hRcard hXsub hXcard
  have hω := p.omega_lt_Rr
  have hA : p.R_r - p.omega ≤ (ℛ \ 𝒳).card := by
    rw [Finset.card_sdiff_of_subset hXsub, hRcard, hXcard]; omega
  exact one_le_sum_canonicalLPWitness p hp hA

/-- Any feasible vector in `feasibleDSet` upper-bounds `minDownloadLP`. -/
theorem minDownloadLP_le_of_mem {p : RDCDSParams} {D_drop : Finset (Fin p.N)}
    {d : Fin p.N → ℝ} (hd : d ∈ feasibleDSet p D_drop) :
    minDownloadLP p D_drop ≤ ∑ n ∈ Finset.univ \ D_drop, d n :=
  csInf_le (minDownloadLP_bddBelow p D_drop) ⟨d, hd, rfl⟩

/-- Lower-bound criterion for `minDownloadLP` when `feasibleDSet p D_drop` is nonempty. -/
theorem le_minDownloadLP {p : RDCDSParams} {D_drop : Finset (Fin p.N)} {c : ℝ}
    (hdrop : D_drop.card ≤ p.N - p.R_r) (hp : p.S < p.R_r ∨ p.K_c ≤ p.R_r)
    (hc : ∀ d ∈ feasibleDSet p D_drop, c ≤ ∑ n ∈ Finset.univ \ D_drop, d n) :
    c ≤ minDownloadLP p D_drop := by
  obtain ⟨d₀, hd₀⟩ := feasibleDSet_nonempty hdrop hp
  refine le_csInf ⟨∑ n ∈ Finset.univ \ D_drop, d₀ n, d₀, hd₀, rfl⟩ ?_
  rintro _ ⟨d, hd, rfl⟩; exact hc d hd

/-- Any feasible vector in `feasibleUSet` upper-bounds `minUploadLP`. -/
theorem minUploadLP_le_of_mem {p : RDCDSParams} {D_drop : Finset (Fin p.N)} {X : ℕ}
    {u : Fin p.N → ℝ} (hu : u ∈ feasibleUSet p D_drop X) :
    minUploadLP p D_drop X ≤ ∑ n ∈ Finset.univ \ D_drop, u n :=
  csInf_le (minUploadLP_bddBelow p D_drop X) ⟨u, hu, rfl⟩

/-- Lower-bound criterion for `minUploadLP` when `feasibleUSet p D_drop X` is nonempty. -/
theorem le_minUploadLP {p : RDCDSParams} {D_drop : Finset (Fin p.N)} {X : ℕ} {c : ℝ}
    (hDX : D_drop.card + X ≤ p.omega) (hp : p.S < p.R_r ∨ p.K_c ≤ p.R_r)
    (hc : ∀ u ∈ feasibleUSet p D_drop X, c ≤ ∑ n ∈ Finset.univ \ D_drop, u n) :
    c ≤ minUploadLP p D_drop X := by
  obtain ⟨u₀, hu₀⟩ := feasibleUSet_nonempty hDX hp
  refine le_csInf ⟨∑ n ∈ Finset.univ \ D_drop, u₀ n, u₀, hu₀, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩; exact hc u hu

end LinearPrograms

end Papers.arxiv_2511_08278
