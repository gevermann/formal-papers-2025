module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Mohammad NaseriTehrani, MohammadJavad Salehi, and Antti Tölli,
   "Achievable DoF Bounds for Cache-Aided Asymmetric MIMO Communications",
   arXiv:2501.10854 (v3, 2026-03-11), https://arxiv.org/abs/2501.10854.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# System Model, Cache Placement Identities, and High-SNR DoF Asymptotics

Formalization of the asymmetric cache-aided MIMO downlink model, symmetric coded-caching
subfile placement and triple-counting identities, high-SNR spatial degrees-of-freedom (DoF)
asymptotics via `Filter.Tendsto`, stream-weighted conservation identities, and the symmetric
MIMO-CC feasibility bound.

## Main declarations

- `AsymMimoNetwork`: Asymmetric MIMO downlink parameters (`K` users, `L` transmit antennas,
  per-user receive antenna counts `G_k`, library size `N`, cache capacity `M`, file size `F`).
- `AsymMimoNetwork.cacheRatio`, `AsymMimoNetwork.missingFraction`, `AsymMimoNetwork.realCcGain`:
  Cache fraction `γ = M / N`, missing fraction `1 - γ`, and real coded-caching gain `K * γ`.
- `subfileIndices`, `userCacheSubfiles`, `userMissingSubfiles`: Subfile index sets of size `t`,
  per-user cached subsets, and per-user missing subsets, with exact binomial cardinalities.
- `coded_caching_binomial_identity`, `real_coded_caching_binomial_identity`,
  `sum_targetSets_card_packetIndices`: Fundamental coded-caching binomial and double-counting
  identities across `Ω`-user transmission subsets.
- `DeliverySchedule`, `DeliverySchedule.transmissionTime`, `DeliverySchedule.totalDeliveryTime`,
  `DeliverySchedule.sumRate`, `DeliverySchedule.dofOfRate`: Delivery schedule, per-transmission
  and total delivery latency, sum rate, and stream-weighted DoF formula.
- `tendsto_transmissionTime_mul_log`, `tendsto_totalDeliveryTime_mul_log`,
  `tendsto_sumRate_div_log_snr`, `tendsto_log_one_add_mul_div_log`,
  `tendsto_awgn_sumRate_div_log_snr`: Analytic proof that `lim_{SNR → ∞} R_total / log SNR`
  equals `K * F * (1 - γ) / ∑ s, f s`, instantiated on Shannon stream rates `log (1 + g * SNR)`.
- `dof_eq_weighted_streams`, `dof_eq_weighted_symmetric`: Weighted per-stream and symmetric DoF
  identities from bit conservation.
- `SymMimoFeasible`, `symMimoFeasible_iff_div`, `symMimoFeasible_iff_phantomBound`,
  `symMimoFeasible_le_tx`, `symMimoFeasible_mul_lt_tx`, `symMimoFeasible_omega_le`,
  `symMimo_specialization_dof`: Symmetric MIMO-CC feasibility region, sharp upper bounds on `β`
  and `Ω`, and symmetric DoF specialization.
- `symMimoFeasiblePairs`, `symMimoMaxDoF`, `exists_optimal_symMimoFeasible`: Finite feasible
  optimization domain for Remark 1 (Eq. (6)) and existence of an optimal `(Ω*, β*)` pair.

## Source correspondence

- Section II (`SystemModel.tex`, Eqs. (1)–(6) and Remark 1, `arXiv:2501.10854v3`).
-/

namespace Papers.arxiv_2501_10854

open Filter Topology

@[expose] public section

/-- Cache-aided asymmetric MIMO downlink network with a single base station equipped with `L`
transmit antennas serving `K` users, where user `k` has `G_k` receive antennas, library size `N`
files of size `F` bits, and cache memory `M * F` bits per user. -/
@[ext]
structure AsymMimoNetwork where
  /-- Number of users `K`. -/
  numUsers : ℕ
  /-- Number of base-station transmit antennas `L`. -/
  numTxAntennas : ℕ
  /-- Number of receive antennas `G_k` at each user `k`. -/
  numRxAntennas : Fin numUsers → ℕ
  /-- Number of library files `N`. -/
  numFiles : ℕ
  /-- Normalized cache capacity `M` in files per user. -/
  cacheFiles : ℕ
  /-- File size `F` in bits. -/
  fileSize : ℝ

namespace AsymMimoNetwork

/-- Cache ratio `γ = M / N` at each user (when `0 < N`). -/
noncomputable def cacheRatio (net : AsymMimoNetwork) : ℝ :=
  (net.cacheFiles : ℝ) / (net.numFiles : ℝ)

/-- Definition lemma for `AsymMimoNetwork.cacheRatio`. -/
theorem cacheRatio_def (net : AsymMimoNetwork) :
    net.cacheRatio = (net.cacheFiles : ℝ) / (net.numFiles : ℝ) := rfl

/-- Uncached file fraction `1 - γ` at each user. -/
noncomputable def missingFraction (net : AsymMimoNetwork) : ℝ :=
  1 - net.cacheRatio

/-- Definition lemma for `AsymMimoNetwork.missingFraction`. -/
theorem missingFraction_def (net : AsymMimoNetwork) :
    net.missingFraction = 1 - net.cacheRatio := rfl

/-- Real-valued coded-caching gain `K * γ`. -/
noncomputable def realCcGain (net : AsymMimoNetwork) : ℝ :=
  (net.numUsers : ℝ) * net.cacheRatio

/-- Definition lemma for `AsymMimoNetwork.realCcGain`. -/
theorem realCcGain_def (net : AsymMimoNetwork) :
    net.realCcGain = (net.numUsers : ℝ) * net.cacheRatio := rfl

/-- When `K * M = t * N` and `0 < N`, the real coded-caching gain equals the integer `t`. -/
theorem realCcGain_eq_nat (net : AsymMimoNetwork) (t : ℕ)
    (hN : 0 < net.numFiles) (ht : net.numUsers * net.cacheFiles = t * net.numFiles) :
    net.realCcGain = (t : ℝ) := by
  rw [realCcGain_def, cacheRatio_def, mul_div_assoc', ← Nat.cast_mul, ht, Nat.cast_mul]
  have hN0 : (net.numFiles : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  exact mul_div_cancel_right₀ (t : ℝ) hN0

/-- When `K * M = t * N` and `0 < N`, `K * (1 - γ) = (K - t : ℕ)` in `ℝ`. -/
theorem numUsers_mul_missingFraction_eq (net : AsymMimoNetwork) (t : ℕ)
    (hN : 0 < net.numFiles) (ht : net.numUsers * net.cacheFiles = t * net.numFiles)
    (htK : t ≤ net.numUsers) :
    (net.numUsers : ℝ) * net.missingFraction = ((net.numUsers - t : ℕ) : ℝ) := by
  rw [missingFraction_def, mul_sub, mul_one, ← realCcGain_def,
    realCcGain_eq_nat net t hN ht, Nat.cast_sub htK]

end AsymMimoNetwork

/-! ### Symmetric Subfile Placement and Binomial Counting Identities -/

/-- Family of all `t`-element user subsets indexing the subfiles `W_P` of each file. -/
def subfileIndices (K t : ℕ) : Finset (Finset (Fin K)) :=
  (Finset.univ : Finset (Fin K)).powersetCard t

/-- Definition lemma for `subfileIndices`. -/
theorem subfileIndices_def (K t : ℕ) :
    subfileIndices K t = (Finset.univ : Finset (Fin K)).powersetCard t := rfl

/-- Subfile index subsets cached by user `k`, i.e., `t`-element subsets `P` with `k ∈ P`. -/
def userCacheSubfiles (K t : ℕ) (k : Fin K) : Finset (Finset (Fin K)) :=
  (subfileIndices K t).filter (fun P ↦ k ∈ P)

/-- Definition lemma for `userCacheSubfiles`. -/
theorem userCacheSubfiles_def (K t : ℕ) (k : Fin K) :
    userCacheSubfiles K t k = (subfileIndices K t).filter (fun P ↦ k ∈ P) := rfl

/-- Subfile index subsets missing from user `k`'s cache, i.e., `t`-element subsets `P` with
`k ∉ P`. -/
def userMissingSubfiles (K t : ℕ) (k : Fin K) : Finset (Finset (Fin K)) :=
  (subfileIndices K t).filter (fun P ↦ k ∉ P)

/-- Definition lemma for `userMissingSubfiles`. -/
theorem userMissingSubfiles_def (K t : ℕ) (k : Fin K) :
    userMissingSubfiles K t k = (subfileIndices K t).filter (fun P ↦ k ∉ P) := rfl

/-- Each file is split into `binom(K, t)` subfiles. -/
@[simp]
theorem card_subfileIndices (K t : ℕ) :
    (subfileIndices K t).card = Nat.choose K t := by
  rw [subfileIndices_def, Finset.card_powersetCard, Finset.card_fin]

/-- User `k` misses exactly `binom(K - 1, t)` subfiles of each uncached file. -/
@[simp]
theorem card_userMissingSubfiles (K t : ℕ) (k : Fin K) :
    (userMissingSubfiles K t k).card = Nat.choose (K - 1) t := by
  have hEq : userMissingSubfiles K t k =
      ((Finset.univ : Finset (Fin K)).erase k).powersetCard t := by
    ext P
    rw [userMissingSubfiles_def, subfileIndices_def, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hcard⟩, hk⟩
      exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxk ↦ hk (hxk ▸ hx), Finset.mem_univ x⟩, hcard⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨Finset.subset_univ P, hcard⟩, fun hk ↦ (Finset.mem_erase.mp (hsub hk)).1 rfl⟩
  rw [hEq, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]

/-- For every user `k`, the cached and missing subfile counts sum to `binom(K, t)`. -/
theorem card_userCache_add_missing (K t : ℕ) (k : Fin K) :
    (userCacheSubfiles K t k).card + (userMissingSubfiles K t k).card = Nat.choose K t := by
  rw [userCacheSubfiles_def, userMissingSubfiles_def,
    Finset.card_filter_add_card_filter_not, card_subfileIndices]

/-- Fundamental coded-caching binomial identity:
`(K - t) * binom(K, t) * binom(K - t - 1, Ω - t - 1) = K * binom(K - 1, Ω - 1) * binom(Ω - 1, t)`
for all `t + 1 ≤ Ω ≤ K`. -/
theorem coded_caching_binomial_identity {K t Ω : ℕ} (htΩ : t + 1 ≤ Ω) (hΩK : Ω ≤ K) :
    (K - t) * Nat.choose K t * Nat.choose (K - t - 1) (Ω - t - 1) =
      K * Nat.choose (K - 1) (Ω - 1) * Nat.choose (Ω - 1) t := by
  have htK : t < K := Nat.lt_of_lt_of_le htΩ hΩK
  have htK' : t ≤ K - 1 := Nat.le_sub_one_of_lt htK
  have htΩ' : t ≤ Ω - 1 := Nat.le_sub_one_of_lt htΩ
  have h1 : (K - t) * Nat.choose K t = K * Nat.choose (K - 1) t := by
    have hK_eq : K - 1 + 1 = K := Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) htK)
    have hKt_eq : K - t - 1 + 1 = K - t := Nat.sub_add_cancel (Nat.sub_pos_of_lt htK)
    have hstep := Nat.add_one_mul_choose_eq (K - 1) (K - t - 1)
    rw [hK_eq, hKt_eq] at hstep
    calc
      (K - t) * Nat.choose K t
          = Nat.choose K (K - t) * (K - t) := by
              rw [Nat.choose_symm (Nat.le_of_lt htK), mul_comm]
      _ = K * Nat.choose (K - 1) (K - t - 1) := hstep.symm
      _ = K * Nat.choose (K - 1) ((K - 1) - t) := by
              have hsub : K - t - 1 = (K - 1) - t := by omega
              rw [hsub]
      _ = K * Nat.choose (K - 1) t := by rw [Nat.choose_symm htK']
  have h2 : Nat.choose (K - 1) (Ω - 1) * Nat.choose (Ω - 1) t =
      Nat.choose (K - 1) t * Nat.choose (K - t - 1) (Ω - t - 1) := by
    have hm := Nat.choose_mul (n := K - 1) htΩ'
    have hsub1 : (K - 1) - t = K - t - 1 := by omega
    have hsub2 : (Ω - 1) - t = Ω - t - 1 := by omega
    rwa [hsub1, hsub2] at hm
  calc
    (K - t) * Nat.choose K t * Nat.choose (K - t - 1) (Ω - t - 1)
        = K * Nat.choose (K - 1) t * Nat.choose (K - t - 1) (Ω - t - 1) := by rw [h1]
    _ = K * (Nat.choose (K - 1) t * Nat.choose (K - t - 1) (Ω - t - 1)) := by ring
    _ = K * (Nat.choose (K - 1) (Ω - 1) * Nat.choose (Ω - 1) t) := by rw [← h2]
    _ = K * Nat.choose (K - 1) (Ω - 1) * Nat.choose (Ω - 1) t := by ring

/-- Real-valued coded-caching binomial conservation identity for `K * M = t * N` and `0 < N`. -/
theorem real_coded_caching_binomial_identity (net : AsymMimoNetwork) (t Ω : ℕ)
    (hN : 0 < net.numFiles) (ht : net.numUsers * net.cacheFiles = t * net.numFiles)
    (htΩ : t + 1 ≤ Ω) (hΩK : Ω ≤ net.numUsers) :
    (net.numUsers : ℝ) * net.missingFraction *
        ((Nat.choose net.numUsers t * Nat.choose (net.numUsers - t - 1) (Ω - t - 1) : ℕ) : ℝ) =
      ((net.numUsers * Nat.choose (net.numUsers - 1) (Ω - 1) * Nat.choose (Ω - 1) t : ℕ) : ℝ) := by
  have htK : t ≤ net.numUsers := Nat.le_of_lt (Nat.lt_of_lt_of_le htΩ hΩK)
  rw [net.numUsers_mul_missingFraction_eq t hN ht htK, ← Nat.cast_mul]
  congr 1
  simpa [Nat.mul_assoc] using coded_caching_binomial_identity htΩ hΩK

/-- Double-counting across all `Ω`-user transmission subsets `S ⊆ [K]` and target users `k ∈ S`:
the total number of `(S, k, P)` triples with `P ⊆ S \ {k}` and `|P| = t` equals
`K * binom(K - 1, Ω - 1) * binom(Ω - 1, t)`. -/
theorem sum_targetSets_card_packetIndices (K t Ω : ℕ) (hΩ : 1 ≤ Ω) (hΩK : Ω ≤ K) :
    ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard Ω,
      ∑ k ∈ S, ((S.erase k).powersetCard t).card =
      K * Nat.choose (K - 1) (Ω - 1) * Nat.choose (Ω - 1) t := by
  have hinner : ∀ S ∈ (Finset.univ : Finset (Fin K)).powersetCard Ω,
      ∑ k ∈ S, ((S.erase k).powersetCard t).card = Ω * Nat.choose (Ω - 1) t := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hterm : ∀ k ∈ S, ((S.erase k).powersetCard t).card = Nat.choose (Ω - 1) t := by
      intro k hk
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem hk, hS.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS.2, smul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
    smul_eq_mul]
  have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel (Nat.le_trans hΩ hΩK)
  have hΩ1 : Ω - 1 + 1 = Ω := Nat.sub_add_cancel hΩ
  have hstep := Nat.add_one_mul_choose_eq (K - 1) (Ω - 1)
  rw [hK1, hΩ1] at hstep
  have hchoose : Nat.choose K Ω * Ω = K * Nat.choose (K - 1) (Ω - 1) := hstep.symm
  rw [← mul_assoc, hchoose]

/-! ### Delivery Schedule, Sum Rate, and High-SNR DoF Asymptotics -/

/-- Transmission schedule over `S` time slots specifying served user subsets `K(s)`, normalized
subpacket sizes `f(s)`, and per-user parallel stream counts `β_k(s)`. -/
@[ext]
structure DeliverySchedule (K : ℕ) where
  /-- Total number of transmission slots `S`. -/
  numTransmissions : ℕ
  /-- Subset `K(s)` of users served in transmission `s`. -/
  servedUsers : Fin numTransmissions → Finset (Fin K)
  /-- Subpacket size `f(s)` delivered in transmission `s`. -/
  streamSize : Fin numTransmissions → ℝ
  /-- Number of parallel streams `β_k(s)` delivered to user `k` in transmission `s`. -/
  streamsPerUser : Fin numTransmissions → Fin K → ℕ

namespace DeliverySchedule

/-- Number of served users `Ω(s) = |K(s)|` in transmission `s`. -/
def servedUserCount {K : ℕ} (sched : DeliverySchedule K)
    (s : Fin sched.numTransmissions) : ℕ :=
  (sched.servedUsers s).card

/-- Definition lemma for `DeliverySchedule.servedUserCount`. -/
theorem servedUserCount_def {K : ℕ} (sched : DeliverySchedule K)
    (s : Fin sched.numTransmissions) :
    sched.servedUserCount s = (sched.servedUsers s).card := rfl

/-- Total parallel streams `∑_{k ∈ K(s)} β_k(s)` transmitted in slot `s`. -/
def totalStreamsAt {K : ℕ} (sched : DeliverySchedule K)
    (s : Fin sched.numTransmissions) : ℕ :=
  ∑ k ∈ sched.servedUsers s, sched.streamsPerUser s k

/-- Definition lemma for `DeliverySchedule.totalStreamsAt`. -/
theorem totalStreamsAt_def {K : ℕ} (sched : DeliverySchedule K)
    (s : Fin sched.numTransmissions) :
    sched.totalStreamsAt s = ∑ k ∈ sched.servedUsers s, sched.streamsPerUser s k := rfl

/-- Delivery time
`T(s) = (∑_{k ∈ K(s)} β_k(s) * f(s)) / (∑_{k ∈ K(s)} ∑_{l=1}^{β_k(s)} R_{k,l}(s))`
for transmission `s`. -/
noncomputable def transmissionTime {K : ℕ} (sched : DeliverySchedule K)
    (rate : Fin sched.numTransmissions → Fin K → ℕ → ℝ)
    (s : Fin sched.numTransmissions) : ℝ :=
  ((sched.totalStreamsAt s : ℝ) * sched.streamSize s) /
    (∑ k ∈ sched.servedUsers s,
      ∑ l ∈ Finset.range (sched.streamsPerUser s k), rate s k l)

/-- Definition lemma for `DeliverySchedule.transmissionTime`. -/
theorem transmissionTime_def {K : ℕ} (sched : DeliverySchedule K)
    (rate : Fin sched.numTransmissions → Fin K → ℕ → ℝ)
    (s : Fin sched.numTransmissions) :
    sched.transmissionTime rate s =
      ((sched.totalStreamsAt s : ℝ) * sched.streamSize s) /
        (∑ k ∈ sched.servedUsers s,
          ∑ l ∈ Finset.range (sched.streamsPerUser s k), rate s k l) := rfl

/-- Total delivery time `T_total = ∑_{s ∈ [S]} T(s)` across all `S` transmissions. -/
noncomputable def totalDeliveryTime {K : ℕ} (sched : DeliverySchedule K)
    (rate : Fin sched.numTransmissions → Fin K → ℕ → ℝ) : ℝ :=
  ∑ s, sched.transmissionTime rate s

/-- Definition lemma for `DeliverySchedule.totalDeliveryTime`. -/
theorem totalDeliveryTime_def {K : ℕ} (sched : DeliverySchedule K)
    (rate : Fin sched.numTransmissions → Fin K → ℕ → ℝ) :
    sched.totalDeliveryTime rate = ∑ s, sched.transmissionTime rate s := rfl

/-- Sum rate `R_total = K * F * (1 - γ) / T_total` in bits per second. -/
noncomputable def sumRate (net : AsymMimoNetwork) (sched : DeliverySchedule net.numUsers)
    (rate : Fin sched.numTransmissions → Fin net.numUsers → ℕ → ℝ) : ℝ :=
  (net.numUsers : ℝ) * net.fileSize * net.missingFraction /
    sched.totalDeliveryTime rate

/-- Definition lemma for `DeliverySchedule.sumRate`. -/
theorem sumRate_def (net : AsymMimoNetwork) (sched : DeliverySchedule net.numUsers)
    (rate : Fin sched.numTransmissions → Fin net.numUsers → ℕ → ℝ) :
    sched.sumRate net rate =
      (net.numUsers : ℝ) * net.fileSize * net.missingFraction /
        sched.totalDeliveryTime rate := rfl

/-- Total subpacket size `∑_{s ∈ [S]} f(s)` across all transmissions. -/
def totalStreamSize {K : ℕ} (sched : DeliverySchedule K) : ℝ :=
  ∑ s, sched.streamSize s

/-- Definition lemma for `DeliverySchedule.totalStreamSize`. -/
theorem totalStreamSize_def {K : ℕ} (sched : DeliverySchedule K) :
    sched.totalStreamSize = ∑ s, sched.streamSize s := rfl

/-- Stream-weighted DoF expression
`(∑_{s ∈ [S]} f(s) * ∑_{k ∈ K(s)} β_k(s)) / (∑_{s ∈ [S]} f(s))`. -/
noncomputable def dofOfRate {K : ℕ} (sched : DeliverySchedule K) : ℝ :=
  (∑ s, sched.streamSize s * (sched.totalStreamsAt s : ℝ)) / sched.totalStreamSize

/-- Definition lemma for `DeliverySchedule.dofOfRate`. -/
theorem dofOfRate_def {K : ℕ} (sched : DeliverySchedule K) :
    sched.dofOfRate =
      (∑ s, sched.streamSize s * (sched.totalStreamsAt s : ℝ)) / sched.totalStreamSize := rfl

end DeliverySchedule

private lemma tendsto_finset_sum_atTop {ι : Type*} {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (s : Finset ι) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
  | @insert i s hi ih =>
      have hfi : Tendsto (f i) atTop (𝓝 (a i)) := hf i (Finset.mem_insert_self i s)
      have hfs : Tendsto (fun x ↦ ∑ j ∈ s, f j x) atTop (𝓝 (∑ j ∈ s, a j)) :=
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have hsum := hfi.add hfs
      simpa only [Finset.sum_insert hi] using hsum

/-- Auxiliary high-SNR limit lemma: the average of finitely many stream rate ratios
`R_{k,l}(s, SNR) / log SNR`, each converging to `1` as `SNR → ∞`, converges to
`∑_{k ∈ K(s)} β_k(s)`. -/
private lemma tendsto_sum_div_log_eq_card {K : ℕ} (sched : DeliverySchedule K)
    (rate : ℝ → Fin sched.numTransmissions → Fin K → ℕ → ℝ)
    (s : Fin sched.numTransmissions)
    (hrate : ∀ k ∈ sched.servedUsers s, ∀ l < sched.streamsPerUser s k,
      Tendsto (fun snr ↦ rate snr s k l / Real.log snr) atTop (𝓝 1)) :
    Tendsto
      (fun snr ↦
        (∑ k ∈ sched.servedUsers s,
          ∑ l ∈ Finset.range (sched.streamsPerUser s k), rate snr s k l) / Real.log snr)
      atTop (𝓝 (sched.totalStreamsAt s : ℝ)) := by
  have hrewrite :
      (fun snr ↦
        (∑ k ∈ sched.servedUsers s,
          ∑ l ∈ Finset.range (sched.streamsPerUser s k), rate snr s k l) / Real.log snr) =
      (fun snr ↦
        ∑ k ∈ sched.servedUsers s,
          ∑ l ∈ Finset.range (sched.streamsPerUser s k), rate snr s k l / Real.log snr) := by
    ext snr
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [hrewrite, DeliverySchedule.totalStreamsAt_def, Nat.cast_sum]
  refine tendsto_finset_sum_atTop _ fun k hk ↦ ?_
  have hones : (sched.streamsPerUser s k : ℝ) =
      ∑ _l ∈ Finset.range (sched.streamsPerUser s k), (1 : ℝ) := by simp
  rw [hones]
  refine tendsto_finset_sum_atTop _ fun l hl ↦ ?_
  exact hrate k hk l (Finset.mem_range.mp hl)

/-- High-SNR per-slot latency limit: if transmission `s` carries at least one parallel stream
and every stream rate satisfies `lim_{SNR → ∞} R_{k,l}(s, SNR) / log SNR = 1`, then
`lim_{SNR → ∞} log SNR * T(s, SNR) = f(s)`. -/
theorem tendsto_transmissionTime_mul_log {K : ℕ} (sched : DeliverySchedule K)
    (rate : ℝ → Fin sched.numTransmissions → Fin K → ℕ → ℝ)
    (s : Fin sched.numTransmissions) (hstreams : 0 < sched.totalStreamsAt s)
    (hrate : ∀ k ∈ sched.servedUsers s, ∀ l < sched.streamsPerUser s k,
      Tendsto (fun snr ↦ rate snr s k l / Real.log snr) atTop (𝓝 1)) :
    Tendsto (fun snr ↦ Real.log snr * sched.transmissionTime (rate snr) s)
      atTop (𝓝 (sched.streamSize s)) := by
  have hsum := tendsto_sum_div_log_eq_card sched rate s hrate
  have hstreams_ne : (sched.totalStreamsAt s : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hstreams)
  have hev : ∀ᶠ snr in atTop,
      Real.log snr * sched.transmissionTime (rate snr) s =
        (sched.totalStreamsAt s : ℝ) * sched.streamSize s /
          ((∑ k ∈ sched.servedUsers s,
            ∑ l ∈ Finset.range (sched.streamsPerUser s k), rate snr s k l) / Real.log snr) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with snr hsnr
    have hlog_pos : 0 < Real.log snr := Real.log_pos hsnr
    have hlog_ne : Real.log snr ≠ 0 := ne_of_gt hlog_pos
    rw [DeliverySchedule.transmissionTime_def]
    field_simp
  rw [tendsto_congr' hev]
  have hnum : Tendsto (fun _ : ℝ ↦ (sched.totalStreamsAt s : ℝ) * sched.streamSize s)
      atTop (𝓝 ((sched.totalStreamsAt s : ℝ) * sched.streamSize s)) :=
    tendsto_const_nhds
  have hlim :
      ((sched.totalStreamsAt s : ℝ) * sched.streamSize s) / (sched.totalStreamsAt s : ℝ) =
        sched.streamSize s :=
    mul_div_cancel_left₀ (sched.streamSize s) hstreams_ne
  exact (hnum.div hsum hstreams_ne).trans_eq (congrArg 𝓝 hlim)

/-- High-SNR total delivery time limit: when every slot carries at least one stream and all
stream rates satisfy `lim_{SNR → ∞} R_{k,l}(s, SNR) / log SNR = 1`, we have
`lim_{SNR → ∞} log SNR * T_total(SNR) = ∑_{s ∈ [S]} f(s)`. -/
theorem tendsto_totalDeliveryTime_mul_log {K : ℕ} (sched : DeliverySchedule K)
    (rate : ℝ → Fin sched.numTransmissions → Fin K → ℕ → ℝ)
    (hstreams : ∀ s, 0 < sched.totalStreamsAt s)
    (hrate : ∀ s, ∀ k ∈ sched.servedUsers s, ∀ l < sched.streamsPerUser s k,
      Tendsto (fun snr ↦ rate snr s k l / Real.log snr) atTop (𝓝 1)) :
    Tendsto (fun snr ↦ Real.log snr * sched.totalDeliveryTime (rate snr))
      atTop (𝓝 sched.totalStreamSize) := by
  have hrewrite : (fun snr ↦ Real.log snr * sched.totalDeliveryTime (rate snr)) =
      (fun snr ↦ ∑ s, Real.log snr * sched.transmissionTime (rate snr) s) := by
    ext snr
    rw [DeliverySchedule.totalDeliveryTime_def, Finset.mul_sum]
  rw [hrewrite, DeliverySchedule.totalStreamSize_def]
  exact tendsto_finset_sum_atTop _ fun s _ ↦
    tendsto_transmissionTime_mul_log sched rate s (hstreams s) (hrate s)

/-- High-SNR DoF convergence theorem: when all `S` transmissions carry positive
stream counts with nonzero total stream size and each stream's rate scales as
`lim_{SNR → ∞} R_{k,l}(s, SNR) / log SNR = 1`, the achievable DoF limit
`lim_{SNR → ∞} R_total(SNR) / log SNR` equals `K * F * (1 - γ) / ∑_{s ∈ [S]} f(s)`. -/
theorem tendsto_sumRate_div_log_snr (net : AsymMimoNetwork)
    (sched : DeliverySchedule net.numUsers)
    (rate : ℝ → Fin sched.numTransmissions → Fin net.numUsers → ℕ → ℝ)
    (hstreams : ∀ s, 0 < sched.totalStreamsAt s)
    (hf : sched.totalStreamSize ≠ 0)
    (hrate : ∀ s, ∀ k ∈ sched.servedUsers s, ∀ l < sched.streamsPerUser s k,
      Tendsto (fun snr ↦ rate snr s k l / Real.log snr) atTop (𝓝 1)) :
    Tendsto (fun snr ↦ sched.sumRate net (rate snr) / Real.log snr)
      atTop
      (𝓝 ((net.numUsers : ℝ) * net.fileSize * net.missingFraction / sched.totalStreamSize)) := by
  have hT := tendsto_totalDeliveryTime_mul_log sched rate hstreams hrate
  have hev : ∀ᶠ snr in atTop,
      sched.sumRate net (rate snr) / Real.log snr =
        ((net.numUsers : ℝ) * net.fileSize * net.missingFraction) /
          (Real.log snr * sched.totalDeliveryTime (rate snr)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with snr hsnr
    have hlog_ne : Real.log snr ≠ 0 := ne_of_gt (Real.log_pos hsnr)
    rw [DeliverySchedule.sumRate_def]
    ring
  rw [tendsto_congr' hev]
  have hnum :
      Tendsto (fun _ : ℝ ↦ (net.numUsers : ℝ) * net.fileSize * net.missingFraction)
        atTop (𝓝 ((net.numUsers : ℝ) * net.fileSize * net.missingFraction)) :=
    tendsto_const_nhds
  exact hnum.div hT hf

/-- Concrete Shannon stream multiplexing limit: for any positive effective channel gain `0 < g`,
`lim_{SNR → ∞} log(1 + g * SNR) / log SNR = 1`. -/
theorem tendsto_log_one_add_mul_div_log {g : ℝ} (hg : 0 < g) :
    Tendsto (fun snr ↦ Real.log (1 + g * snr) / Real.log snr) atTop (𝓝 1) := by
  have hev : ∀ᶠ snr in atTop,
      Real.log (1 + g * snr) / Real.log snr =
        1 + Real.log (snr⁻¹ + g) * (Real.log snr)⁻¹ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with snr hsnr
    have hsnr_pos : 0 < snr := lt_trans zero_lt_one hsnr
    have hsnr_ne : snr ≠ 0 := ne_of_gt hsnr_pos
    have hinv_pos : 0 < snr⁻¹ + g := by positivity
    have hmul : 1 + g * snr = snr * (snr⁻¹ + g) := by field_simp
    have hlog_ne : Real.log snr ≠ 0 := ne_of_gt (Real.log_pos hsnr)
    rw [hmul, Real.log_mul hsnr_ne (ne_of_gt hinv_pos), add_div, div_self hlog_ne, div_eq_mul_inv]
  rw [tendsto_congr' hev]
  have hinner : Tendsto (fun snr : ℝ ↦ snr⁻¹ + g) atTop (𝓝 g) := by
    simpa [zero_add] using tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := g))
  have hlog_g : Tendsto (fun snr : ℝ ↦ Real.log (snr⁻¹ + g)) atTop (𝓝 (Real.log g)) :=
    (Real.continuousAt_log (ne_of_gt hg)).tendsto.comp hinner
  have hlog_inv : Tendsto (fun snr : ℝ ↦ (Real.log snr)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hprod : Tendsto (fun snr : ℝ ↦ Real.log (snr⁻¹ + g) * (Real.log snr)⁻¹) atTop (𝓝 0) := by
    simpa using hlog_g.mul hlog_inv
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hprod

/-- High-SNR DoF convergence on concrete zero-forced AWGN Shannon stream rates
`R_{k,l}(s, SNR) = log(1 + gain(s, k, l) * SNR)` with positive gains `0 < gain(s, k, l)`. -/
theorem tendsto_awgn_sumRate_div_log_snr (net : AsymMimoNetwork)
    (sched : DeliverySchedule net.numUsers)
    (gain : Fin sched.numTransmissions → Fin net.numUsers → ℕ → ℝ)
    (hstreams : ∀ s, 0 < sched.totalStreamsAt s)
    (hf : sched.totalStreamSize ≠ 0)
    (hgain : ∀ s, ∀ k ∈ sched.servedUsers s, ∀ l < sched.streamsPerUser s k, 0 < gain s k l) :
    Tendsto
      (fun snr ↦
        sched.sumRate net (fun s k l ↦ Real.log (1 + gain s k l * snr)) / Real.log snr)
      atTop
      (𝓝 ((net.numUsers : ℝ) * net.fileSize * net.missingFraction / sched.totalStreamSize)) :=
  tendsto_sumRate_div_log_snr net sched (fun snr s k l ↦ Real.log (1 + gain s k l * snr))
    hstreams hf fun s k hk l hl ↦ tendsto_log_one_add_mul_div_log (hgain s k hk l hl)

/-- Bit-conservation identity for DoF: when all missing bits satisfy
`K * F * (1 - γ) = ∑_{s ∈ [S]} f(s) * ∑_{k ∈ K(s)} β_k(s)`, the normalized bit-delivery ratio
equals the stream-weighted DoF `(∑_{s ∈ [S]} f(s) * ∑_{k ∈ K(s)} β_k(s)) / ∑_{s ∈ [S]} f(s)`. -/
theorem dof_eq_weighted_streams (net : AsymMimoNetwork)
    (sched : DeliverySchedule net.numUsers)
    (hcons : (net.numUsers : ℝ) * net.fileSize * net.missingFraction =
      ∑ s, sched.streamSize s * (sched.totalStreamsAt s : ℝ)) :
    (net.numUsers : ℝ) * net.fileSize * net.missingFraction / sched.totalStreamSize =
      sched.dofOfRate := by
  rw [hcons, DeliverySchedule.dofOfRate_def]

/-- Symmetric-per-slot specialization of DoF: if every user `k ∈ K(s)` served in slot `s`
receives the same number of streams `β(s)`, then `∑_{k ∈ K(s)} β_k(s) = β(s) * Ω(s)` and the DoF
simplifies to `(∑_{s ∈ [S]} f(s) * β(s) * Ω(s)) / (∑_{s ∈ [S]} f(s))`. -/
theorem dof_eq_weighted_symmetric {K : ℕ} (sched : DeliverySchedule K)
    (β : Fin sched.numTransmissions → ℕ)
    (hβ : ∀ s, ∀ k ∈ sched.servedUsers s, sched.streamsPerUser s k = β s) :
    sched.dofOfRate =
      (∑ s, sched.streamSize s * (β s : ℝ) * (sched.servedUserCount s : ℝ)) /
        sched.totalStreamSize := by
  rw [DeliverySchedule.dofOfRate_def]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [DeliverySchedule.totalStreamsAt_def, Finset.sum_congr rfl (hβ s), Finset.sum_const,
    smul_eq_mul, ← DeliverySchedule.servedUserCount_def, Nat.cast_mul]
  ring

/-! ### Symmetric MIMO-CC Feasibility Bound (Remark 1, Eq. (6)) -/

/-- Feasibility condition for symmetric MIMO-CC with `L` transmit antennas, `G` receive antennas
per user, coded-caching gain `t`, `Ω` users per transmission, and `β` streams per user:
`t + 1 ≤ Ω`, `1 ≤ β ≤ G`, and `β * (1 + (Ω - t - 1) * binom(Ω - 1, t)) ≤ L * binom(Ω - 1, t)`. -/
def SymMimoFeasible (L G t Ω β : ℕ) : Prop :=
  t + 1 ≤ Ω ∧ 1 ≤ β ∧ β ≤ G ∧
    β * (1 + (Ω - t - 1) * Nat.choose (Ω - 1) t) ≤ L * Nat.choose (Ω - 1) t

/-- Definition lemma for `SymMimoFeasible`. -/
theorem symMimoFeasible_def (L G t Ω β : ℕ) :
    SymMimoFeasible L G t Ω β ↔
      t + 1 ≤ Ω ∧ 1 ≤ β ∧ β ≤ G ∧
        β * (1 + (Ω - t - 1) * Nat.choose (Ω - 1) t) ≤ L * Nat.choose (Ω - 1) t := Iff.rfl

/-- Real rational form of the symmetric MIMO-CC stream bound: under `t + 1 ≤ Ω` and
`1 ≤ β`, `SymMimoFeasible L G t Ω β` holds iff
`(β : ℝ) ≤ min (G : ℝ) ((L : ℝ) * binom(Ω - 1, t) / (1 + (Ω - t - 1) * binom(Ω - 1, t)))`. -/
theorem symMimoFeasible_iff_div {L G t Ω β : ℕ} (htΩ : t + 1 ≤ Ω) (hβ : 1 ≤ β) :
    SymMimoFeasible L G t Ω β ↔
      (β : ℝ) ≤ min (G : ℝ)
        (((L : ℝ) * (Nat.choose (Ω - 1) t : ℝ)) /
          (1 + ((Ω - t - 1 : ℕ) : ℝ) * (Nat.choose (Ω - 1) t : ℝ))) := by
  have hden_pos : (0 : ℝ) < 1 + ((Ω - t - 1 : ℕ) : ℝ) * (Nat.choose (Ω - 1) t : ℝ) := by
    positivity
  rw [symMimoFeasible_def, le_min_iff]
  constructor
  · rintro ⟨_, _, hβG, hβL⟩
    refine ⟨Nat.cast_le.mpr hβG, (le_div_iff₀ hden_pos).mpr ?_⟩
    exact_mod_cast hβL
  · rintro ⟨hβG, hβL⟩
    refine ⟨htΩ, hβ, Nat.cast_le.mp hβG, ?_⟩
    have hmul : (β : ℝ) * (1 + ((Ω - t - 1 : ℕ) : ℝ) * (Nat.choose (Ω - 1) t : ℝ)) ≤
        (L : ℝ) * (Nat.choose (Ω - 1) t : ℝ) := (le_div_iff₀ hden_pos).mp hβL
    exact_mod_cast hmul

/-- Equivalent rearranged form of the symmetric MIMO-CC constraint used in phantom design:
`SymMimoFeasible L G t Ω β` holds iff `t + 1 ≤ Ω`, `1 ≤ β ≤ G`, `(Ω - t - 1) * β ≤ L`, and
`β ≤ (L - (Ω - t - 1) * β) * binom(Ω - 1, t)`. -/
theorem symMimoFeasible_iff_phantomBound (L G t Ω β : ℕ) :
    SymMimoFeasible L G t Ω β ↔
      t + 1 ≤ Ω ∧ 1 ≤ β ∧ β ≤ G ∧ (Ω - t - 1) * β ≤ L ∧
        β ≤ (L - (Ω - t - 1) * β) * Nat.choose (Ω - 1) t := by
  rw [symMimoFeasible_def]
  constructor
  · rintro ⟨htΩ, hβ1, hβG, hmain⟩
    have hchoose_pos : 1 ≤ Nat.choose (Ω - 1) t :=
      Nat.choose_pos (Nat.le_sub_one_of_lt htΩ)
    have hprod_le : (Ω - t - 1) * β ≤ L := by
      have h1 : (Ω - t - 1) * β * Nat.choose (Ω - 1) t ≤
          β * (1 + (Ω - t - 1) * Nat.choose (Ω - 1) t) := by
        calc
          (Ω - t - 1) * β * Nat.choose (Ω - 1) t
              = β * ((Ω - t - 1) * Nat.choose (Ω - 1) t) := by ring
          _ ≤ β * (1 + (Ω - t - 1) * Nat.choose (Ω - 1) t) :=
              Nat.mul_le_mul_left β (Nat.le_add_left _ 1)
      have h2 : (Ω - t - 1) * β * Nat.choose (Ω - 1) t ≤ L * Nat.choose (Ω - 1) t :=
        le_trans h1 hmain
      exact Nat.le_of_mul_le_mul_right h2 hchoose_pos
    refine ⟨htΩ, hβ1, hβG, hprod_le, ?_⟩
    rw [Nat.sub_mul]
    have hadd : β + (Ω - t - 1) * β * Nat.choose (Ω - 1) t ≤ L * Nat.choose (Ω - 1) t := by
      calc
        β + (Ω - t - 1) * β * Nat.choose (Ω - 1) t
            = β * (1 + (Ω - t - 1) * Nat.choose (Ω - 1) t) := by ring
        _ ≤ L * Nat.choose (Ω - 1) t := hmain
    exact Nat.le_sub_of_add_le hadd
  · rintro ⟨htΩ, hβ1, hβG, hprod_le, hsub⟩
    refine ⟨htΩ, hβ1, hβG, ?_⟩
    rw [Nat.sub_mul] at hsub
    have hadd := Nat.add_le_of_le_sub (Nat.mul_le_mul_right _ hprod_le) hsub
    calc
      β * (1 + (Ω - t - 1) * Nat.choose (Ω - 1) t)
          = β + (Ω - t - 1) * β * Nat.choose (Ω - 1) t := by ring
      _ ≤ L * Nat.choose (Ω - 1) t := hadd

/-- Every feasible symmetric MIMO-CC configuration satisfies `β ≤ L`. -/
theorem symMimoFeasible_le_tx {L G t Ω β : ℕ} (h : SymMimoFeasible L G t Ω β) :
    β ≤ L := by
  rw [symMimoFeasible_def] at h
  rcases h with ⟨htΩ, _, _, hmain⟩
  have hchoose_pos : 1 ≤ Nat.choose (Ω - 1) t :=
    Nat.choose_pos (Nat.le_sub_one_of_lt htΩ)
  by_cases hM : Ω - t - 1 = 0
  · have hΩ_eq : Ω - 1 = t := by omega
    rw [hM, zero_mul, add_zero, mul_one, hΩ_eq, Nat.choose_self, mul_one] at hmain
    exact hmain
  · have hM_pos : 1 ≤ Ω - t - 1 := Nat.pos_of_ne_zero hM
    have hcoef_le : Nat.choose (Ω - 1) t ≤ 1 + (Ω - t - 1) * Nat.choose (Ω - 1) t := by
      calc
        Nat.choose (Ω - 1) t = 1 * Nat.choose (Ω - 1) t := (one_mul _).symm
        _ ≤ (Ω - t - 1) * Nat.choose (Ω - 1) t := Nat.mul_le_mul_right _ hM_pos
        _ ≤ 1 + (Ω - t - 1) * Nat.choose (Ω - 1) t := Nat.le_add_left _ 1
    exact Nat.le_of_mul_le_mul_right (le_trans (Nat.mul_le_mul_left β hcoef_le) hmain) hchoose_pos

/-- Every feasible symmetric MIMO-CC configuration satisfies the strict interference budget
`(Ω - t - 1) * β < L`. -/
theorem symMimoFeasible_mul_lt_tx {L G t Ω β : ℕ} (h : SymMimoFeasible L G t Ω β) :
    (Ω - t - 1) * β < L := by
  rw [symMimoFeasible_def] at h
  rcases h with ⟨_, hβ1, _, hmain⟩
  by_contra hge
  push Not at hge
  have hlt : L * Nat.choose (Ω - 1) t < β * (1 + (Ω - t - 1) * Nat.choose (Ω - 1) t) := by
    calc
      L * Nat.choose (Ω - 1) t
          ≤ (Ω - t - 1) * β * Nat.choose (Ω - 1) t := Nat.mul_le_mul_right _ hge
      _ < β + (Ω - t - 1) * β * Nat.choose (Ω - 1) t := Nat.lt_add_of_pos_left hβ1
      _ = β * (1 + (Ω - t - 1) * Nat.choose (Ω - 1) t) := by ring
  exact not_le_of_gt hlt hmain

/-- Every feasible symmetric MIMO-CC configuration satisfies `Ω ≤ t + L`. -/
theorem symMimoFeasible_omega_le {L G t Ω β : ℕ} (h : SymMimoFeasible L G t Ω β) :
    Ω ≤ t + L := by
  have hlt := symMimoFeasible_mul_lt_tx h
  have hle : Ω - t - 1 ≤ (Ω - t - 1) * β := Nat.le_mul_of_pos_right _ h.2.1
  omega

/-- Symmetric specialization DoF formula: when every slot `s ∈ [S]` (`S ≥ 1`) serves
`Ω` users with `β` parallel streams per user and equal subpacket size `f(s) = f₀ ≠ 0`, the
achievable DoF simplifies to `Ω * β`. -/
theorem symMimo_specialization_dof {K : ℕ} (sched : DeliverySchedule K)
    (Ω β : ℕ) (f₀ : ℝ) (hf₀ : f₀ ≠ 0) (hS : 0 < sched.numTransmissions)
    (hΩ : ∀ s, sched.servedUserCount s = Ω)
    (hβ : ∀ s, ∀ k ∈ sched.servedUsers s, sched.streamsPerUser s k = β)
    (hf : ∀ s, sched.streamSize s = f₀) :
    sched.dofOfRate = (Ω : ℝ) * (β : ℝ) := by
  rw [dof_eq_weighted_symmetric sched (fun _ ↦ β) hβ, DeliverySchedule.totalStreamSize_def]
  have hS_ne : (sched.numTransmissions : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hS)
  have hnum : (∑ s : Fin sched.numTransmissions,
      sched.streamSize s * ((fun _ ↦ β) s : ℝ) * (sched.servedUserCount s : ℝ)) =
      (sched.numTransmissions : ℝ) * f₀ * ((Ω : ℝ) * (β : ℝ)) := by
    have hterm : ∀ s : Fin sched.numTransmissions,
        sched.streamSize s * ((fun _ ↦ β) s : ℝ) * (sched.servedUserCount s : ℝ) =
          f₀ * ((Ω : ℝ) * (β : ℝ)) := by
      intro s
      rw [hf s, hΩ s]
      dsimp only
      ring
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hden : (∑ s : Fin sched.numTransmissions, sched.streamSize s) =
      (sched.numTransmissions : ℝ) * f₀ := by
    rw [Finset.sum_congr rfl fun s _ ↦ hf s, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hnum, hden]
  have hprod_ne : (sched.numTransmissions : ℝ) * f₀ ≠ 0 := mul_ne_zero hS_ne hf₀
  exact mul_div_cancel_left₀ ((Ω : ℝ) * (β : ℝ)) hprod_ne

/-! ### Optimal Symmetric MIMO-CC Pair Existence (Remark 1, Eq. (6)) -/

/-- Decidability instance for `SymMimoFeasible`. -/
local instance instDecidableSymMimoFeasible (L G t Ω β : ℕ) :
    Decidable (SymMimoFeasible L G t Ω β) :=
  inferInstanceAs (Decidable
    (t + 1 ≤ Ω ∧ 1 ≤ β ∧ β ≤ G ∧
      β * (1 + (Ω - t - 1) * Nat.choose (Ω - 1) t) ≤ L * Nat.choose (Ω - 1) t))

/-- Finite set of feasible `(Ω, β)` pairs with `t + 1 ≤ Ω ≤ K` and `1 ≤ β ≤ G` for symmetric
MIMO-CC delivery. -/
def symMimoFeasiblePairs (K L G t : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc (t + 1) K) ×ˢ (Finset.Icc 1 G)).filter
    fun p ↦ SymMimoFeasible L G t p.1 p.2

/-- Membership characterization for `symMimoFeasiblePairs`. -/
@[simp]
theorem mem_symMimoFeasiblePairs_iff {K L G t Ω β : ℕ} :
    (Ω, β) ∈ symMimoFeasiblePairs K L G t ↔
      Ω ≤ K ∧ SymMimoFeasible L G t Ω β := by
  simp only [symMimoFeasiblePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    symMimoFeasible_def]
  constructor
  · rintro ⟨⟨⟨_, hΩK⟩, _⟩, htΩ, hβ1, hβG, hbound⟩
    exact ⟨hΩK, htΩ, hβ1, hβG, hbound⟩
  · rintro ⟨hΩK, htΩ, hβ1, hβG, hbound⟩
    exact ⟨⟨⟨htΩ, hΩK⟩, ⟨hβ1, hβG⟩⟩, htΩ, hβ1, hβG, hbound⟩

/-- The baseline pair `(t + 1, min G L)` is always feasible when `1 ≤ L` and `1 ≤ G`. -/
theorem base_symMimoFeasible {L G t : ℕ} (hL : 1 ≤ L) (hG : 1 ≤ G) :
    SymMimoFeasible L G t (t + 1) (min G L) := by
  rw [symMimoFeasible_def]
  refine ⟨le_rfl, le_min hG hL, min_le_left G L, ?_⟩
  simp

/-- Nonemptiness of `symMimoFeasiblePairs` whenever `t + 1 ≤ K`, `1 ≤ L`, and `1 ≤ G`. -/
theorem symMimoFeasiblePairs_nonempty {K L G t : ℕ} (htK : t + 1 ≤ K) (hL : 1 ≤ L)
    (hG : 1 ≤ G) : (symMimoFeasiblePairs K L G t).Nonempty :=
  ⟨(t + 1, min G L), mem_symMimoFeasiblePairs_iff.mpr ⟨htK, base_symMimoFeasible hL hG⟩⟩

/-- Maximum achievable symmetric MIMO-CC DoF `max_{Ω, β} Ω * β` over `symMimoFeasiblePairs`,
returning `0` when the feasible set is empty. -/
def symMimoMaxDoF (K L G t : ℕ) : ℕ :=
  (symMimoFeasiblePairs K L G t).sup (fun p ↦ p.1 * p.2)

/-- Definition lemma for `symMimoMaxDoF`. -/
theorem symMimoMaxDoF_def (K L G t : ℕ) :
    symMimoMaxDoF K L G t = (symMimoFeasiblePairs K L G t).sup (fun p ↦ p.1 * p.2) := rfl

/-- Any feasible `(Ω, β)` pair has product `Ω * β ≤ symMimoMaxDoF K L G t`. -/
theorem le_symMimoMaxDoF_of_mem {K L G t Ω β : ℕ} (h : (Ω, β) ∈ symMimoFeasiblePairs K L G t) :
    Ω * β ≤ symMimoMaxDoF K L G t :=
  Finset.le_sup (f := fun p : ℕ × ℕ ↦ p.1 * p.2) h

/-- Whenever `t + 1 ≤ K`, `1 ≤ L`, and `1 ≤ G`, there exists an optimal feasible pair
`(Ω*, β*)` achieving `Ω* * β* = symMimoMaxDoF K L G t`. -/
theorem exists_optimal_symMimoFeasible {K L G t : ℕ} (htK : t + 1 ≤ K) (hL : 1 ≤ L)
    (hG : 1 ≤ G) :
    ∃ p ∈ symMimoFeasiblePairs K L G t, p.1 * p.2 = symMimoMaxDoF K L G t := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup (symMimoFeasiblePairs K L G t)
    (symMimoFeasiblePairs_nonempty htK hL hG) (fun p ↦ p.1 * p.2)
  exact ⟨p, hp, hmax.symm⟩

end

end Papers.arxiv_2501_10854
