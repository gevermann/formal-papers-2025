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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2501_10854.SystemModel

/-!
# Asymmetric MIMO-CC Delivery Schemes: min-G, Grouping, and Phantom

Formalization of the three asymmetric cache-aided MIMO delivery schemes of Section III:
1. **min-G Scheme** (Section III-A, Eqs. (7)–(10)): treats the network as symmetric with
   effective receive antenna count `Gcheck = min_{k ∈ K} G_k`, proving bit conservation and
   `DoF^*_{Gcheck} = Ω^*_{Gcheck} * β^*_{Gcheck}`.
2. **Grouping Scheme** (Section III-B, Eqs. (11)–(14)): partitions users into `J`
   antenna-capability groups served over orthogonal transmission intervals, proving the exact
   missing-bit conservation law `S_{(j)} * Ω_{(j)} * β_{(j)} * F / (ϑ_{(j)} * φ_{(j)}) =
   K_{(j)} * (1 - γ) * F` (Eq. (13)) and the harmonic-weighted DoF formula (Eq. (14)).
3. **Phantom Scheme** (Section III-C, Eqs. (15)–(24), Lemma 1, and Theorem 2): reconfigures
   spatial resources via phantom antenna parameter `Ghat` (`G_{(1)} ≤ Ghat ≤ G_{(J)}`), proves the
   normalized subpacket DoF lemma `DoF_{Ghat} = (Z_MC + Z_UC) / (S_MC + S_UC)` (Lemma 1, Eq. (18)),
   establishes exact multicast/unicast subpacket counts `Z`, `Z_MC`, and `Z_UC = Z - Z_MC`
   (Eqs. (21)–(23)), and proves Theorem 2's closed-form DoF expression (Eqs. (20), (24)) together
   with its `min-G` specialization and upper-bound corollaries.

## Main declarations

- `minRxAntennas`, `minRxAntennas_le`, `exists_eq_minRxAntennas`, `minGSubfileCount`,
  `minGSubpacketFactor`, `minGTransmissionCount`, `minGDoF`, `minGOptimalDoF`,
  `exists_minG_optimal_params`, `minG_bits_conservation`, `minG_dof_eq`:
  Definitions, optimal `(Ω*_{Gcheck}, β*_{Gcheck})` realization, conservation law, and DoF
  formula for the min-G scheme.
- `groupSubfileCount`, `groupSubpacketFactor`, `groupTransmissionCount`, `groupingDoF`,
  `groupingOptimalDoF`, `exists_grouping_optimal_params`, `groupingDoF_le_groupingOptimalDoF`,
  `grouping_missing_bits_exact`, `grouping_unscaled_bits_iff`, `grouping_dof_eq`:
  Definitions, per-group optimal `(Ω*_{(j)}, β*_{(j)})` realization, exact missing-bit
  conservation law (Eq. (13)), unscaled-bits characterization, and closed-form DoF (Eq. (14)) for
  Grouping.
- `PhantomFeasible`, `phantomFeasible_iff_symMimoFeasible`, `phantomStreams`,
  `phantomTotalMissing`, `phantomMcPackets`, `phantomUcPackets`,
  `phantomMcPackets_add_phantomUcPackets`, `unicast_streams_le_min`: Feasibility condition
  (Eq. (15)), stream allocation, Step 4 unicast bound, and exact subpacket conservation
  `Z_MC + Z_UC = Z` (Eqs. (21)–(23)).
- `phantom_dof_lemma`: Lemma 1 (Eq. (18)) expressing `DoF_{Ghat}` as
  `(Z_MC + Z_UC) / (S_MC + S_UC)`.
- `phantomDoF`, `phantom_dof_theorem`, `phantomDoF_eq_of_min_antennas`, `phantomDoF_le_upper`:
  Theorem 2 (Eq. (20)) closed-form DoF theorem and specialization/bound corollaries.

## Source correspondence

- Section III (`DoF.tex`, Eqs. (7)–(24), Lemma 1 (Eq. (18)), Theorem 2 (Eq. (20)),
  `arXiv:2501.10854v3`).
-/

namespace Papers.arxiv_2501_10854

@[expose] public section

/-! ### Section III-A: The min-G Delivery Scheme (Eqs. (7)–(10)) -/

/-- Minimum receive antenna count `Gcheck = min_{k ∈ K} G_k` across all users, returning `0` when
`K = 0`. -/
def minRxAntennas {K : ℕ} (G : Fin K → ℕ) : ℕ :=
  if hK : 0 < K then
    Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ G
  else 0

/-- Definition lemma for `minRxAntennas`. -/
theorem minRxAntennas_def {K : ℕ} (G : Fin K → ℕ) :
    minRxAntennas G =
      if hK : 0 < K then
        Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ G
      else 0 := rfl

/-- For every user `k : Fin K`, `minRxAntennas G ≤ G k`. -/
theorem minRxAntennas_le {K : ℕ} (G : Fin K → ℕ) (k : Fin K) :
    minRxAntennas G ≤ G k := by
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2
  simp only [minRxAntennas_def, hK, ↓reduceDIte]
  exact Finset.inf'_le G (Finset.mem_univ k)

/-- When `0 < K`, there exists a user `k : Fin K` achieving `G k = minRxAntennas G`. -/
theorem exists_eq_minRxAntennas {K : ℕ} (hK : 0 < K) (G : Fin K → ℕ) :
    ∃ k : Fin K, G k = minRxAntennas G := by
  simp only [minRxAntennas_def, hK, ↓reduceDIte]
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ G
  exact ⟨k, hk.symm⟩

/-- Subfile count `ϑcheck = binom(K, t)` per file in the min-G scheme. -/
def minGSubfileCount (K t : ℕ) : ℕ :=
  Nat.choose K t

/-- Definition lemma for `minGSubfileCount`. -/
theorem minGSubfileCount_def (K t : ℕ) :
    minGSubfileCount K t = Nat.choose K t := rfl

/-- Per-subfile splitting factor `φcheck = binom(K - t - 1, Ω - t - 1) * β` in the min-G scheme. -/
def minGSubpacketFactor (K t Ω β : ℕ) : ℕ :=
  Nat.choose (K - t - 1) (Ω - t - 1) * β

/-- Definition lemma for `minGSubpacketFactor`. -/
theorem minGSubpacketFactor_def (K t Ω β : ℕ) :
    minGSubpacketFactor K t Ω β = Nat.choose (K - t - 1) (Ω - t - 1) * β := rfl

/-- Total number of multicast transmissions `Scheck = binom(K, Ω) * binom(Ω - 1, t)` in the
min-G scheme. -/
def minGTransmissionCount (K t Ω : ℕ) : ℕ :=
  Nat.choose K Ω * Nat.choose (Ω - 1) t

/-- Definition lemma for `minGTransmissionCount`. -/
theorem minGTransmissionCount_def (K t Ω : ℕ) :
    minGTransmissionCount K t Ω = Nat.choose K Ω * Nat.choose (Ω - 1) t := rfl

/-- Closed-form DoF `Ω * β` of the min-G scheme. -/
noncomputable def minGDoF (Ω β : ℕ) : ℝ :=
  (Ω : ℝ) * (β : ℝ)

/-- Definition lemma for `minGDoF`. -/
theorem minGDoF_def (Ω β : ℕ) :
    minGDoF Ω β = (Ω : ℝ) * (β : ℝ) := rfl

/-- Combinatorial bit conservation in the min-G scheme: across all
`Scheck = binom(K, Ω) * binom(Ω - 1, t)` transmissions serving `Ω` users with `β` streams of
size `F / (ϑcheck * φcheck)`, the total delivered data equals `K * (1 - γ) * F`. -/
theorem minG_bits_conservation (net : AsymMimoNetwork) (t Ω β : ℕ)
    (hN : 0 < net.numFiles) (ht : net.numUsers * net.cacheFiles = t * net.numFiles)
    (htΩ : t + 1 ≤ Ω) (hΩK : Ω ≤ net.numUsers) (hβ : 0 < β) :
    ((minGTransmissionCount net.numUsers t Ω : ℝ) * (Ω : ℝ) * (β : ℝ)) *
        (net.fileSize / ((minGSubfileCount net.numUsers t *
          minGSubpacketFactor net.numUsers t Ω β : ℕ) : ℝ)) =
      (net.numUsers : ℝ) * net.missingFraction * net.fileSize := by
  have hden_pos :
      0 < minGSubfileCount net.numUsers t * minGSubpacketFactor net.numUsers t Ω β := by
    rw [minGSubfileCount_def, minGSubpacketFactor_def]
    have h1 : 0 < Nat.choose net.numUsers t :=
      Nat.choose_pos (Nat.le_of_lt (Nat.lt_of_lt_of_le htΩ hΩK))
    have h2 : 0 < Nat.choose (net.numUsers - t - 1) (Ω - t - 1) :=
      Nat.choose_pos (by omega)
    rw [← mul_assoc]
    exact Nat.mul_pos (Nat.mul_pos h1 h2) hβ
  have hden_ne :
      ((minGSubfileCount net.numUsers t * minGSubpacketFactor net.numUsers t Ω β : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hden_pos)
  have hSΩ :
      minGTransmissionCount net.numUsers t Ω * Ω =
        net.numUsers * Nat.choose (net.numUsers - 1) (Ω - 1) * Nat.choose (Ω - 1) t := by
    rw [minGTransmissionCount_def]
    have hK1 : net.numUsers - 1 + 1 = net.numUsers :=
      Nat.sub_add_cancel (Nat.lt_of_lt_of_le (Nat.succ_pos t) (Nat.le_trans htΩ hΩK))
    have hΩ1 : Ω - 1 + 1 = Ω := Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left 1 t) htΩ)
    have hstep := Nat.add_one_mul_choose_eq (net.numUsers - 1) (Ω - 1)
    rw [hK1, hΩ1] at hstep
    calc
      Nat.choose net.numUsers Ω * Nat.choose (Ω - 1) t * Ω
          = Nat.choose net.numUsers Ω * Ω * Nat.choose (Ω - 1) t := by ring
      _ = net.numUsers * Nat.choose (net.numUsers - 1) (Ω - 1) * Nat.choose (Ω - 1) t := by
          rw [← hstep]
  have hbin := real_coded_caching_binomial_identity net t Ω hN ht htΩ hΩK
  have hnum_eq :
      ((minGTransmissionCount net.numUsers t Ω : ℝ) * (Ω : ℝ) * (β : ℝ)) =
        (net.numUsers : ℝ) * net.missingFraction *
          ((minGSubfileCount net.numUsers t * minGSubpacketFactor net.numUsers t Ω β : ℕ) : ℝ) := by
    calc
      (minGTransmissionCount net.numUsers t Ω : ℝ) * (Ω : ℝ) * (β : ℝ)
          = ((minGTransmissionCount net.numUsers t Ω * Ω : ℕ) : ℝ) * (β : ℝ) := by
              rw [Nat.cast_mul]
      _ = ((net.numUsers * Nat.choose (net.numUsers - 1) (Ω - 1) *
            Nat.choose (Ω - 1) t : ℕ) : ℝ) * (β : ℝ) := by
              rw [hSΩ]
      _ = ((net.numUsers : ℝ) * net.missingFraction *
            ((Nat.choose net.numUsers t *
              Nat.choose (net.numUsers - t - 1) (Ω - t - 1) : ℕ) : ℝ)) * (β : ℝ) := by
              rw [hbin]
      _ = (net.numUsers : ℝ) * net.missingFraction *
            ((minGSubfileCount net.numUsers t *
              minGSubpacketFactor net.numUsers t Ω β : ℕ) : ℝ) := by
              rw [minGSubfileCount_def, minGSubpacketFactor_def]
              simp only [Nat.cast_mul]
              ring
  rw [hnum_eq, mul_assoc, mul_div_cancel₀ _ hden_ne]

/-- DoF formula for the min-G scheme: when `Scheck > 0` slots each carry `Ω` users
and `β` streams of equal normalized size `f₀ ≠ 0`, the achievable DoF equals `minGDoF Ω β`. -/
theorem minG_dof_eq {K : ℕ} (sched : DeliverySchedule K) (Ω β : ℕ) (f₀ : ℝ)
    (hf₀ : f₀ ≠ 0) (hS : 0 < sched.numTransmissions)
    (hΩ : ∀ s, sched.servedUserCount s = Ω)
    (hβ : ∀ s, ∀ k ∈ sched.servedUsers s, sched.streamsPerUser s k = β)
    (hf : ∀ s, sched.streamSize s = f₀) :
    sched.dofOfRate = minGDoF Ω β := by
  rw [symMimo_specialization_dof sched Ω β f₀ hf₀ hS hΩ hβ hf, minGDoF_def]

/-! ### Section III-B: The Grouping Delivery Scheme (Eqs. (11)–(14)) -/

/-- Per-group subfile count `ϑ_{(j)} = binom(K_{(j)}, t_{(j)})` in the Grouping scheme. -/
def groupSubfileCount (Kj tj : ℕ) : ℕ :=
  Nat.choose Kj tj

/-- Definition lemma for `groupSubfileCount`. -/
theorem groupSubfileCount_def (Kj tj : ℕ) :
    groupSubfileCount Kj tj = Nat.choose Kj tj := rfl

/-- Per-group subpacket splitting factor
`φ_{(j)} = binom(K_{(j)} - t_{(j)} - 1, Ω_{(j)} - t_{(j)} - 1) * β_{(j)}` in the Grouping scheme.
-/
def groupSubpacketFactor (Kj tj Ωj βj : ℕ) : ℕ :=
  Nat.choose (Kj - tj - 1) (Ωj - tj - 1) * βj

/-- Definition lemma for `groupSubpacketFactor`. -/
theorem groupSubpacketFactor_def (Kj tj Ωj βj : ℕ) :
    groupSubpacketFactor Kj tj Ωj βj = Nat.choose (Kj - tj - 1) (Ωj - tj - 1) * βj := rfl

/-- Per-group multicast transmission count
`S_{(j)} = binom(K_{(j)}, Ω_{(j)}) * binom(Ω_{(j)} - 1, t_{(j)})` in the Grouping scheme. -/
def groupTransmissionCount (Kj tj Ωj : ℕ) : ℕ :=
  Nat.choose Kj Ωj * Nat.choose (Ωj - 1) tj

/-- Definition lemma for `groupTransmissionCount`. -/
theorem groupTransmissionCount_def (Kj tj Ωj : ℕ) :
    groupTransmissionCount Kj tj Ωj = Nat.choose Kj Ωj * Nat.choose (Ωj - 1) tj := rfl

/-- Closed-form harmonic-weighted DoF
`1 / ∑_{j ∈ J} ((K_{(j)} / K) / (Ω_{(j)} * β_{(j)}))` of the Grouping scheme. -/
noncomputable def groupingDoF (J : ℕ) (Kg Ωg βg : Fin J → ℕ) : ℝ :=
  1 / ∑ j : Fin J,
    (((Kg j : ℝ) / ((∑ i : Fin J, Kg i : ℕ) : ℝ)) / ((Ωg j : ℝ) * (βg j : ℝ)))

/-- Definition lemma for `groupingDoF`. -/
theorem groupingDoF_def (J : ℕ) (Kg Ωg βg : Fin J → ℕ) :
    groupingDoF J Kg Ωg βg =
      1 / ∑ j : Fin J,
        (((Kg j : ℝ) / ((∑ i : Fin J, Kg i : ℕ) : ℝ)) / ((Ωg j : ℝ) * (βg j : ℝ))) := rfl

/-- Exact per-group missing-bit conservation law: when group `j` has `Kj` users, group
coded-caching gain `tj = Kj * γ` (with `0 < N` and `Kj * M = tj * N`), and design parameters
`tj + 1 ≤ Ωj ≤ Kj` and `0 < βj`, the total bits delivered in interval `j` equal
`Kj * (1 - M / N) * F`. -/
theorem grouping_missing_bits_exact (Kj M N tj Ωj βj : ℕ) (F : ℝ)
    (hN : 0 < N) (ht : Kj * M = tj * N) (htΩ : tj + 1 ≤ Ωj) (hΩK : Ωj ≤ Kj) (hβ : 0 < βj) :
    ((groupTransmissionCount Kj tj Ωj : ℝ) * (Ωj : ℝ) * (βj : ℝ)) *
        (F / ((groupSubfileCount Kj tj * groupSubpacketFactor Kj tj Ωj βj : ℕ) : ℝ)) =
      (Kj : ℝ) * (1 - (M : ℝ) / (N : ℝ)) * F := by
  let subNet : AsymMimoNetwork := ⟨Kj, 1, fun _ ↦ 1, N, M, F⟩
  simpa [groupTransmissionCount_def, groupSubfileCount_def, groupSubpacketFactor_def,
    minGTransmissionCount_def, minGSubfileCount_def, minGSubpacketFactor_def,
    AsymMimoNetwork.missingFraction_def, AsymMimoNetwork.cacheRatio_def] using
    minG_bits_conservation subNet tj Ωj βj hN ht htΩ hΩK hβ

/-- Characterization of when the unscaled per-group bit expression equals `Kj * F`: under
`0 < N`, `Kj * M = tj * N`, `tj + 1 ≤ Ωj ≤ Kj`, and `0 < βj`, the identity
`S_{(j)} * Ω_{(j)} * β_{(j)} * F / (ϑ_{(j)} * φ_{(j)}) = Kj * F` holds iff
`(Kj : ℝ) * ((M : ℝ) / (N : ℝ)) * F = 0`. -/
theorem grouping_unscaled_bits_iff (Kj M N tj Ωj βj : ℕ) (F : ℝ)
    (hN : 0 < N) (ht : Kj * M = tj * N) (htΩ : tj + 1 ≤ Ωj) (hΩK : Ωj ≤ Kj) (hβ : 0 < βj) :
    ((groupTransmissionCount Kj tj Ωj : ℝ) * (Ωj : ℝ) * (βj : ℝ)) *
        (F / ((groupSubfileCount Kj tj * groupSubpacketFactor Kj tj Ωj βj : ℕ) : ℝ)) =
        (Kj : ℝ) * F ↔
      (Kj : ℝ) * ((M : ℝ) / (N : ℝ)) * F = 0 := by
  rw [grouping_missing_bits_exact Kj M N tj Ωj βj F hN ht htΩ hΩK hβ]
  have hsub :
      (Kj : ℝ) * (1 - (M : ℝ) / (N : ℝ)) * F =
        (Kj : ℝ) * F - (Kj : ℝ) * ((M : ℝ) / (N : ℝ)) * F := by ring
  rw [hsub, sub_eq_self]

/-- Closed-form DoF of the Grouping scheme: for `J` orthogonal groups of sizes `Kg j`
with total user count `K = ∑ j, Kg j > 0`, cache ratio `γ = M / N < 1`, file size `F ≠ 0`, and
per-group transmission counts `S_{(j)}` and subpacket sizes `f_{(j)} = F / (ϑ_{(j)} * φ_{(j)})`,
the common factor `(1 - M / N) * F` cancels and the overall DoF equals `groupingDoF J Kg Ωg βg`. -/
theorem grouping_dof_eq (J M N : ℕ) (Kg tj Ωg βg : Fin J → ℕ) (F : ℝ)
    (hN : 0 < N) (hMltN : M < N) (hF : F ≠ 0)
    (hKpos : 0 < ∑ j : Fin J, Kg j)
    (ht : ∀ j, Kg j * M = tj j * N)
    (htΩ : ∀ j, tj j + 1 ≤ Ωg j)
    (hΩK : ∀ j, Ωg j ≤ Kg j)
    (hβ : ∀ j, 0 < βg j) :
    let S : Fin J → ℕ := fun j ↦ groupTransmissionCount (Kg j) (tj j) (Ωg j)
    let f : Fin J → ℝ := fun j ↦
      F / ((groupSubfileCount (Kg j) (tj j) *
        groupSubpacketFactor (Kg j) (tj j) (Ωg j) (βg j) : ℕ) : ℝ)
    (∑ j : Fin J, (S j : ℝ) * f j * (Ωg j : ℝ) * (βg j : ℝ)) /
        (∑ j : Fin J, (S j : ℝ) * f j) =
      groupingDoF J Kg Ωg βg := by
  intro S f
  let c : ℝ := (1 - (M : ℝ) / (N : ℝ)) * F
  have hc_ne : c ≠ 0 := by
    have hMN : (M : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hMltN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have h1_sub : 1 - (M : ℝ) / (N : ℝ) ≠ 0 := by
      rw [sub_ne_zero]
      exact ne_of_gt ((div_lt_one hNpos).mpr hMN)
    exact mul_ne_zero h1_sub hF
  have hslot_num : ∀ j : Fin J,
      (S j : ℝ) * f j * (Ωg j : ℝ) * (βg j : ℝ) = (Kg j : ℝ) * c := by
    intro j
    have hex := grouping_missing_bits_exact (Kg j) M N (tj j) (Ωg j) (βg j) F
      hN (ht j) (htΩ j) (hΩK j) (hβ j)
    calc
      (S j : ℝ) * f j * (Ωg j : ℝ) * (βg j : ℝ)
          = ((groupTransmissionCount (Kg j) (tj j) (Ωg j) : ℝ) *
              (Ωg j : ℝ) * (βg j : ℝ)) *
              (F / ((groupSubfileCount (Kg j) (tj j) *
                groupSubpacketFactor (Kg j) (tj j) (Ωg j) (βg j) : ℕ) : ℝ)) := by ring
      _ = (Kg j : ℝ) * c := by simpa [c, mul_assoc] using hex
  have hslot_den : ∀ j : Fin J,
      (S j : ℝ) * f j = ((Kg j : ℝ) / ((Ωg j : ℝ) * (βg j : ℝ))) * c := by
    intro j
    have hΩj : (Ωg j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (Nat.succ_pos _) (htΩ j)))
    have hβj : (βg j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hβ j))
    have hΩβ : (Ωg j : ℝ) * (βg j : ℝ) ≠ 0 := mul_ne_zero hΩj hβj
    have hn := hslot_num j
    calc
      (S j : ℝ) * f j
          = ((S j : ℝ) * f j * (Ωg j : ℝ) * (βg j : ℝ)) / ((Ωg j : ℝ) * (βg j : ℝ)) := by
              field_simp
      _ = ((Kg j : ℝ) * c) / ((Ωg j : ℝ) * (βg j : ℝ)) := by rw [hn]
      _ = ((Kg j : ℝ) / ((Ωg j : ℝ) * (βg j : ℝ))) * c := by ring
  have hK_ne : ((∑ i : Fin J, Kg i : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hKpos)
  rw [Finset.sum_congr rfl fun j _ ↦ hslot_num j,
    Finset.sum_congr rfl fun j _ ↦ hslot_den j,
    ← Finset.sum_mul, ← Finset.sum_mul, mul_div_mul_right _ _ hc_ne]
  have hsum_Kg : (∑ j : Fin J, (Kg j : ℝ)) = ((∑ i : Fin J, Kg i : ℕ) : ℝ) := by
    simp only [Nat.cast_sum]
  rw [hsum_Kg, groupingDoF_def]
  have hsum_rewrite :
      (∑ j : Fin J,
        (((Kg j : ℝ) / ((∑ i : Fin J, Kg i : ℕ) : ℝ)) / ((Ωg j : ℝ) * (βg j : ℝ)))) =
      (∑ j : Fin J, ((Kg j : ℝ) / ((Ωg j : ℝ) * (βg j : ℝ)))) /
        ((∑ i : Fin J, Kg i : ℕ) : ℝ) := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum_rewrite, one_div_div]

/-! ### Section III-C: The Phantom Delivery Scheme (Eqs. (15)–(24), Lemma 1, Theorem 2) -/

/-- Phantom multicast feasibility condition:
`t + 1 ≤ Ωhat`, `1 ≤ βhat ≤ Ghat`, and
`βhat ≤ (L - (Ωhat - t - 1) * βhat) * binom(Ωhat - 1, t)`. -/
def PhantomFeasible (L Ghat t Ωhat βhat : ℕ) : Prop :=
  t + 1 ≤ Ωhat ∧ 1 ≤ βhat ∧ βhat ≤ Ghat ∧
    βhat ≤ (L - (Ωhat - t - 1) * βhat) * Nat.choose (Ωhat - 1) t

/-- Definition lemma for `PhantomFeasible`. -/
theorem phantomFeasible_def (L Ghat t Ωhat βhat : ℕ) :
    PhantomFeasible L Ghat t Ωhat βhat ↔
      t + 1 ≤ Ωhat ∧ 1 ≤ βhat ∧ βhat ≤ Ghat ∧
        βhat ≤ (L - (Ωhat - t - 1) * βhat) * Nat.choose (Ωhat - 1) t := Iff.rfl

/-- Under `t + 1 ≤ Ωhat` and `1 ≤ βhat`, `PhantomFeasible` coincides with `SymMimoFeasible` for
the phantom antenna count `Ghat`. -/
theorem phantomFeasible_iff_symMimoFeasible {L Ghat t Ωhat βhat : ℕ}
    (htΩ : t + 1 ≤ Ωhat) (hβ1 : 1 ≤ βhat) :
    PhantomFeasible L Ghat t Ωhat βhat ↔ SymMimoFeasible L Ghat t Ωhat βhat := by
  rw [phantomFeasible_def, symMimoFeasible_iff_phantomBound]
  constructor
  · rintro ⟨_, _, hβG, hsub⟩
    have hprod : (Ωhat - t - 1) * βhat ≤ L := by
      by_contra hlt
      push Not at hlt
      have h0 : L - (Ωhat - t - 1) * βhat = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
      rw [h0, zero_mul] at hsub
      omega
    exact ⟨htΩ, hβ1, hβG, hprod, hsub⟩
  · rintro ⟨_, _, hβG, _, hsub⟩
    exact ⟨htΩ, hβ1, hβG, hsub⟩

/-- Multicast stream count `β_k = min(G_k, βhat)` assigned to a user with `G_k` receive
antennas in the Phantom multicast phase. -/
def phantomStreams (βhat Gk : ℕ) : ℕ :=
  min Gk βhat

/-- Definition lemma for `phantomStreams`. -/
theorem phantomStreams_def (βhat Gk : ℕ) :
    phantomStreams βhat Gk = min Gk βhat := rfl

/-- Total missing subpackets `Z = K * binom(K - 1, Ωhat - 1) * binom(Ωhat - 1, t) * βhat`
across all `K` users in the Phantom scheme. -/
def phantomTotalMissing (K t Ωhat βhat : ℕ) : ℕ :=
  K * Nat.choose (K - 1) (Ωhat - 1) * Nat.choose (Ωhat - 1) t * βhat

/-- Definition lemma for `phantomTotalMissing`. -/
theorem phantomTotalMissing_def (K t Ωhat βhat : ℕ) :
    phantomTotalMissing K t Ωhat βhat =
      K * Nat.choose (K - 1) (Ωhat - 1) * Nat.choose (Ωhat - 1) t * βhat := rfl

/-- Total missing subpackets delivered via multicast
`Z_MC = binom(K - 1, Ωhat - 1) * binom(Ωhat - 1, t) * ∑_{j ∈ J} β_{(j)} * K_{(j)}`. -/
def phantomMcPackets (K t Ωhat : ℕ) {J : ℕ} (Kg βg : Fin J → ℕ) : ℕ :=
  Nat.choose (K - 1) (Ωhat - 1) * Nat.choose (Ωhat - 1) t * ∑ j : Fin J, βg j * Kg j

/-- Definition lemma for `phantomMcPackets`. -/
theorem phantomMcPackets_def (K t Ωhat : ℕ) {J : ℕ} (Kg βg : Fin J → ℕ) :
    phantomMcPackets K t Ωhat Kg βg =
      Nat.choose (K - 1) (Ωhat - 1) * Nat.choose (Ωhat - 1) t * ∑ j : Fin J, βg j * Kg j := rfl

/-- Total remaining subpackets delivered via unicast
`Z_UC = binom(K - 1, Ωhat - 1) * binom(Ωhat - 1, t) * ∑_{j ∈ Jhat} (βhat - β_{(j)}) * K_{(j)}`
where `Jhat = {j ∈ J | G_{(j)} < Ghat}`. -/
def phantomUcPackets (K t Ωhat βhat Ghat : ℕ) {J : ℕ} (Gg Kg βg : Fin J → ℕ) : ℕ :=
  Nat.choose (K - 1) (Ωhat - 1) * Nat.choose (Ωhat - 1) t *
    ∑ j ∈ (Finset.univ : Finset (Fin J)).filter (fun j ↦ Gg j < Ghat),
      (βhat - βg j) * Kg j

/-- Definition lemma for `phantomUcPackets`. -/
theorem phantomUcPackets_def (K t Ωhat βhat Ghat : ℕ) {J : ℕ} (Gg Kg βg : Fin J → ℕ) :
    phantomUcPackets K t Ωhat βhat Ghat Gg Kg βg =
      Nat.choose (K - 1) (Ωhat - 1) * Nat.choose (Ωhat - 1) t *
        ∑ j ∈ (Finset.univ : Finset (Fin J)).filter (fun j ↦ Gg j < Ghat),
          (βhat - βg j) * Kg j := rfl

/-- Exact subpacket conservation between multicast and unicast phases: when
`K = ∑ j, K_{(j)}`, `βhat ≤ Ghat`, and `β_{(j)} = min(G_{(j)}, βhat)`, we have
`Z_MC + Z_UC = Z`. -/
theorem phantomMcPackets_add_phantomUcPackets
    (K t Ωhat βhat Ghat : ℕ) {J : ℕ} (Gg Kg : Fin J → ℕ)
    (hK : K = ∑ j : Fin J, Kg j) (hβG : βhat ≤ Ghat) :
    let βg : Fin J → ℕ := fun j ↦ phantomStreams βhat (Gg j)
    phantomMcPackets K t Ωhat Kg βg + phantomUcPackets K t Ωhat βhat Ghat Gg Kg βg =
      phantomTotalMissing K t Ωhat βhat := by
  intro βg
  rw [phantomMcPackets_def, phantomUcPackets_def, phantomTotalMissing_def, ← mul_add]
  have hsum_split :
      (∑ j : Fin J, βg j * Kg j) +
        (∑ j ∈ (Finset.univ : Finset (Fin J)).filter (fun j ↦ Gg j < Ghat),
          (βhat - βg j) * Kg j) =
      ∑ j : Fin J, (βg j + (βhat - βg j)) * Kg j := by
    have hother :
        ∀ j ∈ (Finset.univ : Finset (Fin J)).filter (fun j ↦ ¬ Gg j < Ghat),
          (βhat - βg j) * Kg j = 0 := by
      intro j hj
      rw [Finset.mem_filter] at hj
      have hge : Ghat ≤ Gg j := Nat.le_of_not_lt hj.2
      have hβeq : βg j = βhat := Nat.min_eq_right (le_trans hβG hge)
      rw [hβeq, Nat.sub_self, zero_mul]
    have hfilter :
        (∑ j ∈ (Finset.univ : Finset (Fin J)).filter (fun j ↦ Gg j < Ghat),
          (βhat - βg j) * Kg j) =
        ∑ j : Fin J, (βhat - βg j) * Kg j := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin J))
        (fun j ↦ Gg j < Ghat) (fun j ↦ (βhat - βg j) * Kg j),
        Finset.sum_congr rfl hother, Finset.sum_const_zero, add_zero]
    rw [hfilter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hβ_add : ∀ j : Fin J, βg j + (βhat - βg j) = βhat :=
    fun j ↦ Nat.add_sub_cancel' (Nat.min_le_right (Gg j) βhat)
  rw [hsum_split, Finset.sum_congr rfl fun j _ ↦ by rw [hβ_add j], ← Finset.mul_sum, ← hK]
  ring

/-- Normalized subpacket DoF identity for two-phase schedules: when `0 < S_MC + S_UC` slots each
carry streams of equal nonzero size `f₀ ≠ 0` and total delivered stream counts sum to
`Z_MC + Z_UC`, the schedule DoF equals `(Z_MC + Z_UC) / (S_MC + S_UC)`. -/
theorem phantom_dof_lemma {K : ℕ}
    (sched : DeliverySchedule K) (S_MC S_UC : ℕ) (f₀ : ℝ)
    (hf₀ : f₀ ≠ 0) (hS_pos : 0 < S_MC + S_UC) (hS : sched.numTransmissions = S_MC + S_UC)
    (hf : ∀ s, sched.streamSize s = f₀)
    (Z_MC Z_UC : ℕ)
    (hZ : (∑ s : Fin sched.numTransmissions, (sched.totalStreamsAt s : ℝ)) =
      (Z_MC : ℝ) + (Z_UC : ℝ)) :
    sched.dofOfRate = ((Z_MC : ℝ) + (Z_UC : ℝ)) / ((S_MC : ℝ) + (S_UC : ℝ)) := by
  rw [DeliverySchedule.dofOfRate_def, DeliverySchedule.totalStreamSize_def]
  have hS_ne : (S_MC : ℝ) + (S_UC : ℝ) ≠ 0 := by
    exact_mod_cast Nat.pos_iff_ne_zero.mp hS_pos
  have hnum :
      (∑ s : Fin sched.numTransmissions, sched.streamSize s * (sched.totalStreamsAt s : ℝ)) =
        f₀ * ((Z_MC : ℝ) + (Z_UC : ℝ)) := by
    rw [Finset.sum_congr rfl fun s _ ↦ by rw [hf s], ← Finset.mul_sum, hZ]
  have hden : (∑ s : Fin sched.numTransmissions, sched.streamSize s) =
      f₀ * ((S_MC : ℝ) + (S_UC : ℝ)) := by
    rw [Finset.sum_congr rfl fun s _ ↦ hf s, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hS,
      Nat.cast_add, mul_comm f₀ _]
  rw [hnum, hden]
  exact (div_eq_div_iff (mul_ne_zero hf₀ hS_ne) hS_ne).mpr (by ring)

/-- Closed-form DoF of the Phantom scheme:
`(Ωhat * βhat) / (1 + (Ωhat / (K * L)) * ∑_{j ∈ Jhat} (βhat - β_{(j)}) * K_{(j)})`. -/
noncomputable def phantomDoF (K L Ωhat βhat Ghat : ℕ) {J : ℕ}
    (Gg Kg βg : Fin J → ℕ) : ℝ :=
  ((Ωhat : ℝ) * (βhat : ℝ)) /
    (1 + ((Ωhat : ℝ) / ((K : ℝ) * (L : ℝ))) *
      ∑ j ∈ (Finset.univ : Finset (Fin J)).filter (fun j ↦ Gg j < Ghat),
        (((βhat - βg j : ℕ) : ℝ) * (Kg j : ℝ)))

/-- Definition lemma for `phantomDoF`. -/
theorem phantomDoF_def (K L Ωhat βhat Ghat : ℕ) {J : ℕ}
    (Gg Kg βg : Fin J → ℕ) :
    phantomDoF K L Ωhat βhat Ghat Gg Kg βg =
      ((Ωhat : ℝ) * (βhat : ℝ)) /
        (1 + ((Ωhat : ℝ) / ((K : ℝ) * (L : ℝ))) *
          ∑ j ∈ (Finset.univ : Finset (Fin J)).filter (fun j ↦ Gg j < Ghat),
            (((βhat - βg j : ℕ) : ℝ) * (Kg j : ℝ))) := rfl

/-- Closed-form Phantom DoF identity: when `K` users are partitioned into `J` groups of sizes
`K_{(j)}` (`K = ∑ j, K_{(j)}`), with per-group receive antenna counts `G_{(j)}`, phantom parameter
`Ghat` (`βhat ≤ Ghat`), multicast subset size `t + 1 ≤ Ωhat ≤ K`, per-group multicast stream counts
`β_{(j)} = min(G_{(j)}, βhat)`, and unicast multiplexing rate `0 < L`, the normalized ratio
`(Z_MC + Z_UC) / (S_MC + Z_UC / L)` equals `phantomDoF K L Ωhat βhat Ghat Gg Kg βg`. -/
theorem phantom_dof_theorem
    (K L t Ωhat βhat Ghat : ℕ) {J : ℕ} (Gg Kg : Fin J → ℕ)
    (hK : K = ∑ j : Fin J, Kg j) (hL : 0 < L)
    (htΩ : t + 1 ≤ Ωhat) (hΩK : Ωhat ≤ K) (hβG : βhat ≤ Ghat) :
    let βg : Fin J → ℕ := fun j ↦ phantomStreams βhat (Gg j)
    let S_MC : ℕ := minGTransmissionCount K t Ωhat
    let Z_MC : ℕ := phantomMcPackets K t Ωhat Kg βg
    let Z_UC : ℕ := phantomUcPackets K t Ωhat βhat Ghat Gg Kg βg
    ((Z_MC : ℝ) + (Z_UC : ℝ)) / ((S_MC : ℝ) + (Z_UC : ℝ) / (L : ℝ)) =
      phantomDoF K L Ωhat βhat Ghat Gg Kg βg := by
  intro βg S_MC Z_MC Z_UC
  have hcons : Z_MC + Z_UC = phantomTotalMissing K t Ωhat βhat :=
    phantomMcPackets_add_phantomUcPackets K t Ωhat βhat Ghat Gg Kg hK hβG
  have hΩ_pos : 0 < Ωhat := lt_of_lt_of_le (Nat.succ_pos t) htΩ
  have hK_pos : 0 < K := lt_of_lt_of_le hΩ_pos hΩK
  have hΩ_ne : (Ωhat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hΩ_pos)
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hK_pos)
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL)
  have hC1_pos : 0 < Nat.choose (K - 1) (Ωhat - 1) :=
    Nat.choose_pos (Nat.sub_le_sub_right hΩK 1)
  have hC2_pos : 0 < Nat.choose (Ωhat - 1) t :=
    Nat.choose_pos (Nat.le_sub_one_of_lt htΩ)
  let B : ℝ := (Nat.choose (K - 1) (Ωhat - 1) : ℝ) * (Nat.choose (Ωhat - 1) t : ℝ)
  have hB_ne : B ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hC1_pos))
      (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hC2_pos))
  have hSMC_eq : (S_MC : ℝ) = ((K : ℝ) / (Ωhat : ℝ)) * B := by
    have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel hK_pos
    have hΩ1 : Ωhat - 1 + 1 = Ωhat := Nat.sub_add_cancel hΩ_pos
    have hstep := Nat.add_one_mul_choose_eq (K - 1) (Ωhat - 1)
    rw [hK1, hΩ1] at hstep
    have hSMC_mul : (S_MC : ℝ) * (Ωhat : ℝ) = (K : ℝ) * B := by
      have hnat : S_MC * Ωhat = K * Nat.choose (K - 1) (Ωhat - 1) * Nat.choose (Ωhat - 1) t := by
        dsimp [S_MC]
        calc
          minGTransmissionCount K t Ωhat * Ωhat
              = Nat.choose K Ωhat * Nat.choose (Ωhat - 1) t * Ωhat := by
                  rw [minGTransmissionCount_def]
          _ = Nat.choose K Ωhat * Ωhat * Nat.choose (Ωhat - 1) t := by ring
          _ = K * Nat.choose (K - 1) (Ωhat - 1) * Nat.choose (Ωhat - 1) t := by
            rw [← hstep]
      have hreal : ((S_MC * Ωhat : ℕ) : ℝ) =
          ((K * Nat.choose (K - 1) (Ωhat - 1) * Nat.choose (Ωhat - 1) t : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      simp only [Nat.cast_mul] at hreal
      simpa [B, mul_assoc] using hreal
    field_simp
    exact hSMC_mul
  have hnum_eq :
      (Z_MC : ℝ) + (Z_UC : ℝ) = ((K : ℝ) / (Ωhat : ℝ)) * B * ((Ωhat : ℝ) * (βhat : ℝ)) := by
    have h1 : (Z_MC : ℝ) + (Z_UC : ℝ) = ((Z_MC + Z_UC : ℕ) : ℝ) := by rw [Nat.cast_add]
    rw [h1, hcons, phantomTotalMissing_def]
    simp only [Nat.cast_mul, B]
    field_simp
  let Usum : ℝ :=
    ∑ j ∈ (Finset.univ : Finset (Fin J)).filter (fun j ↦ Gg j < Ghat),
      (((βhat - βg j : ℕ) : ℝ) * (Kg j : ℝ))
  have hZUC_eq : (Z_UC : ℝ) = B * Usum := by
    dsimp [Z_UC]
    rw [phantomUcPackets_def, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum]
    refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Nat.cast_mul]
  have hden_eq :
      (S_MC : ℝ) + (Z_UC : ℝ) / (L : ℝ) =
        ((K : ℝ) / (Ωhat : ℝ)) * B * (1 + ((Ωhat : ℝ) / ((K : ℝ) * (L : ℝ))) * Usum) := by
    rw [hSMC_eq, hZUC_eq]
    field_simp
  have hfac_ne : ((K : ℝ) / (Ωhat : ℝ)) * B ≠ 0 :=
    mul_ne_zero (div_ne_zero hK_ne hΩ_ne) hB_ne
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hfac_ne, phantomDoF_def]

/-- Exact integer unicast-slot specialization for Phantom DoF: when `S_UC` unicast transmissions
each carry `L > 0` subpackets so that `S_UC * L = Z_UC`, the ratio
`(Z_MC + Z_UC) / (S_MC + S_UC)` equals `phantomDoF K L Ωhat βhat Ghat Gg Kg βg`. -/
theorem phantom_dof_theorem_nat_slots
    (K L t Ωhat βhat Ghat S_UC : ℕ) {J : ℕ} (Gg Kg : Fin J → ℕ)
    (hK : K = ∑ j : Fin J, Kg j) (hL : 0 < L)
    (htΩ : t + 1 ≤ Ωhat) (hΩK : Ωhat ≤ K) (hβG : βhat ≤ Ghat)
    (hSUC : S_UC * L =
      phantomUcPackets K t Ωhat βhat Ghat Gg Kg (fun j ↦ phantomStreams βhat (Gg j))) :
    let βg : Fin J → ℕ := fun j ↦ phantomStreams βhat (Gg j)
    let S_MC : ℕ := minGTransmissionCount K t Ωhat
    let Z_MC : ℕ := phantomMcPackets K t Ωhat Kg βg
    let Z_UC : ℕ := phantomUcPackets K t Ωhat βhat Ghat Gg Kg βg
    ((Z_MC : ℝ) + (Z_UC : ℝ)) / ((S_MC : ℝ) + (S_UC : ℝ)) =
      phantomDoF K L Ωhat βhat Ghat Gg Kg βg := by
  intro βg S_MC Z_MC Z_UC
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL)
  have hSUC_real : (S_UC : ℝ) = (Z_UC : ℝ) / (L : ℝ) := by
    have hmul : (S_UC : ℝ) * (L : ℝ) = (Z_UC : ℝ) := by exact_mod_cast hSUC
    exact eq_div_of_mul_eq hL_ne hmul
  rw [hSUC_real]
  exact phantom_dof_theorem K L t Ωhat βhat Ghat Gg Kg hK hL htΩ hΩK hβG

/-- Min-G specialization of `phantomDoF`: when `0 < K`, `0 < L`, and every group `j` has
`Ghat ≤ G_{(j)}` (in particular when `Ghat = min_k G_k`), the unicast group set `Jhat` is empty
and `phantomDoF K L Ωhat βhat Ghat Gg Kg βg` reduces identically to `Ωhat * βhat`. -/
theorem phantomDoF_eq_of_min_antennas
    (K L Ωhat βhat Ghat : ℕ) {J : ℕ} (Gg Kg βg : Fin J → ℕ)
    (hK : 0 < K) (hL : 0 < L) (hmin : ∀ j : Fin J, Ghat ≤ Gg j) :
    phantomDoF K L Ωhat βhat Ghat Gg Kg βg = (Ωhat : ℝ) * (βhat : ℝ) := by
  have hKL_ne : (K : ℝ) * (L : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hK))
      (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL))
  have hempty : (Finset.univ : Finset (Fin J)).filter (fun j ↦ Gg j < Ghat) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _
    exact not_lt_of_ge (hmin j)
  rw [phantomDoF_def, hempty, Finset.sum_empty]
  field_simp
  ring

/-- Symmetric upper bound for `phantomDoF`: for `0 < K`, `0 < L`, and any group parameters,
`phantomDoF K L Ωhat βhat Ghat Gg Kg βg ≤ Ωhat * βhat`. -/
theorem phantomDoF_le_upper
    (K L Ωhat βhat Ghat : ℕ) {J : ℕ} (Gg Kg βg : Fin J → ℕ)
    (hK : 0 < K) (hL : 0 < L) :
    phantomDoF K L Ωhat βhat Ghat Gg Kg βg ≤ (Ωhat : ℝ) * (βhat : ℝ) := by
  rw [phantomDoF_def]
  have hKL_pos : (0 : ℝ) < (K : ℝ) * (L : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr hL)
  have hnum_nonneg : 0 ≤ (Ωhat : ℝ) * (βhat : ℝ) := by positivity
  have hden_ge : (1 : ℝ) ≤
      1 + ((Ωhat : ℝ) / ((K : ℝ) * (L : ℝ))) *
        ∑ j ∈ (Finset.univ : Finset (Fin J)).filter (fun j ↦ Gg j < Ghat),
          (((βhat - βg j : ℕ) : ℝ) * (Kg j : ℝ)) := by
    have hnonneg :
        0 ≤ ((Ωhat : ℝ) / ((K : ℝ) * (L : ℝ))) *
          ∑ j ∈ (Finset.univ : Finset (Fin J)).filter (fun j ↦ Gg j < Ghat),
            (((βhat - βg j : ℕ) : ℝ) * (Kg j : ℝ)) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg Ωhat) hKL_pos.le)
        (Finset.sum_nonneg fun j _ ↦ by positivity)
    linarith
  exact div_le_self hnum_nonneg hden_ge

/-! ### Optimal min-G & Grouping DoF Realizations and Step 4 Unicast Bound -/

/-- Monotonicity of `SymMimoFeasible` in the receive antenna count `G`. -/
theorem SymMimoFeasible.mono_rx {L G₁ G₂ t Ω β : ℕ} (h : SymMimoFeasible L G₁ t Ω β)
    (hG : G₁ ≤ G₂) : SymMimoFeasible L G₂ t Ω β :=
  ⟨h.1, h.2.1, le_trans h.2.2.1 hG, h.2.2.2⟩

/-- Optimal achievable DoF of the min-G scheme, evaluating `symMimoMaxDoF` at
`Gcheck = minRxAntennas net.numRxAntennas`. -/
noncomputable def minGOptimalDoF (net : AsymMimoNetwork) (t : ℕ) : ℝ :=
  (symMimoMaxDoF net.numUsers net.numTxAntennas (minRxAntennas net.numRxAntennas) t : ℝ)

/-- Definition lemma for `minGOptimalDoF`. -/
theorem minGOptimalDoF_def (net : AsymMimoNetwork) (t : ℕ) :
    minGOptimalDoF net t =
      (symMimoMaxDoF net.numUsers net.numTxAntennas (minRxAntennas net.numRxAntennas) t : ℝ) := rfl

/-- Optimal parameter realization for the min-G scheme: whenever `t + 1 ≤ net.numUsers`,
`1 ≤ net.numTxAntennas`, and every user has `1 ≤ G_k`, there exists a feasible pair
`(Ωstar, βstar)` for `Gcheck = minRxAntennas net.numRxAntennas` that is simultaneously feasible at
every user `k`, achieves `minGDoF Ωstar βstar = minGOptimalDoF net t`, and dominates all feasible
pairs for `Gcheck`. -/
theorem exists_minG_optimal_params (net : AsymMimoNetwork) (t : ℕ)
    (htK : t + 1 ≤ net.numUsers) (hL : 1 ≤ net.numTxAntennas)
    (hG : ∀ k, 1 ≤ net.numRxAntennas k) :
    let Gcheck := minRxAntennas net.numRxAntennas
    ∃ Ωstar βstar : ℕ,
      (Ωstar, βstar) ∈ symMimoFeasiblePairs net.numUsers net.numTxAntennas Gcheck t ∧
        (∀ k, SymMimoFeasible net.numTxAntennas (net.numRxAntennas k) t Ωstar βstar) ∧
        minGDoF Ωstar βstar = minGOptimalDoF net t ∧
        ∀ Ω β, (Ω, β) ∈ symMimoFeasiblePairs net.numUsers net.numTxAntennas Gcheck t →
          minGDoF Ω β ≤ minGOptimalDoF net t := by
  intro Gcheck
  have hKpos : 0 < net.numUsers := lt_of_lt_of_le (Nat.succ_pos t) htK
  obtain ⟨k₀, hk₀⟩ := exists_eq_minRxAntennas hKpos net.numRxAntennas
  have hGcheck : 1 ≤ Gcheck := by dsimp only [Gcheck]; rw [← hk₀]; exact hG k₀
  obtain ⟨⟨Ωstar, βstar⟩, hp, hmax⟩ := exists_optimal_symMimoFeasible htK hL hGcheck
  have hfeas := (mem_symMimoFeasiblePairs_iff.mp hp).2
  refine ⟨Ωstar, βstar, hp, fun k ↦ hfeas.mono_rx (minRxAntennas_le net.numRxAntennas k), ?_, ?_⟩
  · rw [minGDoF_def, minGOptimalDoF_def, ← Nat.cast_mul, hmax]
  · intro Ω β hmem
    rw [minGDoF_def, minGOptimalDoF_def, ← Nat.cast_mul]
    exact Nat.cast_le.mpr (le_symMimoMaxDoF_of_mem hmem)

/-- Optimal achievable DoF of the Grouping scheme, where each group `j` uses its optimal
symmetric MIMO-CC DoF `symMimoMaxDoF (Kg j) L (Gg j) (tj j)`. -/
noncomputable def groupingOptimalDoF (J L : ℕ) (Gg Kg tj : Fin J → ℕ) : ℝ :=
  1 / ∑ j : Fin J,
    (((Kg j : ℝ) / ((∑ i : Fin J, Kg i : ℕ) : ℝ)) /
      (symMimoMaxDoF (Kg j) L (Gg j) (tj j) : ℝ))

/-- Definition lemma for `groupingOptimalDoF`. -/
theorem groupingOptimalDoF_def (J L : ℕ) (Gg Kg tj : Fin J → ℕ) :
    groupingOptimalDoF J L Gg Kg tj =
      1 / ∑ j : Fin J,
        (((Kg j : ℝ) / ((∑ i : Fin J, Kg i : ℕ) : ℝ)) /
          (symMimoMaxDoF (Kg j) L (Gg j) (tj j) : ℝ)) := rfl

/-- Any per-group feasible choice `(Ωg j, βg j)` in the Grouping scheme has
`groupingDoF J Kg Ωg βg ≤ groupingOptimalDoF J L Gg Kg tj` when `0 < ∑ i, Kg i`. -/
theorem groupingDoF_le_groupingOptimalDoF (J L : ℕ) (Gg Kg tj Ωg βg : Fin J → ℕ)
    (hKpos : 0 < ∑ i : Fin J, Kg i)
    (hmem : ∀ j, (Ωg j, βg j) ∈ symMimoFeasiblePairs (Kg j) L (Gg j) (tj j)) :
    groupingDoF J Kg Ωg βg ≤ groupingOptimalDoF J L Gg Kg tj := by
  rw [groupingDoF_def, groupingOptimalDoF_def]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hKpos)
  have hKg_pos : 0 < Kg j₀ := Nat.pos_of_ne_zero hj₀
  have hmax_pos : ∀ j : Fin J, 0 < symMimoMaxDoF (Kg j) L (Gg j) (tj j) := fun j ↦ by
    have hf := (mem_symMimoFeasiblePairs_iff.mp (hmem j)).2
    have hprod_pos : 0 < Ωg j * βg j :=
      Nat.mul_pos (lt_of_lt_of_le (Nat.succ_pos _) hf.1) hf.2.1
    exact lt_of_lt_of_le hprod_pos (le_symMimoMaxDoF_of_mem (hmem j))
  have hterm_le : ∀ j : Fin J,
      (((Kg j : ℝ) / ((∑ i : Fin J, Kg i : ℕ) : ℝ)) /
          (symMimoMaxDoF (Kg j) L (Gg j) (tj j) : ℝ)) ≤
        (((Kg j : ℝ) / ((∑ i : Fin J, Kg i : ℕ) : ℝ)) / ((Ωg j : ℝ) * (βg j : ℝ))) := by
    intro j
    have hf := (mem_symMimoFeasiblePairs_iff.mp (hmem j)).2
    have hprod_pos : (0 : ℝ) < (Ωg j : ℝ) * (βg j : ℝ) := by
      have hp : 0 < Ωg j * βg j := Nat.mul_pos (lt_of_lt_of_le (Nat.succ_pos _) hf.1) hf.2.1
      exact_mod_cast hp
    have hle : (Ωg j : ℝ) * (βg j : ℝ) ≤ (symMimoMaxDoF (Kg j) L (Gg j) (tj j) : ℝ) := by
      exact_mod_cast le_symMimoMaxDoF_of_mem (hmem j)
    exact div_le_div_of_nonneg_left (by positivity) hprod_pos hle
  have hsum_pos :
      0 < ∑ j : Fin J,
        (((Kg j : ℝ) / ((∑ i : Fin J, Kg i : ℕ) : ℝ)) /
          (symMimoMaxDoF (Kg j) L (Gg j) (tj j) : ℝ)) := by
    have hj₀_pos :
        0 < (((Kg j₀ : ℝ) / ((∑ i : Fin J, Kg i : ℕ) : ℝ)) /
          (symMimoMaxDoF (Kg j₀) L (Gg j₀) (tj j₀) : ℝ)) := by
      have h1 : (0 : ℝ) < (Kg j₀ : ℝ) := Nat.cast_pos.mpr hKg_pos
      have h2 : (0 : ℝ) < ((∑ i : Fin J, Kg i : ℕ) : ℝ) := Nat.cast_pos.mpr hKpos
      have h3 : (0 : ℝ) < (symMimoMaxDoF (Kg j₀) L (Gg j₀) (tj j₀) : ℝ) :=
        Nat.cast_pos.mpr (hmax_pos j₀)
      positivity
    have hle_sum := Finset.single_le_sum
      (f := fun j : Fin J ↦
        (((Kg j : ℝ) / ((∑ i : Fin J, Kg i : ℕ) : ℝ)) /
          (symMimoMaxDoF (Kg j) L (Gg j) (tj j) : ℝ)))
      (fun j _ ↦ by positivity) (Finset.mem_univ j₀)
    exact lt_of_lt_of_le hj₀_pos hle_sum
  exact one_div_le_one_div_of_le hsum_pos (Finset.sum_le_sum fun j _ ↦ hterm_le j)

/-- Existence of optimal per-group parameters `(Ωstar j, βstar j)` achieving
`groupingOptimalDoF`. -/
theorem exists_grouping_optimal_params (J L : ℕ) (Gg Kg tj : Fin J → ℕ)
    (htK : ∀ j, tj j + 1 ≤ Kg j) (hL : 1 ≤ L) (hG : ∀ j, 1 ≤ Gg j) :
    ∃ Ωstar βstar : Fin J → ℕ,
      (∀ j, (Ωstar j, βstar j) ∈ symMimoFeasiblePairs (Kg j) L (Gg j) (tj j)) ∧
        groupingDoF J Kg Ωstar βstar = groupingOptimalDoF J L Gg Kg tj := by
  have hex : ∀ j : Fin J, ∃ p ∈ symMimoFeasiblePairs (Kg j) L (Gg j) (tj j),
      p.1 * p.2 = symMimoMaxDoF (Kg j) L (Gg j) (tj j) :=
    fun j ↦ exists_optimal_symMimoFeasible (htK j) hL (hG j)
  choose p hp hmax using hex
  refine ⟨fun j ↦ (p j).1, fun j ↦ (p j).2, hp, ?_⟩
  rw [groupingDoF_def, groupingOptimalDoF_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Nat.cast_mul, hmax j]

/-- Unicast spatial multiplexing bound: for any subset `Kbar` of users where each user `k ∈ Kbar`
decodes `d k ≤ G k` parallel streams and total simultaneous streams satisfy
`∑ k ∈ Kbar, d k ≤ L`, total streams are bounded by `min L (∑ k ∈ Kbar, G k)`. -/
theorem unicast_streams_le_min {K L : ℕ} (Kbar : Finset (Fin K)) (G d : Fin K → ℕ)
    (hdG : ∀ k ∈ Kbar, d k ≤ G k) (hdL : ∑ k ∈ Kbar, d k ≤ L) :
    ∑ k ∈ Kbar, d k ≤ min L (∑ k ∈ Kbar, G k) :=
  le_min hdL (Finset.sum_le_sum hdG)

end

end Papers.arxiv_2501_10854
