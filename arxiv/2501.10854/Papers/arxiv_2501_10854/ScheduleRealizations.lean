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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2501_10854.SystemModel
public import Papers.arxiv_2501_10854.Schemes

/-!
# Schedule Realizations for min-G, Grouping, and Phantom Delivery Schemes

Explicit `DeliverySchedule` constructions realizing the three asymmetric MIMO-CC delivery schemes
of Section III, proving exact bit conservation, connecting each schedule's `dofOfRate` to its
closed-form DoF expression, and deriving the high-SNR limit `lim_{SNR → ∞} R_total / log SNR`:

1. **min-G Schedule** (`minGSchedule`): cycles across all `Ω`-element subsets of `Fin K` over
   `Scheck = binom(K, Ω) * binom(Ω - 1, t)` transmissions with `β` parallel streams per user.
2. **Grouping Schedule** (`canonicalUserPartition`, `groupingSchedule`): partitions `Fin K` into
   `J` disjoint user groups of sizes `Kg j`, assigns orthogonal transmission intervals via
   `finSigmaFinEquiv`, and achieves `groupingDoF`.
3. **Phantom Schedule** (`phantomMcUsers`, `balancedUnicastUsers`, `balancedUnicastStreams`,
   `phantomSchedule`): combines `S_MC` multicast slots (each `Ωhat`-element subset appearing
   `binom(Ωhat - 1, t)` times) with `S_UC` unicast slots via `Fin.addCases`, proves the multicast
   double-counting identity (Eq. (21)) and partition decomposition, and connects to `phantomDoF`.

## Source correspondence

- Section III (`DoF.tex`, Eqs. (7)–(24), Lemma 1 (Eq. (18)), Theorem 2 (Eq. (20)),
  `arXiv:2501.10854v3`).
-/

namespace Papers.arxiv_2501_10854

open Filter Topology

@[expose] public section

/-! ### Subset-Cycling and Subpacket Size Helpers -/

/-- Deterministic cyclic selector over the `Ω`-element subsets of `A`, returning `∅` when empty. -/
noncomputable def cyclePowersetCard {K : ℕ} (A : Finset (Fin K)) (Ω s : ℕ) :
    Finset (Fin K) :=
  let subsets := A.powersetCard Ω
  if hC : 0 < subsets.card then
    (subsets.equivFin.symm ⟨s % subsets.card, Nat.mod_lt _ hC⟩).1
  else ∅

/-- Definition lemma for `cyclePowersetCard`. -/
theorem cyclePowersetCard_def {K : ℕ} (A : Finset (Fin K)) (Ω s : ℕ) :
    cyclePowersetCard A Ω s =
      let subsets := A.powersetCard Ω
      if hC : 0 < subsets.card then
        (subsets.equivFin.symm ⟨s % subsets.card, Nat.mod_lt _ hC⟩).1
      else ∅ := rfl

/-- When `Ω ≤ A.card`, `cyclePowersetCard A Ω s` belongs to `A.powersetCard Ω`. -/
theorem cyclePowersetCard_mem {K : ℕ} {A : Finset (Fin K)} {Ω : ℕ}
    (hΩ : Ω ≤ A.card) (s : ℕ) : cyclePowersetCard A Ω s ∈ A.powersetCard Ω := by
  have hC : 0 < (A.powersetCard Ω).card := by
    rw [Finset.card_powersetCard]; exact Nat.choose_pos hΩ
  rw [cyclePowersetCard_def]; simp only [hC, ↓reduceDIte]
  exact ((A.powersetCard Ω).equivFin.symm ⟨s % (A.powersetCard Ω).card, Nat.mod_lt _ hC⟩).2

/-- When `Ω ≤ A.card`, `cyclePowersetCard A Ω s ⊆ A`. -/
theorem cyclePowersetCard_subset {K : ℕ} {A : Finset (Fin K)} {Ω : ℕ}
    (hΩ : Ω ≤ A.card) (s : ℕ) : cyclePowersetCard A Ω s ⊆ A :=
  (Finset.mem_powersetCard.mp (cyclePowersetCard_mem hΩ s)).1

/-- When `Ω ≤ A.card`, `(cyclePowersetCard A Ω s).card = Ω`. -/
theorem card_cyclePowersetCard {K : ℕ} {A : Finset (Fin K)} {Ω : ℕ}
    (hΩ : Ω ≤ A.card) (s : ℕ) : (cyclePowersetCard A Ω s).card = Ω :=
  (Finset.mem_powersetCard.mp (cyclePowersetCard_mem hΩ s)).2

/-- Normalized subpacket size `F / (ϑ * φ)` for the min-G and Phantom schemes. -/
noncomputable def minGSubpacketSize (F : ℝ) (K t Ω β : ℕ) : ℝ :=
  F / ((minGSubfileCount K t * minGSubpacketFactor K t Ω β : ℕ) : ℝ)

/-- Definition lemma for `minGSubpacketSize`. -/
theorem minGSubpacketSize_def (F : ℝ) (K t Ω β : ℕ) :
    minGSubpacketSize F K t Ω β =
      F / ((minGSubfileCount K t * minGSubpacketFactor K t Ω β : ℕ) : ℝ) := rfl

/-- When `t + 1 ≤ Ω ≤ K`, `0 < β`, and `F ≠ 0`, `minGSubpacketSize F K t Ω β ≠ 0`. -/
theorem minGSubpacketSize_ne_zero {F : ℝ} {K t Ω β : ℕ}
    (hF : F ≠ 0) (htΩ : t + 1 ≤ Ω) (hΩK : Ω ≤ K) (hβ : 0 < β) :
    minGSubpacketSize F K t Ω β ≠ 0 := by
  have hden_pos : 0 < minGSubfileCount K t * minGSubpacketFactor K t Ω β := by
    rw [minGSubfileCount_def, minGSubpacketFactor_def, ← mul_assoc]
    exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))) hβ
  rw [minGSubpacketSize_def]
  exact div_ne_zero hF (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hden_pos))

/-- Normalized per-group subpacket size `F / (ϑ_{(j)} * φ_{(j)})` for the Grouping scheme. -/
noncomputable def groupSubpacketSize (F : ℝ) (Kj tj Ωj βj : ℕ) : ℝ :=
  F / ((groupSubfileCount Kj tj * groupSubpacketFactor Kj tj Ωj βj : ℕ) : ℝ)

/-- Definition lemma for `groupSubpacketSize`. -/
theorem groupSubpacketSize_def (F : ℝ) (Kj tj Ωj βj : ℕ) :
    groupSubpacketSize F Kj tj Ωj βj =
      F / ((groupSubfileCount Kj tj * groupSubpacketFactor Kj tj Ωj βj : ℕ) : ℝ) := rfl

/-! ### Section 1: min-G Schedule Realization (Section III-A) -/

/-- Genuine `DeliverySchedule` realization of the min-G scheme cycling over all `Ω`-element
subsets of `Fin K` with `β` streams per user and constant subpacket size `f₀`. -/
noncomputable def minGSchedule (K t Ω β : ℕ) (f₀ : ℝ) : DeliverySchedule K where
  numTransmissions := minGTransmissionCount K t Ω
  servedUsers s := cyclePowersetCard Finset.univ Ω s.1
  streamSize := fun _ ↦ f₀
  streamsPerUser := fun _ _ ↦ β

/-- Transmission slot count of `minGSchedule`. -/
@[simp] theorem minGSchedule_numTransmissions (K t Ω β : ℕ) (f₀ : ℝ) :
    (minGSchedule K t Ω β f₀).numTransmissions = minGTransmissionCount K t Ω := rfl

/-- Served users in slot `s` of `minGSchedule`. -/
theorem minGSchedule_servedUsers_def (K t Ω β : ℕ) (f₀ : ℝ)
    (s : Fin (minGSchedule K t Ω β f₀).numTransmissions) :
    (minGSchedule K t Ω β f₀).servedUsers s = cyclePowersetCard Finset.univ Ω s.1 := rfl

/-- Stream size in slot `s` of `minGSchedule`. -/
@[simp] theorem minGSchedule_streamSize (K t Ω β : ℕ) (f₀ : ℝ)
    (s : Fin (minGSchedule K t Ω β f₀).numTransmissions) :
    (minGSchedule K t Ω β f₀).streamSize s = f₀ := rfl

/-- Per-user stream count in slot `s` of `minGSchedule`. -/
@[simp] theorem minGSchedule_streamsPerUser (K t Ω β : ℕ) (f₀ : ℝ)
    (s : Fin (minGSchedule K t Ω β f₀).numTransmissions) (k : Fin K) :
    (minGSchedule K t Ω β f₀).streamsPerUser s k = β := rfl

/-- Each transmission of `minGSchedule` serves `Ω` users whenever `Ω ≤ K`. -/
theorem minGSchedule_servedUserCount {K t Ω β : ℕ} {f₀ : ℝ} (hΩK : Ω ≤ K)
    (s : Fin (minGSchedule K t Ω β f₀).numTransmissions) :
    (minGSchedule K t Ω β f₀).servedUserCount s = Ω := by
  rw [DeliverySchedule.servedUserCount_def, minGSchedule_servedUsers_def]
  exact card_cyclePowersetCard (by simpa using hΩK) s.1

/-- Total parallel streams delivered in each slot of `minGSchedule` equal `Ω * β` when `Ω ≤ K`. -/
theorem minGSchedule_totalStreamsAt {K t Ω β : ℕ} {f₀ : ℝ} (hΩK : Ω ≤ K)
    (s : Fin (minGSchedule K t Ω β f₀).numTransmissions) :
    (minGSchedule K t Ω β f₀).totalStreamsAt s = Ω * β := by
  rw [DeliverySchedule.totalStreamsAt_def]
  simp only [minGSchedule_streamsPerUser, Finset.sum_const, smul_eq_mul]
  rw [← DeliverySchedule.servedUserCount_def, minGSchedule_servedUserCount hΩK s]

/-- Total transmission slot count of `minGSchedule` is positive when `t + 1 ≤ Ω ≤ K`. -/
theorem minGSchedule_numTransmissions_pos {K t Ω : ℕ} (htΩ : t + 1 ≤ Ω) (hΩK : Ω ≤ K) :
    0 < minGTransmissionCount K t Ω := by
  rw [minGTransmissionCount_def]; exact Nat.mul_pos (Nat.choose_pos hΩK) (Nat.choose_pos (by omega))

/-- Exact bit conservation for `minGSchedule`: `K * F * (1 - γ) = ∑ s, f₀ * totalStreamsAt s`. -/
theorem minGSchedule_bit_conservation (net : AsymMimoNetwork) (t Ω β : ℕ)
    (hN : 0 < net.numFiles) (ht : net.numUsers * net.cacheFiles = t * net.numFiles)
    (htΩ : t + 1 ≤ Ω) (hΩK : Ω ≤ net.numUsers) (hβ : 0 < β) :
    let f₀ : ℝ := minGSubpacketSize net.fileSize net.numUsers t Ω β
    let sched := minGSchedule net.numUsers t Ω β f₀
    (net.numUsers : ℝ) * net.fileSize * net.missingFraction =
      ∑ s : Fin sched.numTransmissions, sched.streamSize s * (sched.totalStreamsAt s : ℝ) := by
  intro f₀ sched
  have hsum :
      (∑ s : Fin sched.numTransmissions, sched.streamSize s * (sched.totalStreamsAt s : ℝ)) =
        ((minGTransmissionCount net.numUsers t Ω : ℝ) * (Ω : ℝ) * (β : ℝ)) * f₀ := by
    have hterm : ∀ s : Fin sched.numTransmissions,
        sched.streamSize s * (sched.totalStreamsAt s : ℝ) = f₀ * ((Ω : ℝ) * (β : ℝ)) := by
      intro s; dsimp only [sched]
      rw [minGSchedule_streamSize, minGSchedule_totalStreamsAt hΩK s, Nat.cast_mul]
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_const, Finset.card_fin]
    dsimp only [sched]; rw [minGSchedule_numTransmissions, nsmul_eq_mul]; ring
  rw [hsum]; dsimp only [f₀]
  rw [minGSubpacketSize_def, minG_bits_conservation net t Ω β hN ht htΩ hΩK hβ]; ring

/-- Achievable DoF of `minGSchedule` equals `minGDoF Ω β = Ω * β`. -/
theorem minGSchedule_dof (K t Ω β : ℕ) (f₀ : ℝ)
    (hf₀ : f₀ ≠ 0) (htΩ : t + 1 ≤ Ω) (hΩK : Ω ≤ K) :
    (minGSchedule K t Ω β f₀).dofOfRate = minGDoF Ω β :=
  minG_dof_eq (minGSchedule K t Ω β f₀) Ω β f₀ hf₀
    (minGSchedule_numTransmissions_pos htΩ hΩK) (fun s ↦ minGSchedule_servedUserCount hΩK s)
    (fun s _ _ ↦ minGSchedule_streamsPerUser K t Ω β f₀ s _)
    (fun s ↦ minGSchedule_streamSize K t Ω β f₀ s)

/-- High-SNR DoF convergence for `minGSchedule`: `lim_{SNR → ∞} sumRate / log SNR = minGDoF Ω β`.
-/
theorem minGSchedule_tendsto_sumRate_div_log_snr (net : AsymMimoNetwork) (t Ω β : ℕ)
    (hN : 0 < net.numFiles) (hF : net.fileSize ≠ 0)
    (ht : net.numUsers * net.cacheFiles = t * net.numFiles)
    (htΩ : t + 1 ≤ Ω) (hΩK : Ω ≤ net.numUsers) (hβ : 0 < β)
    (rate : ℝ → Fin (minGTransmissionCount net.numUsers t Ω) → Fin net.numUsers → ℕ → ℝ)
    (hrate : ∀ s, ∀ k ∈ (minGSchedule net.numUsers t Ω β
        (minGSubpacketSize net.fileSize net.numUsers t Ω β)).servedUsers s,
      ∀ l < β, Tendsto (fun snr ↦ rate snr s k l / Real.log snr) atTop (𝓝 1)) :
    let f₀ : ℝ := minGSubpacketSize net.fileSize net.numUsers t Ω β
    let sched := minGSchedule net.numUsers t Ω β f₀
    Tendsto (fun snr ↦ sched.sumRate net (rate snr) / Real.log snr)
      atTop (𝓝 (minGDoF Ω β)) := by
  intro f₀ sched
  have hf₀ : f₀ ≠ 0 := minGSubpacketSize_ne_zero hF htΩ hΩK hβ
  have hS : 0 < sched.numTransmissions := minGSchedule_numTransmissions_pos htΩ hΩK
  have hstreams : ∀ s : Fin sched.numTransmissions, 0 < sched.totalStreamsAt s := by
    intro s; dsimp only [sched]; rw [minGSchedule_totalStreamsAt hΩK s]
    exact Nat.mul_pos (by omega) hβ
  have htotal : sched.totalStreamSize ≠ 0 := by
    rw [DeliverySchedule.totalStreamSize_def]
    have hsum : (∑ s : Fin sched.numTransmissions, sched.streamSize s) =
        (sched.numTransmissions : ℝ) * f₀ := by
      have ht' : ∀ s : Fin sched.numTransmissions, sched.streamSize s = f₀ :=
        fun s ↦ minGSchedule_streamSize _ _ _ _ _ s
      rw [Finset.sum_congr rfl fun s _ ↦ ht' s, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hsum]; exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hS)) hf₀
  have hlim := tendsto_sumRate_div_log_snr net sched rate hstreams htotal hrate
  have hcons := minGSchedule_bit_conservation net t Ω β hN ht htΩ hΩK hβ
  have hdof_eq :
      (net.numUsers : ℝ) * net.fileSize * net.missingFraction / sched.totalStreamSize =
        minGDoF Ω β := by
    rw [dof_eq_weighted_streams net sched hcons]
    exact minGSchedule_dof net.numUsers t Ω β f₀ hf₀ htΩ hΩK
  rwa [hdof_eq] at hlim

/-! ### Section 2: Canonical User Partition and Grouping Schedule (Section III-B) -/

/-- Canonical disjoint partition of `Fin (∑ j, Kg j)` into `J` user groups of sizes `Kg j`. -/
def canonicalUserPartition {J : ℕ} (Kg : Fin J → ℕ) (j : Fin J) :
    Finset (Fin (∑ i, Kg i)) :=
  (Finset.univ : Finset (Fin (Kg j))).map
    ⟨fun i ↦ finSigmaFinEquiv ⟨j, i⟩, fun _ _ h ↦
      eq_of_heq (Sigma.ext_iff.mp (finSigmaFinEquiv.injective h)).2⟩

/-- Definition lemma for `canonicalUserPartition`. -/
theorem canonicalUserPartition_def {J : ℕ} (Kg : Fin J → ℕ) (j : Fin J) :
    canonicalUserPartition Kg j =
      (Finset.univ : Finset (Fin (Kg j))).map
        ⟨fun i ↦ finSigmaFinEquiv ⟨j, i⟩, fun _ _ h ↦
          eq_of_heq (Sigma.ext_iff.mp (finSigmaFinEquiv.injective h)).2⟩ := rfl

/-- Membership in `canonicalUserPartition Kg j` holds iff `(finSigmaFinEquiv.symm k).1 = j`. -/
@[simp] theorem mem_canonicalUserPartition_iff {J : ℕ} (Kg : Fin J → ℕ) (j : Fin J)
    (k : Fin (∑ i, Kg i)) :
    k ∈ canonicalUserPartition Kg j ↔ (finSigmaFinEquiv.symm k).1 = j := by
  rw [canonicalUserPartition_def, Finset.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩; exact congrArg Sigma.fst (finSigmaFinEquiv.symm_apply_apply ⟨j, i⟩)
  · intro hk
    rcases hp : finSigmaFinEquiv.symm k with ⟨j', i⟩
    have hj : j' = j := by simpa [hp] using hk
    subst hj
    refine ⟨i, Finset.mem_univ i, ?_⟩
    change finSigmaFinEquiv ⟨j', i⟩ = k
    rw [← hp, finSigmaFinEquiv.apply_symm_apply]

/-- The groups in `canonicalUserPartition Kg` are pairwise disjoint. -/
theorem canonicalUserPartition_pairwise_disjoint {J : ℕ} (Kg : Fin J → ℕ) :
    Pairwise fun j₁ j₂ ↦
      Disjoint (canonicalUserPartition Kg j₁) (canonicalUserPartition Kg j₂) := by
  intro j₁ j₂ hne
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  rw [mem_canonicalUserPartition_iff] at hk₁ hk₂
  exact hne (hk₁.symm.trans hk₂)

/-- Group `j` of `canonicalUserPartition Kg` has cardinality `Kg j`. -/
@[simp] theorem canonicalUserPartition_card {J : ℕ} (Kg : Fin J → ℕ) (j : Fin J) :
    (canonicalUserPartition Kg j).card = Kg j := by
  rw [canonicalUserPartition_def, Finset.card_map, Finset.card_fin]

/-- Sum of group cardinalities in `canonicalUserPartition Kg` equals `∑ j, Kg j`. -/
theorem canonicalUserPartition_sum_card {J : ℕ} (Kg : Fin J → ℕ) :
    ∑ j : Fin J, (canonicalUserPartition Kg j).card = ∑ j : Fin J, Kg j := by simp

/-- The groups in `canonicalUserPartition Kg` cover `Finset.univ`. -/
@[simp] theorem canonicalUserPartition_biUnion {J : ℕ} (Kg : Fin J → ℕ) :
    (Finset.univ : Finset (Fin J)).biUnion (canonicalUserPartition Kg) = Finset.univ := by
  ext k
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_canonicalUserPartition_iff,
    iff_true]
  exact ⟨(finSigmaFinEquiv.symm k).1, rfl⟩

/-- Genuine `DeliverySchedule` realization of the Grouping scheme over `J` user groups `U j`
with transmission counts `S_g j`, active user counts `Ω_g j`, stream counts `β_g j`, and stream
sizes `f_g j`. -/
noncomputable def groupingSchedule (K J : ℕ) (U : Fin J → Finset (Fin K))
    (S_g Ω_g β_g : Fin J → ℕ) (f_g : Fin J → ℝ) : DeliverySchedule K where
  numTransmissions := ∑ j : Fin J, S_g j
  servedUsers s :=
    let p := finSigmaFinEquiv.symm s
    cyclePowersetCard (U p.1) (Ω_g p.1) p.2.1
  streamSize s := f_g (finSigmaFinEquiv.symm s).1
  streamsPerUser s _ := β_g (finSigmaFinEquiv.symm s).1

/-- Transmission slot count of `groupingSchedule`. -/
@[simp] theorem groupingSchedule_numTransmissions (K J : ℕ) (U : Fin J → Finset (Fin K))
    (S_g Ω_g β_g : Fin J → ℕ) (f_g : Fin J → ℝ) :
    (groupingSchedule K J U S_g Ω_g β_g f_g).numTransmissions = ∑ j : Fin J, S_g j := rfl

/-- Stream size in slot `s` of `groupingSchedule`. -/
@[simp] theorem groupingSchedule_streamSize (K J : ℕ) (U : Fin J → Finset (Fin K))
    (S_g Ω_g β_g : Fin J → ℕ) (f_g : Fin J → ℝ)
    (s : Fin (groupingSchedule K J U S_g Ω_g β_g f_g).numTransmissions) :
    (groupingSchedule K J U S_g Ω_g β_g f_g).streamSize s =
      f_g (finSigmaFinEquiv.symm s).1 := rfl

/-- Per-user stream count in slot `s` of `groupingSchedule`. -/
@[simp] theorem groupingSchedule_streamsPerUser (K J : ℕ) (U : Fin J → Finset (Fin K))
    (S_g Ω_g β_g : Fin J → ℕ) (f_g : Fin J → ℝ)
    (s : Fin (groupingSchedule K J U S_g Ω_g β_g f_g).numTransmissions) (k : Fin K) :
    (groupingSchedule K J U S_g Ω_g β_g f_g).streamsPerUser s k =
      β_g (finSigmaFinEquiv.symm s).1 := rfl

/-- Served users in slot `s` of `groupingSchedule`. -/
theorem groupingSchedule_servedUsers_def (K J : ℕ) (U : Fin J → Finset (Fin K))
    (S_g Ω_g β_g : Fin J → ℕ) (f_g : Fin J → ℝ)
    (s : Fin (groupingSchedule K J U S_g Ω_g β_g f_g).numTransmissions) :
    (groupingSchedule K J U S_g Ω_g β_g f_g).servedUsers s =
      cyclePowersetCard (U (finSigmaFinEquiv.symm s).1)
        (Ω_g (finSigmaFinEquiv.symm s).1) (finSigmaFinEquiv.symm s).2.1 := rfl

/-- In slot `finSigmaFinEquiv ⟨j, r⟩`, `groupingSchedule` serves a subset of `U j`. -/
theorem groupingSchedule_servedUsers_subset {K J : ℕ} {U : Fin J → Finset (Fin K)}
    {S_g Ω_g β_g : Fin J → ℕ} {f_g : Fin J → ℝ} (hΩ : ∀ j, Ω_g j ≤ (U j).card)
    (j : Fin J) (r : Fin (S_g j)) :
    (groupingSchedule K J U S_g Ω_g β_g f_g).servedUsers (finSigmaFinEquiv ⟨j, r⟩) ⊆ U j := by
  have h := groupingSchedule_servedUsers_def K J U S_g Ω_g β_g f_g (finSigmaFinEquiv ⟨j, r⟩)
  rw [h, Equiv.symm_apply_apply]
  exact cyclePowersetCard_subset (hΩ j) r.1

/-- Served user count in slot `s` of `groupingSchedule`. -/
theorem groupingSchedule_servedUserCount {K J : ℕ} {U : Fin J → Finset (Fin K)}
    {S_g Ω_g β_g : Fin J → ℕ} {f_g : Fin J → ℝ} (hΩ : ∀ j, Ω_g j ≤ (U j).card)
    (s : Fin (groupingSchedule K J U S_g Ω_g β_g f_g).numTransmissions) :
    (groupingSchedule K J U S_g Ω_g β_g f_g).servedUserCount s =
      Ω_g (finSigmaFinEquiv.symm s).1 := by
  rw [DeliverySchedule.servedUserCount_def, groupingSchedule_servedUsers_def]
  exact card_cyclePowersetCard (hΩ _) _

/-- Total parallel streams in slot `s` of `groupingSchedule`. -/
theorem groupingSchedule_totalStreamsAt {K J : ℕ} {U : Fin J → Finset (Fin K)}
    {S_g Ω_g β_g : Fin J → ℕ} {f_g : Fin J → ℝ} (hΩ : ∀ j, Ω_g j ≤ (U j).card)
    (s : Fin (groupingSchedule K J U S_g Ω_g β_g f_g).numTransmissions) :
    (groupingSchedule K J U S_g Ω_g β_g f_g).totalStreamsAt s =
      Ω_g (finSigmaFinEquiv.symm s).1 * β_g (finSigmaFinEquiv.symm s).1 := by
  rw [DeliverySchedule.totalStreamsAt_def]
  simp only [groupingSchedule_streamsPerUser, Finset.sum_const, smul_eq_mul]
  rw [← DeliverySchedule.servedUserCount_def, groupingSchedule_servedUserCount hΩ s]

/-- Total subpacket stream size across all slots of `groupingSchedule`. -/
theorem groupingSchedule_totalStreamSize (K J : ℕ) (U : Fin J → Finset (Fin K))
    (S_g Ω_g β_g : Fin J → ℕ) (f_g : Fin J → ℝ) :
    (groupingSchedule K J U S_g Ω_g β_g f_g).totalStreamSize =
      ∑ j : Fin J, (S_g j : ℝ) * f_g j := by
  rw [DeliverySchedule.totalStreamSize_def]
  let e : Fin (groupingSchedule K J U S_g Ω_g β_g f_g).numTransmissions ≃
      (j : Fin J) × Fin (S_g j) :=
    (finCongr (groupingSchedule_numTransmissions K J U S_g Ω_g β_g f_g)).trans
      finSigmaFinEquiv.symm
  have hterm : ∀ s : Fin (groupingSchedule K J U S_g Ω_g β_g f_g).numTransmissions,
      (groupingSchedule K J U S_g Ω_g β_g f_g).streamSize s = f_g (e s).1 := fun s ↦ by
    rw [groupingSchedule_streamSize]; rfl
  rw [Fintype.sum_equiv e _ (fun p ↦ f_g p.1) hterm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Stream-weighted sum of parallel streams across all slots of `groupingSchedule`. -/
theorem groupingSchedule_weightedStreams {K J : ℕ} {U : Fin J → Finset (Fin K)}
    {S_g Ω_g β_g : Fin J → ℕ} {f_g : Fin J → ℝ} (hΩ : ∀ j, Ω_g j ≤ (U j).card) :
    (∑ s : Fin (groupingSchedule K J U S_g Ω_g β_g f_g).numTransmissions,
        (groupingSchedule K J U S_g Ω_g β_g f_g).streamSize s *
          ((groupingSchedule K J U S_g Ω_g β_g f_g).totalStreamsAt s : ℝ)) =
      ∑ j : Fin J, (S_g j : ℝ) * f_g j * (Ω_g j : ℝ) * (β_g j : ℝ) := by
  let e : Fin (groupingSchedule K J U S_g Ω_g β_g f_g).numTransmissions ≃
      (j : Fin J) × Fin (S_g j) :=
    (finCongr (groupingSchedule_numTransmissions K J U S_g Ω_g β_g f_g)).trans
      finSigmaFinEquiv.symm
  have hterm : ∀ s : Fin (groupingSchedule K J U S_g Ω_g β_g f_g).numTransmissions,
      (groupingSchedule K J U S_g Ω_g β_g f_g).streamSize s *
          ((groupingSchedule K J U S_g Ω_g β_g f_g).totalStreamsAt s : ℝ) =
        f_g (e s).1 * ((Ω_g (e s).1 : ℝ) * (β_g (e s).1 : ℝ)) := fun s ↦ by
    rw [groupingSchedule_streamSize, groupingSchedule_totalStreamsAt hΩ s, Nat.cast_mul]; rfl
  rw [Fintype.sum_equiv e _ (fun p ↦ f_g p.1 * ((Ω_g p.1 : ℝ) * (β_g p.1 : ℝ))) hterm,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Exact bit conservation for `groupingSchedule`: summing missing-bit delivery across all `J`
groups yields `K * F * (1 - γ)`. -/
theorem groupingSchedule_bit_conservation (net : AsymMimoNetwork) (J : ℕ)
    (U : Fin J → Finset (Fin net.numUsers)) (Kg tj Ωg βg : Fin J → ℕ)
    (hN : 0 < net.numFiles) (hK : net.numUsers = ∑ j : Fin J, Kg j)
    (hU_card : ∀ j, (U j).card = Kg j) (ht : ∀ j, Kg j * net.cacheFiles = tj j * net.numFiles)
    (htΩ : ∀ j, tj j + 1 ≤ Ωg j) (hΩK : ∀ j, Ωg j ≤ Kg j) (hβ : ∀ j, 0 < βg j) :
    let S_g : Fin J → ℕ := fun j ↦ groupTransmissionCount (Kg j) (tj j) (Ωg j)
    let f_g : Fin J → ℝ := fun j ↦ groupSubpacketSize net.fileSize (Kg j) (tj j) (Ωg j) (βg j)
    let sched := groupingSchedule net.numUsers J U S_g Ωg βg f_g
    (net.numUsers : ℝ) * net.fileSize * net.missingFraction =
      ∑ s : Fin sched.numTransmissions, sched.streamSize s * (sched.totalStreamsAt s : ℝ) := by
  intro S_g f_g sched
  have hΩU : ∀ j, Ωg j ≤ (U j).card := fun j ↦ (hU_card j).symm ▸ hΩK j
  rw [groupingSchedule_weightedStreams hΩU]
  have hterm : ∀ j : Fin J,
      (S_g j : ℝ) * f_g j * (Ωg j : ℝ) * (βg j : ℝ) =
        (Kg j : ℝ) * net.missingFraction * net.fileSize := by
    intro j
    have hex := grouping_missing_bits_exact (Kg j) net.cacheFiles net.numFiles (tj j) (Ωg j)
      (βg j) net.fileSize hN (ht j) (htΩ j) (hΩK j) (hβ j)
    rw [← AsymMimoNetwork.cacheRatio_def, ← AsymMimoNetwork.missingFraction_def] at hex
    dsimp only [S_g, f_g]; rw [groupSubpacketSize_def]
    calc
      (groupTransmissionCount (Kg j) (tj j) (Ωg j) : ℝ) *
          (net.fileSize / ((groupSubfileCount (Kg j) (tj j) *
            groupSubpacketFactor (Kg j) (tj j) (Ωg j) (βg j) : ℕ) : ℝ)) *
          (Ωg j : ℝ) * (βg j : ℝ)
          = ((groupTransmissionCount (Kg j) (tj j) (Ωg j) : ℝ) * (Ωg j : ℝ) * (βg j : ℝ)) *
              (net.fileSize / ((groupSubfileCount (Kg j) (tj j) *
                groupSubpacketFactor (Kg j) (tj j) (Ωg j) (βg j) : ℕ) : ℝ)) := by ring
      _ = (Kg j : ℝ) * net.missingFraction * net.fileSize := hex
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Nat.cast_sum, ← hK]; ring

/-- Achievable DoF of `groupingSchedule` equals `groupingDoF J Kg Ωg βg`. -/
theorem groupingSchedule_dof (K J M N : ℕ) (U : Fin J → Finset (Fin K))
    (Kg tj Ωg βg : Fin J → ℕ) (F : ℝ)
    (hN : 0 < N) (hMltN : M < N) (hF : F ≠ 0) (hKpos : 0 < ∑ j : Fin J, Kg j)
    (hU_card : ∀ j, (U j).card = Kg j) (ht : ∀ j, Kg j * M = tj j * N)
    (htΩ : ∀ j, tj j + 1 ≤ Ωg j) (hΩK : ∀ j, Ωg j ≤ Kg j) (hβ : ∀ j, 0 < βg j) :
    let S_g : Fin J → ℕ := fun j ↦ groupTransmissionCount (Kg j) (tj j) (Ωg j)
    let f_g : Fin J → ℝ := fun j ↦ groupSubpacketSize F (Kg j) (tj j) (Ωg j) (βg j)
    (groupingSchedule K J U S_g Ωg βg f_g).dofOfRate = groupingDoF J Kg Ωg βg := by
  intro S_g f_g
  have hΩU : ∀ j, Ωg j ≤ (U j).card := fun j ↦ (hU_card j).symm ▸ hΩK j
  rw [DeliverySchedule.dofOfRate_def, groupingSchedule_weightedStreams hΩU,
    groupingSchedule_totalStreamSize]
  have hf_eq : f_g = fun j ↦ F / ((groupSubfileCount (Kg j) (tj j) *
      groupSubpacketFactor (Kg j) (tj j) (Ωg j) (βg j) : ℕ) : ℝ) :=
    funext fun j ↦ groupSubpacketSize_def F (Kg j) (tj j) (Ωg j) (βg j)
  rw [hf_eq]; exact grouping_dof_eq J M N Kg tj Ωg βg F hN hMltN hF hKpos ht htΩ hΩK hβ

/-- High-SNR DoF convergence for `groupingSchedule`:
`lim_{SNR → ∞} sumRate / log SNR = groupingDoF J Kg Ωg βg`. -/
theorem groupingSchedule_tendsto_sumRate_div_log_snr (net : AsymMimoNetwork) (J : ℕ)
    (U : Fin J → Finset (Fin net.numUsers)) (Kg tj Ωg βg : Fin J → ℕ)
    (hN : 0 < net.numFiles) (hMltN : net.cacheFiles < net.numFiles) (hF : net.fileSize ≠ 0)
    (hK : net.numUsers = ∑ j : Fin J, Kg j) (hKpos : 0 < net.numUsers)
    (hU_card : ∀ j, (U j).card = Kg j)
    (ht : ∀ j, Kg j * net.cacheFiles = tj j * net.numFiles)
    (htΩ : ∀ j, tj j + 1 ≤ Ωg j) (hΩK : ∀ j, Ωg j ≤ Kg j) (hβ : ∀ j, 0 < βg j)
    (rate : ℝ → Fin (∑ j : Fin J, groupTransmissionCount (Kg j) (tj j) (Ωg j)) →
      Fin net.numUsers → ℕ → ℝ)
    (hrate : ∀ s, ∀ k ∈ (groupingSchedule net.numUsers J U
        (fun j ↦ groupTransmissionCount (Kg j) (tj j) (Ωg j)) Ωg βg
        (fun j ↦ groupSubpacketSize net.fileSize (Kg j) (tj j) (Ωg j) (βg j))).servedUsers s,
      ∀ l < βg (finSigmaFinEquiv.symm s).1,
        Tendsto (fun snr ↦ rate snr s k l / Real.log snr) atTop (𝓝 1)) :
    let S_g : Fin J → ℕ := fun j ↦ groupTransmissionCount (Kg j) (tj j) (Ωg j)
    let f_g : Fin J → ℝ := fun j ↦ groupSubpacketSize net.fileSize (Kg j) (tj j) (Ωg j) (βg j)
    let sched := groupingSchedule net.numUsers J U S_g Ωg βg f_g
    Tendsto (fun snr ↦ sched.sumRate net (rate snr) / Real.log snr)
      atTop (𝓝 (groupingDoF J Kg Ωg βg)) := by
  intro S_g f_g sched
  have hΩU : ∀ j, Ωg j ≤ (U j).card := fun j ↦ (hU_card j).symm ▸ hΩK j
  have hKsum_pos : 0 < ∑ j : Fin J, Kg j := hK ▸ hKpos
  have hstreams : ∀ s : Fin sched.numTransmissions, 0 < sched.totalStreamsAt s := by
    intro s; dsimp only [sched]; rw [groupingSchedule_totalStreamsAt hΩU s]
    exact Nat.mul_pos (by have := htΩ (finSigmaFinEquiv.symm s).1; omega) (hβ _)
  have hJpos : 0 < J := by
    by_contra hJ0; have h0 : J = 0 := Nat.eq_zero_of_not_pos hJ0; subst h0; simp at hKsum_pos
  have htotal : sched.totalStreamSize ≠ 0 := by
    dsimp only [sched]; rw [groupingSchedule_totalStreamSize]
    have hpos_term : ∀ j : Fin J, 0 < (S_g j : ℝ) / ((groupSubfileCount (Kg j) (tj j) *
        groupSubpacketFactor (Kg j) (tj j) (Ωg j) (βg j) : ℕ) : ℝ) := fun j ↦ by
      have hS_pos : 0 < S_g j := by
        dsimp [S_g]; rw [groupTransmissionCount_def]
        exact Nat.mul_pos (Nat.choose_pos (hΩK j)) (Nat.choose_pos (by have := htΩ j; omega))
      have hden_pos : 0 < groupSubfileCount (Kg j) (tj j) *
          groupSubpacketFactor (Kg j) (tj j) (Ωg j) (βg j) := by
        rw [groupSubfileCount_def, groupSubpacketFactor_def, ← mul_assoc]
        exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by have := htΩ j; have := hΩK j; omega))
          (Nat.choose_pos (by have := htΩ j; have := hΩK j; omega))) (hβ j)
      exact div_pos (Nat.cast_pos.mpr hS_pos) (Nat.cast_pos.mpr hden_pos)
    have hsum_pos := Finset.sum_pos (fun j _ ↦ hpos_term j) ⟨⟨0, hJpos⟩, Finset.mem_univ _⟩
    have hrewrite : (∑ j : Fin J, (S_g j : ℝ) * f_g j) = net.fileSize * ∑ j : Fin J,
        (S_g j : ℝ) / ((groupSubfileCount (Kg j) (tj j) *
          groupSubpacketFactor (Kg j) (tj j) (Ωg j) (βg j) : ℕ) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [f_g]; rw [groupSubpacketSize_def]; ring
    rw [hrewrite]; exact mul_ne_zero hF (ne_of_gt hsum_pos)
  have hrate' : ∀ s, ∀ k ∈ sched.servedUsers s, ∀ l < sched.streamsPerUser s k,
      Tendsto (fun snr ↦ rate snr s k l / Real.log snr) atTop (𝓝 1) := by
    intro s k hk l hl
    have hl' : l < βg (finSigmaFinEquiv.symm s).1 := by
      dsimp only [sched] at hl; rwa [groupingSchedule_streamsPerUser] at hl
    exact hrate s k hk l hl'
  have hlim := tendsto_sumRate_div_log_snr net sched rate hstreams htotal hrate'
  have hcons := groupingSchedule_bit_conservation net J U Kg tj Ωg βg hN hK hU_card ht htΩ hΩK hβ
  have hdof_eq : (net.numUsers : ℝ) * net.fileSize * net.missingFraction / sched.totalStreamSize =
      groupingDoF J Kg Ωg βg := by
    rw [dof_eq_weighted_streams net sched hcons]
    exact groupingSchedule_dof net.numUsers J net.cacheFiles net.numFiles U Kg tj Ωg βg
      net.fileSize hN hMltN hF hKsum_pos hU_card ht htΩ hΩK hβ
  rwa [hdof_eq] at hlim

/-! ### Section 3: Phantom Schedule Realization & Double-Counting (Section III-C) -/

/-- Subset of `Ωhat` users served in multicast slot `s` of the Phantom scheme via
`finProdFinEquiv.symm`. -/
noncomputable def phantomMcUsers (K t Ωhat : ℕ)
    (s : Fin (minGTransmissionCount K t Ωhat)) : Finset (Fin K) :=
  let subsets := (Finset.univ : Finset (Fin K)).powersetCard Ωhat
  have hcard : subsets.card = Nat.choose K Ωhat := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  ((subsets.equivFinOfCardEq hcard).symm
    (finProdFinEquiv.symm (Fin.cast (minGTransmissionCount_def K t Ωhat) s)).1).1

/-- Definition lemma for `phantomMcUsers`. -/
theorem phantomMcUsers_def (K t Ωhat : ℕ) (s : Fin (minGTransmissionCount K t Ωhat)) :
    phantomMcUsers K t Ωhat s =
      let subsets := (Finset.univ : Finset (Fin K)).powersetCard Ωhat
      have hcard : subsets.card = Nat.choose K Ωhat := by
        rw [Finset.card_powersetCard, Finset.card_fin]
      ((subsets.equivFinOfCardEq hcard).symm
        (finProdFinEquiv.symm (Fin.cast (minGTransmissionCount_def K t Ωhat) s)).1).1 := rfl

/-- Every multicast slot of `phantomMcUsers` serves an `Ωhat`-element subset of `Fin K`. -/
theorem phantomMcUsers_mem (K t Ωhat : ℕ) (s : Fin (minGTransmissionCount K t Ωhat)) :
    phantomMcUsers K t Ωhat s ∈ (Finset.univ : Finset (Fin K)).powersetCard Ωhat := by
  let subsets := (Finset.univ : Finset (Fin K)).powersetCard Ωhat
  have hcard : subsets.card = Nat.choose K Ωhat := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  exact ((subsets.equivFinOfCardEq hcard).symm
    (finProdFinEquiv.symm (Fin.cast (minGTransmissionCount_def K t Ωhat) s)).1).2

/-- Cardinality of `phantomMcUsers K t Ωhat s` is `Ωhat`. -/
theorem card_phantomMcUsers (K t Ωhat : ℕ) (s : Fin (minGTransmissionCount K t Ωhat)) :
    (phantomMcUsers K t Ωhat s).card = Ωhat :=
  (Finset.mem_powersetCard.mp (phantomMcUsers_mem K t Ωhat s)).2

/-- Each `Ωhat`-element subset `S ⊆ Fin K` appears in exactly `binom(Ωhat - 1, t)` multicast
slots of `phantomMcUsers`. -/
theorem card_filter_phantomMcUsers_eq (K t Ωhat : ℕ) {S : Finset (Fin K)}
    (hS : S ∈ (Finset.univ : Finset (Fin K)).powersetCard Ωhat) :
    ((Finset.univ : Finset (Fin (minGTransmissionCount K t Ωhat))).filter
      (fun s ↦ phantomMcUsers K t Ωhat s = S)).card = Nat.choose (Ωhat - 1) t := by
  let subsets := (Finset.univ : Finset (Fin K)).powersetCard Ωhat
  have hcard : subsets.card = Nat.choose K Ωhat := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  let e : Fin (minGTransmissionCount K t Ωhat) ≃
      Fin (Nat.choose K Ωhat) × Fin (Nat.choose (Ωhat - 1) t) :=
    (finCongr (minGTransmissionCount_def K t Ωhat)).trans finProdFinEquiv.symm
  let eqv := subsets.equivFinOfCardEq hcard
  rw [Finset.card_filter]
  rw [Fintype.sum_equiv e _ (fun p ↦ if (eqv.symm p.1).1 = S then 1 else 0)
    (fun s ↦ by dsimp [phantomMcUsers, e, eqv, subsets]; rfl)]
  rw [Fintype.sum_prod_type]
  let i₀ : Fin (Nat.choose K Ωhat) := eqv ⟨S, hS⟩
  have hiff : ∀ i : Fin (Nat.choose K Ωhat), (eqv.symm i).1 = S ↔ i = i₀ := fun i ↦
    ⟨fun hi ↦ by
      have hsub : eqv.symm i = ⟨S, hS⟩ := Subtype.ext hi
      calc
        i = eqv (eqv.symm i) := (eqv.apply_symm_apply i).symm
        _ = eqv ⟨S, hS⟩ := congrArg eqv hsub,
      fun hi ↦ by subst hi; simp [i₀]⟩
  have houter : ∀ i : Fin (Nat.choose K Ωhat),
      (∑ _j : Fin (Nat.choose (Ωhat - 1) t), if (eqv.symm i).1 = S then 1 else 0) =
        if i = i₀ then Nat.choose (Ωhat - 1) t else 0 := by
    intro i; by_cases hi : i = i₀
    · have heq : (eqv.symm i).1 = S := (hiff i).mpr hi
      rw [heq]; simp [hi]
    · have hne : (eqv.symm i).1 ≠ S := fun h ↦ hi ((hiff i).mp h)
      simp [hne, hi]
  simp only [houter, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Summing a function of `phantomMcUsers` over all `S_MC` multicast slots equals
`binom(Ωhat - 1, t)` times the sum over all `Ωhat`-element subsets of `Fin K`. -/
theorem sum_phantomMcUsers (K t Ωhat : ℕ) (g : Finset (Fin K) → ℕ) :
    (∑ s : Fin (minGTransmissionCount K t Ωhat), g (phantomMcUsers K t Ωhat s)) =
      Nat.choose (Ωhat - 1) t *
        ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard Ωhat, g S := by
  let subsets := (Finset.univ : Finset (Fin K)).powersetCard Ωhat
  have hcard : subsets.card = Nat.choose K Ωhat := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  let e : Fin (minGTransmissionCount K t Ωhat) ≃
      Fin (Nat.choose K Ωhat) × Fin (Nat.choose (Ωhat - 1) t) :=
    (finCongr (minGTransmissionCount_def K t Ωhat)).trans finProdFinEquiv.symm
  let eqv := subsets.equivFinOfCardEq hcard
  rw [Fintype.sum_equiv e _ (fun p ↦ g (eqv.symm p.1).1)
    (fun s ↦ by dsimp [phantomMcUsers, e, eqv, subsets]; rfl)]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ i : Fin (Nat.choose K Ωhat),
      (∑ _j : Fin (Nat.choose (Ωhat - 1) t), g (eqv.symm i).1) =
        Nat.choose (Ωhat - 1) t * g (eqv.symm i).1 := fun i ↦ by
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_equiv eqv.symm _ (fun S : subsets ↦ g S.1) (fun _ ↦ rfl)]
  exact Finset.sum_coe_sort subsets g

/-- Double-counting across all `Ω`-element subsets of `Fin K`:
`∑ S ∈ univ.powersetCard Ω, ∑ k ∈ S, f k = binom(K - 1, Ω - 1) * ∑ k, f k`. -/
theorem sum_powersetCard_sum {K Ω : ℕ} (hΩ : 1 ≤ Ω) (f : Fin K → ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard Ω, ∑ k ∈ S, f k =
      Nat.choose (K - 1) (Ω - 1) * ∑ k : Fin K, f k := by
  have hinner : ∀ S ∈ (Finset.univ : Finset (Fin K)).powersetCard Ω,
      ∑ k ∈ S, f k = ∑ k : Fin K, if k ∈ S then f k else 0 := by
    intro S _; rw [← Finset.sum_filter]; congr 1; ext k; simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hk_term : ∀ k : Fin K,
      (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard Ω, if k ∈ S then f k else 0) =
        Nat.choose (K - 1) (Ω - 1) * f k := by
    intro k
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    have hfilt :
        ((Finset.univ : Finset (Fin K)).powersetCard Ω).filter (fun S ↦ k ∈ S) =
          ((Finset.univ : Finset (Fin K)).powersetCard Ω).filter (fun S ↦ {k} ⊆ S) := by
      congr 1; ext S; simp [Finset.singleton_subset_iff]
    rw [hfilt, Finset.card_filter_powersetCard_subset {k} Finset.univ Ω (Finset.subset_univ _)
      (by simpa using hΩ), Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
  rw [Finset.sum_congr rfl fun k _ ↦ hk_term k, ← Finset.mul_sum]

/-- Balanced unicast user assignment cycling over `d`-element subsets of `U_uc` across `S_UC`
slots. -/
noncomputable def balancedUnicastUsers {K : ℕ} (U_uc : Finset (Fin K)) (d S_UC : ℕ) :
    Fin S_UC → Finset (Fin K) :=
  fun s ↦ cyclePowersetCard U_uc d s.1

/-- Definition lemma for `balancedUnicastUsers`. -/
theorem balancedUnicastUsers_def {K : ℕ} (U_uc : Finset (Fin K)) (d S_UC : ℕ) (s : Fin S_UC) :
    balancedUnicastUsers U_uc d S_UC s = cyclePowersetCard U_uc d s.1 := rfl

/-- Constant per-user unicast stream allocation assigning `r` streams per scheduled user. -/
def balancedUnicastStreams (K r S_UC : ℕ) : Fin S_UC → Fin K → ℕ :=
  fun _ _ ↦ r

/-- Definition lemma for `balancedUnicastStreams`. -/
theorem balancedUnicastStreams_def (K r S_UC : ℕ) (s : Fin S_UC) (k : Fin K) :
    balancedUnicastStreams K r S_UC s k = r := rfl

/-- When `d ≤ U_uc.card` and `d * r = L`, each slot of `balancedUnicastUsers` /
`balancedUnicastStreams` delivers `L` total streams while respecting `r ≤ G k` on `U_uc`. -/
theorem balancedUnicast_sum_streams {K : ℕ} (U_uc : Finset (Fin K)) (G : Fin K → ℕ)
    (d r L S_UC : ℕ) (hd : d ≤ U_uc.card) (hdr : d * r = L) (hrG : ∀ k ∈ U_uc, r ≤ G k)
    (s : Fin S_UC) :
    (∀ k ∈ balancedUnicastUsers U_uc d S_UC s, balancedUnicastStreams K r S_UC s k ≤ G k) ∧
      ∑ k ∈ balancedUnicastUsers U_uc d S_UC s, balancedUnicastStreams K r S_UC s k = L := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [balancedUnicastStreams_def]
    exact hrG k (cyclePowersetCard_subset hd s.1 (by simpa [balancedUnicastUsers_def] using hk))
  · rw [balancedUnicastUsers_def]
    simp only [balancedUnicastStreams_def, Finset.sum_const, smul_eq_mul,
      card_cyclePowersetCard hd s.1, hdr]

/-- Genuine `DeliverySchedule` realization of the Phantom scheme combining `S_MC` multicast slots
followed by `S_UC` unicast slots via `Fin.addCases`, all carrying subpacket size `f₀`. -/
noncomputable def phantomSchedule (K t Ωhat βhat S_UC : ℕ) (G : Fin K → ℕ)
    (ucUsers : Fin S_UC → Finset (Fin K)) (ucStreams : Fin S_UC → Fin K → ℕ)
    (f₀ : ℝ) : DeliverySchedule K where
  numTransmissions := minGTransmissionCount K t Ωhat + S_UC
  servedUsers := Fin.addCases (motive := fun _ ↦ Finset (Fin K))
    (phantomMcUsers K t Ωhat) ucUsers
  streamSize := fun _ ↦ f₀
  streamsPerUser := Fin.addCases (motive := fun _ ↦ Fin K → ℕ)
    (fun _ k ↦ phantomStreams βhat (G k)) ucStreams

/-- Total slot count of `phantomSchedule`. -/
@[simp]
theorem phantomSchedule_numTransmissions (K t Ωhat βhat S_UC : ℕ) (G : Fin K → ℕ)
    (ucUsers : Fin S_UC → Finset (Fin K)) (ucStreams : Fin S_UC → Fin K → ℕ) (f₀ : ℝ) :
    (phantomSchedule K t Ωhat βhat S_UC G ucUsers ucStreams f₀).numTransmissions =
      minGTransmissionCount K t Ωhat + S_UC := rfl

/-- Subpacket size in every slot of `phantomSchedule`. -/
@[simp]
theorem phantomSchedule_streamSize (K t Ωhat βhat S_UC : ℕ) (G : Fin K → ℕ)
    (ucUsers : Fin S_UC → Finset (Fin K)) (ucStreams : Fin S_UC → Fin K → ℕ) (f₀ : ℝ)
    (s : Fin (phantomSchedule K t Ωhat βhat S_UC G ucUsers ucStreams f₀).numTransmissions) :
    (phantomSchedule K t Ωhat βhat S_UC G ucUsers ucStreams f₀).streamSize s = f₀ := rfl

/-- Served user set on multicast slot `s_mc` of `phantomSchedule`. -/
@[simp]
theorem phantomSchedule_servedUsers_castAdd (K t Ωhat βhat S_UC : ℕ) (G : Fin K → ℕ)
    (ucUsers : Fin S_UC → Finset (Fin K)) (ucStreams : Fin S_UC → Fin K → ℕ) (f₀ : ℝ)
    (s_mc : Fin (minGTransmissionCount K t Ωhat)) :
    (phantomSchedule K t Ωhat βhat S_UC G ucUsers ucStreams f₀).servedUsers
        (Fin.castAdd S_UC s_mc) =
      phantomMcUsers K t Ωhat s_mc := by
  dsimp only [phantomSchedule]; exact Fin.addCases_left s_mc

/-- Served user set on unicast slot `s_uc` of `phantomSchedule`. -/
@[simp]
theorem phantomSchedule_servedUsers_natAdd (K t Ωhat βhat S_UC : ℕ) (G : Fin K → ℕ)
    (ucUsers : Fin S_UC → Finset (Fin K)) (ucStreams : Fin S_UC → Fin K → ℕ) (f₀ : ℝ)
    (s_uc : Fin S_UC) :
    (phantomSchedule K t Ωhat βhat S_UC G ucUsers ucStreams f₀).servedUsers
        (Fin.natAdd (minGTransmissionCount K t Ωhat) s_uc) =
      ucUsers s_uc := by
  dsimp only [phantomSchedule]; exact Fin.addCases_right s_uc

/-- Per-user stream count on multicast slot `s_mc` of `phantomSchedule`. -/
@[simp]
theorem phantomSchedule_streamsPerUser_castAdd (K t Ωhat βhat S_UC : ℕ) (G : Fin K → ℕ)
    (ucUsers : Fin S_UC → Finset (Fin K)) (ucStreams : Fin S_UC → Fin K → ℕ) (f₀ : ℝ)
    (s_mc : Fin (minGTransmissionCount K t Ωhat)) (k : Fin K) :
    (phantomSchedule K t Ωhat βhat S_UC G ucUsers ucStreams f₀).streamsPerUser
        (Fin.castAdd S_UC s_mc) k =
      phantomStreams βhat (G k) := by
  dsimp only [phantomSchedule]
  exact congrFun (Fin.addCases_left (motive := fun _ ↦ Fin K → ℕ) s_mc) k

/-- Per-user stream count on unicast slot `s_uc` of `phantomSchedule`. -/
@[simp]
theorem phantomSchedule_streamsPerUser_natAdd (K t Ωhat βhat S_UC : ℕ) (G : Fin K → ℕ)
    (ucUsers : Fin S_UC → Finset (Fin K)) (ucStreams : Fin S_UC → Fin K → ℕ) (f₀ : ℝ)
    (s_uc : Fin S_UC) (k : Fin K) :
    (phantomSchedule K t Ωhat βhat S_UC G ucUsers ucStreams f₀).streamsPerUser
        (Fin.natAdd (minGTransmissionCount K t Ωhat) s_uc) k =
      ucStreams s_uc k := by
  dsimp only [phantomSchedule]
  exact congrFun (Fin.addCases_right (motive := fun _ ↦ Fin K → ℕ) s_uc) k

/-- Total parallel streams delivered in multicast slot `s_mc` of `phantomSchedule`. -/
theorem phantomSchedule_totalStreamsAt_castAdd (K t Ωhat βhat S_UC : ℕ) (G : Fin K → ℕ)
    (ucUsers : Fin S_UC → Finset (Fin K)) (ucStreams : Fin S_UC → Fin K → ℕ) (f₀ : ℝ)
    (s_mc : Fin (minGTransmissionCount K t Ωhat)) :
    (phantomSchedule K t Ωhat βhat S_UC G ucUsers ucStreams f₀).totalStreamsAt
        (Fin.castAdd S_UC s_mc) =
      ∑ k ∈ phantomMcUsers K t Ωhat s_mc, phantomStreams βhat (G k) := by
  have h := DeliverySchedule.totalStreamsAt_def
    (phantomSchedule K t Ωhat βhat S_UC G ucUsers ucStreams f₀) (Fin.castAdd S_UC s_mc)
  rw [h, phantomSchedule_servedUsers_castAdd]
  exact Finset.sum_congr rfl fun k _ ↦
    phantomSchedule_streamsPerUser_castAdd K t Ωhat βhat S_UC G ucUsers ucStreams f₀ s_mc k

/-- Total parallel streams delivered in unicast slot `s_uc` of `phantomSchedule`. -/
theorem phantomSchedule_totalStreamsAt_natAdd (K t Ωhat βhat S_UC : ℕ) (G : Fin K → ℕ)
    (ucUsers : Fin S_UC → Finset (Fin K)) (ucStreams : Fin S_UC → Fin K → ℕ) (f₀ : ℝ)
    (s_uc : Fin S_UC) :
    (phantomSchedule K t Ωhat βhat S_UC G ucUsers ucStreams f₀).totalStreamsAt
        (Fin.natAdd (minGTransmissionCount K t Ωhat) s_uc) =
      ∑ k ∈ ucUsers s_uc, ucStreams s_uc k := by
  have h := DeliverySchedule.totalStreamsAt_def
    (phantomSchedule K t Ωhat βhat S_UC G ucUsers ucStreams f₀)
    (Fin.natAdd (minGTransmissionCount K t Ωhat) s_uc)
  rw [h, phantomSchedule_servedUsers_natAdd]
  exact Finset.sum_congr rfl fun k _ ↦
    phantomSchedule_streamsPerUser_natAdd K t Ωhat βhat S_UC G ucUsers ucStreams f₀ s_uc k

/-- Exact Phantom multicast double-counting identity:
`∑ s_mc, totalStreamsAt (castAdd S_UC s_mc)` equals
`binom(K - 1, Ωhat - 1) * binom(Ωhat - 1, t) * ∑ k, β_k`. -/
theorem phantomSchedule_mc_sum_totalStreams (K t Ωhat βhat S_UC : ℕ) (G : Fin K → ℕ)
    (ucUsers : Fin S_UC → Finset (Fin K)) (ucStreams : Fin S_UC → Fin K → ℕ) (f₀ : ℝ)
    (hΩ : 1 ≤ Ωhat) :
    ∑ s_mc : Fin (minGTransmissionCount K t Ωhat),
        (phantomSchedule K t Ωhat βhat S_UC G ucUsers ucStreams f₀).totalStreamsAt
          (Fin.castAdd S_UC s_mc) =
      Nat.choose (K - 1) (Ωhat - 1) * Nat.choose (Ωhat - 1) t *
        ∑ k : Fin K, phantomStreams βhat (G k) := by
  have hterm : ∀ s_mc : Fin (minGTransmissionCount K t Ωhat),
      (phantomSchedule K t Ωhat βhat S_UC G ucUsers ucStreams f₀).totalStreamsAt
          (Fin.castAdd S_UC s_mc) =
        ∑ k ∈ phantomMcUsers K t Ωhat s_mc, phantomStreams βhat (G k) :=
    phantomSchedule_totalStreamsAt_castAdd K t Ωhat βhat S_UC G ucUsers ucStreams f₀
  rw [Finset.sum_congr rfl fun s_mc _ ↦ hterm s_mc]
  rw [sum_phantomMcUsers K t Ωhat (fun S ↦ ∑ k ∈ S, phantomStreams βhat (G k))]
  rw [sum_powersetCard_sum hΩ (fun k ↦ phantomStreams βhat (G k))]
  ring

/-- Partition identity for multicast stream counts: when `U : Fin J → Finset (Fin K)` partitions
`Fin K` with `(U j).card = Kg j` and `G k = Gg j` on `U j`, `∑ k, β_k = ∑ j, β_{(j)} * Kg j`. -/
theorem sum_phantomStreams_partition {K J : ℕ} (βhat : ℕ) (G : Fin K → ℕ)
    (U : Fin J → Finset (Fin K)) (Gg Kg : Fin J → ℕ)
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (U j₁) (U j₂))
    (hcov : (Finset.univ : Finset (Fin J)).biUnion U = Finset.univ)
    (hcard : ∀ j, (U j).card = Kg j) (hG : ∀ j, ∀ k ∈ U j, G k = Gg j) :
    ∑ k : Fin K, phantomStreams βhat (G k) = ∑ j : Fin J, phantomStreams βhat (Gg j) * Kg j := by
  have huniv : (∑ k : Fin K, phantomStreams βhat (G k)) =
      ∑ k ∈ (Finset.univ : Finset (Fin J)).biUnion U, phantomStreams βhat (G k) := by rw [hcov]
  rw [huniv, Finset.sum_biUnion (hdisj.set_pairwise _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [hG j k hk], Finset.sum_const, smul_eq_mul,
    hcard j, mul_comm]

/-- Total multicast streams of `phantomSchedule` match `phantomMcPackets K t Ωhat Kg βg`. -/
theorem phantomSchedule_mc_totalStreams_eq (K t Ωhat βhat S_UC : ℕ) {J : ℕ}
    (G : Fin K → ℕ) (U : Fin J → Finset (Fin K)) (Gg Kg : Fin J → ℕ)
    (ucUsers : Fin S_UC → Finset (Fin K)) (ucStreams : Fin S_UC → Fin K → ℕ) (f₀ : ℝ)
    (hΩ : 1 ≤ Ωhat)
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (U j₁) (U j₂))
    (hcov : (Finset.univ : Finset (Fin J)).biUnion U = Finset.univ)
    (hcard : ∀ j, (U j).card = Kg j) (hG : ∀ j, ∀ k ∈ U j, G k = Gg j) :
    ∑ s_mc : Fin (minGTransmissionCount K t Ωhat),
        (phantomSchedule K t Ωhat βhat S_UC G ucUsers ucStreams f₀).totalStreamsAt
          (Fin.castAdd S_UC s_mc) =
      phantomMcPackets K t Ωhat Kg (fun j ↦ phantomStreams βhat (Gg j)) := by
  rw [phantomSchedule_mc_sum_totalStreams K t Ωhat βhat S_UC G ucUsers ucStreams f₀ hΩ,
    sum_phantomStreams_partition βhat G U Gg Kg hdisj hcov hcard hG, phantomMcPackets_def]

/-- Total unicast streams of `phantomSchedule` equal `S_UC * L`. -/
theorem phantomSchedule_uc_totalStreams_eq (K t Ωhat βhat S_UC L : ℕ) (G : Fin K → ℕ)
    (ucUsers : Fin S_UC → Finset (Fin K)) (ucStreams : Fin S_UC → Fin K → ℕ) (f₀ : ℝ)
    (hUC : ∀ s_uc, ∑ k ∈ ucUsers s_uc, ucStreams s_uc k = L) :
    ∑ s_uc : Fin S_UC,
        (phantomSchedule K t Ωhat βhat S_UC G ucUsers ucStreams f₀).totalStreamsAt
          (Fin.natAdd (minGTransmissionCount K t Ωhat) s_uc) =
      S_UC * L := by
  have hterm : ∀ s_uc : Fin S_UC,
      (phantomSchedule K t Ωhat βhat S_UC G ucUsers ucStreams f₀).totalStreamsAt
          (Fin.natAdd (minGTransmissionCount K t Ωhat) s_uc) = L := fun s_uc ↦ by
    rw [phantomSchedule_totalStreamsAt_natAdd, hUC s_uc]
  rw [Finset.sum_congr rfl fun s_uc _ ↦ hterm s_uc, Finset.sum_const, Finset.card_fin,
    smul_eq_mul]

/-- Total streams delivered across both phases of `phantomSchedule` equal `Z_MC + Z_UC`. -/
theorem phantomSchedule_totalStreams_eq (K L t Ωhat βhat Ghat S_UC : ℕ) {J : ℕ}
    (G : Fin K → ℕ) (U : Fin J → Finset (Fin K)) (Gg Kg : Fin J → ℕ)
    (ucUsers : Fin S_UC → Finset (Fin K)) (ucStreams : Fin S_UC → Fin K → ℕ) (f₀ : ℝ)
    (hΩ : 1 ≤ Ωhat)
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (U j₁) (U j₂))
    (hcov : (Finset.univ : Finset (Fin J)).biUnion U = Finset.univ)
    (hcard : ∀ j, (U j).card = Kg j) (hG : ∀ j, ∀ k ∈ U j, G k = Gg j)
    (hUC : ∀ s_uc, ∑ k ∈ ucUsers s_uc, ucStreams s_uc k = L)
    (hSUC : S_UC * L =
      phantomUcPackets K t Ωhat βhat Ghat Gg Kg (fun j ↦ phantomStreams βhat (Gg j))) :
    let βg : Fin J → ℕ := fun j ↦ phantomStreams βhat (Gg j)
    let sched := phantomSchedule K t Ωhat βhat S_UC G ucUsers ucStreams f₀
    (∑ s : Fin sched.numTransmissions, (sched.totalStreamsAt s : ℝ)) =
      (phantomMcPackets K t Ωhat Kg βg : ℝ) +
        (phantomUcPackets K t Ωhat βhat Ghat Gg Kg βg : ℝ) := by
  intro βg sched
  have hsum_nat :
      (∑ s : Fin sched.numTransmissions, sched.totalStreamsAt s) =
        phantomMcPackets K t Ωhat Kg βg + phantomUcPackets K t Ωhat βhat Ghat Gg Kg βg := by
    let e : Fin sched.numTransmissions ≃ Fin (minGTransmissionCount K t Ωhat + S_UC) :=
      finCongr (phantomSchedule_numTransmissions K t Ωhat βhat S_UC G ucUsers ucStreams f₀)
    rw [Fintype.sum_equiv e _ (fun s ↦ sched.totalStreamsAt (e.symm s)) (fun _ ↦ by simp)]
    rw [Fin.sum_univ_add]
    have hL : ∀ s_mc, e.symm (Fin.castAdd S_UC s_mc) = Fin.castAdd S_UC s_mc := fun _ ↦ rfl
    have hR : ∀ s_uc, e.symm (Fin.natAdd (minGTransmissionCount K t Ωhat) s_uc) =
        Fin.natAdd (minGTransmissionCount K t Ωhat) s_uc := fun _ ↦ rfl
    simp only [hL, hR]
    dsimp only [sched]
    rw [phantomSchedule_mc_totalStreams_eq K t Ωhat βhat S_UC G U Gg Kg ucUsers ucStreams f₀ hΩ
      hdisj hcov hcard hG]
    rw [phantomSchedule_uc_totalStreams_eq K t Ωhat βhat S_UC L G ucUsers ucStreams f₀ hUC, hSUC]
  exact_mod_cast hsum_nat

/-- Exact bit conservation for `phantomSchedule`: `K * F * (1 - γ) = ∑ s, f₀ * totalStreamsAt s`.
-/
theorem phantomSchedule_bit_conservation (net : AsymMimoNetwork)
    (L t Ωhat βhat Ghat S_UC : ℕ) {J : ℕ}
    (U : Fin J → Finset (Fin net.numUsers)) (Gg Kg : Fin J → ℕ)
    (ucUsers : Fin S_UC → Finset (Fin net.numUsers))
    (ucStreams : Fin S_UC → Fin net.numUsers → ℕ)
    (hN : 0 < net.numFiles) (ht : net.numUsers * net.cacheFiles = t * net.numFiles)
    (htΩ : t + 1 ≤ Ωhat) (hΩK : Ωhat ≤ net.numUsers) (hβ1 : 1 ≤ βhat) (hβG : βhat ≤ Ghat)
    (hK : net.numUsers = ∑ j : Fin J, Kg j)
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (U j₁) (U j₂))
    (hcov : (Finset.univ : Finset (Fin J)).biUnion U = Finset.univ)
    (hcard : ∀ j, (U j).card = Kg j) (hG : ∀ j, ∀ k ∈ U j, net.numRxAntennas k = Gg j)
    (hUC : ∀ s_uc, ∑ k ∈ ucUsers s_uc, ucStreams s_uc k = L)
    (hSUC : S_UC * L =
      phantomUcPackets net.numUsers t Ωhat βhat Ghat Gg Kg (fun j ↦ phantomStreams βhat (Gg j))) :
    let f₀ : ℝ := minGSubpacketSize net.fileSize net.numUsers t Ωhat βhat
    let sched := phantomSchedule net.numUsers t Ωhat βhat S_UC net.numRxAntennas
      ucUsers ucStreams f₀
    (net.numUsers : ℝ) * net.fileSize * net.missingFraction =
      ∑ s : Fin sched.numTransmissions, sched.streamSize s * (sched.totalStreamsAt s : ℝ) := by
  intro f₀ sched
  have hΩ1 : 1 ≤ Ωhat := Nat.le_trans (Nat.le_add_left 1 t) htΩ
  have htot := phantomSchedule_totalStreams_eq net.numUsers L t Ωhat βhat Ghat S_UC
    net.numRxAntennas U Gg Kg ucUsers ucStreams f₀ hΩ1 hdisj hcov hcard hG hUC hSUC
  have hcons_nat := phantomMcPackets_add_phantomUcPackets net.numUsers t Ωhat βhat Ghat Gg Kg hK hβG
  have htot' :
      (∑ s : Fin sched.numTransmissions, (sched.totalStreamsAt s : ℝ)) =
        (phantomTotalMissing net.numUsers t Ωhat βhat : ℝ) := by
    rw [htot, ← Nat.cast_add, hcons_nat]
  have hrhs :
      (∑ s : Fin sched.numTransmissions, sched.streamSize s * (sched.totalStreamsAt s : ℝ)) =
        f₀ * (phantomTotalMissing net.numUsers t Ωhat βhat : ℝ) := by
    have hs' : ∀ s : Fin sched.numTransmissions, sched.streamSize s = f₀ :=
      fun s ↦ phantomSchedule_streamSize _ _ _ _ _ _ _ _ _ s
    rw [Finset.sum_congr rfl fun s _ ↦ by rw [hs' s], ← Finset.mul_sum, htot']
  have hbin := real_coded_caching_binomial_identity net t Ωhat hN ht htΩ hΩK
  have hden_pos :
      0 < minGSubfileCount net.numUsers t * minGSubpacketFactor net.numUsers t Ωhat βhat := by
    rw [minGSubfileCount_def, minGSubpacketFactor_def, ← mul_assoc]
    exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))) hβ1
  have hden_ne :
      ((minGSubfileCount net.numUsers t *
        minGSubpacketFactor net.numUsers t Ωhat βhat : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hden_pos)
  have hnum_eq :
      (phantomTotalMissing net.numUsers t Ωhat βhat : ℝ) =
        (net.numUsers : ℝ) * net.missingFraction *
          ((minGSubfileCount net.numUsers t *
            minGSubpacketFactor net.numUsers t Ωhat βhat : ℕ) : ℝ) := by
    calc
      (phantomTotalMissing net.numUsers t Ωhat βhat : ℝ)
          = ((net.numUsers * Nat.choose (net.numUsers - 1) (Ωhat - 1) *
              Nat.choose (Ωhat - 1) t : ℕ) : ℝ) * (βhat : ℝ) := by
            rw [phantomTotalMissing_def, Nat.cast_mul]
      _ = (net.numUsers : ℝ) * net.missingFraction *
            ((Nat.choose net.numUsers t *
              Nat.choose (net.numUsers - t - 1) (Ωhat - t - 1) : ℕ) : ℝ) * (βhat : ℝ) := by
            rw [hbin]
      _ = (net.numUsers : ℝ) * net.missingFraction *
            ((minGSubfileCount net.numUsers t *
              minGSubpacketFactor net.numUsers t Ωhat βhat : ℕ) : ℝ) := by
            rw [minGSubfileCount_def, minGSubpacketFactor_def]; simp only [Nat.cast_mul]; ring
  rw [hrhs, hnum_eq]
  dsimp only [f₀]
  rw [minGSubpacketSize_def]
  field_simp

/-- Achievable DoF of `phantomSchedule` equals `phantomDoF`. -/
theorem phantomSchedule_dof (K L t Ωhat βhat Ghat S_UC : ℕ) {J : ℕ}
    (G : Fin K → ℕ) (U : Fin J → Finset (Fin K)) (Gg Kg : Fin J → ℕ)
    (ucUsers : Fin S_UC → Finset (Fin K)) (ucStreams : Fin S_UC → Fin K → ℕ) (f₀ : ℝ)
    (hf₀ : f₀ ≠ 0) (hL : 0 < L) (htΩ : t + 1 ≤ Ωhat) (hΩK : Ωhat ≤ K) (hβG : βhat ≤ Ghat)
    (hK : K = ∑ j : Fin J, Kg j)
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (U j₁) (U j₂))
    (hcov : (Finset.univ : Finset (Fin J)).biUnion U = Finset.univ)
    (hcard : ∀ j, (U j).card = Kg j) (hG : ∀ j, ∀ k ∈ U j, G k = Gg j)
    (hUC : ∀ s_uc, ∑ k ∈ ucUsers s_uc, ucStreams s_uc k = L)
    (hSUC : S_UC * L =
      phantomUcPackets K t Ωhat βhat Ghat Gg Kg (fun j ↦ phantomStreams βhat (Gg j))) :
    let βg : Fin J → ℕ := fun j ↦ phantomStreams βhat (Gg j)
    (phantomSchedule K t Ωhat βhat S_UC G ucUsers ucStreams f₀).dofOfRate =
      phantomDoF K L Ωhat βhat Ghat Gg Kg βg := by
  intro βg
  have hΩ1 : 1 ≤ Ωhat := Nat.le_trans (Nat.le_add_left 1 t) htΩ
  have hSMC_pos : 0 < minGTransmissionCount K t Ωhat := by
    rw [minGTransmissionCount_def]
    exact Nat.mul_pos (Nat.choose_pos hΩK) (Nat.choose_pos (by omega))
  let sched := phantomSchedule K t Ωhat βhat S_UC G ucUsers ucStreams f₀
  have hlem := phantom_dof_lemma sched (minGTransmissionCount K t Ωhat) S_UC f₀ hf₀
    (Nat.add_pos_left hSMC_pos S_UC)
    (phantomSchedule_numTransmissions K t Ωhat βhat S_UC G ucUsers ucStreams f₀)
    (phantomSchedule_streamSize K t Ωhat βhat S_UC G ucUsers ucStreams f₀)
    (phantomMcPackets K t Ωhat Kg βg) (phantomUcPackets K t Ωhat βhat Ghat Gg Kg βg)
    (phantomSchedule_totalStreams_eq K L t Ωhat βhat Ghat S_UC G U Gg Kg ucUsers ucStreams f₀
      hΩ1 hdisj hcov hcard hG hUC hSUC)
  rw [hlem]
  exact phantom_dof_theorem_nat_slots K L t Ωhat βhat Ghat S_UC Gg Kg hK hL htΩ hΩK hβG hSUC

/-- High-SNR DoF convergence for `phantomSchedule`:
`lim_{SNR → ∞} sumRate / log SNR = phantomDoF`. -/
theorem phantomSchedule_tendsto_sumRate_div_log_snr (net : AsymMimoNetwork)
    (L t Ωhat βhat Ghat S_UC : ℕ) {J : ℕ}
    (U : Fin J → Finset (Fin net.numUsers)) (Gg Kg : Fin J → ℕ)
    (ucUsers : Fin S_UC → Finset (Fin net.numUsers))
    (ucStreams : Fin S_UC → Fin net.numUsers → ℕ)
    (hN : 0 < net.numFiles) (hF : net.fileSize ≠ 0) (hL : 0 < L)
    (ht : net.numUsers * net.cacheFiles = t * net.numFiles)
    (htΩ : t + 1 ≤ Ωhat) (hΩK : Ωhat ≤ net.numUsers) (hβ1 : 1 ≤ βhat) (hβG : βhat ≤ Ghat)
    (hG_pos : ∀ k, 0 < net.numRxAntennas k) (hK : net.numUsers = ∑ j : Fin J, Kg j)
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (U j₁) (U j₂))
    (hcov : (Finset.univ : Finset (Fin J)).biUnion U = Finset.univ)
    (hcard : ∀ j, (U j).card = Kg j) (hG : ∀ j, ∀ k ∈ U j, net.numRxAntennas k = Gg j)
    (hUC : ∀ s_uc, ∑ k ∈ ucUsers s_uc, ucStreams s_uc k = L)
    (hSUC : S_UC * L =
      phantomUcPackets net.numUsers t Ωhat βhat Ghat Gg Kg (fun j ↦ phantomStreams βhat (Gg j)))
    (rate : ℝ → Fin (minGTransmissionCount net.numUsers t Ωhat + S_UC) →
      Fin net.numUsers → ℕ → ℝ)
    (hrate : ∀ s, ∀ k ∈ (phantomSchedule net.numUsers t Ωhat βhat S_UC net.numRxAntennas
        ucUsers ucStreams (minGSubpacketSize net.fileSize net.numUsers t Ωhat βhat)).servedUsers s,
      ∀ l < (phantomSchedule net.numUsers t Ωhat βhat S_UC net.numRxAntennas
        ucUsers ucStreams
        (minGSubpacketSize net.fileSize net.numUsers t Ωhat βhat)).streamsPerUser s k,
        Tendsto (fun snr ↦ rate snr s k l / Real.log snr) atTop (𝓝 1)) :
    let f₀ : ℝ := minGSubpacketSize net.fileSize net.numUsers t Ωhat βhat
    let sched := phantomSchedule net.numUsers t Ωhat βhat S_UC net.numRxAntennas
      ucUsers ucStreams f₀
    let βg : Fin J → ℕ := fun j ↦ phantomStreams βhat (Gg j)
    Tendsto (fun snr ↦ sched.sumRate net (rate snr) / Real.log snr)
      atTop (𝓝 (phantomDoF net.numUsers L Ωhat βhat Ghat Gg Kg βg)) := by
  intro f₀ sched βg
  have hf₀ : f₀ ≠ 0 := minGSubpacketSize_ne_zero hF htΩ hΩK hβ1
  have hS : 0 < sched.numTransmissions := by
    dsimp only [sched]; rw [phantomSchedule_numTransmissions]
    exact Nat.add_pos_left (minGSchedule_numTransmissions_pos htΩ hΩK) S_UC
  have hstreams : ∀ s : Fin sched.numTransmissions, 0 < sched.totalStreamsAt s := by
    intro s
    obtain ⟨s_mc | s_uc, rfl⟩ := finSumFinEquiv.surjective s
    · rw [finSumFinEquiv_apply_left]; dsimp only [sched]
      rw [phantomSchedule_totalStreamsAt_castAdd]
      have hne : (phantomMcUsers net.numUsers t Ωhat s_mc).Nonempty := by
        rw [← Finset.card_pos, card_phantomMcUsers]; omega
      obtain ⟨k₀, hk₀⟩ := hne
      have hk₀_pos : 0 < phantomStreams βhat (net.numRxAntennas k₀) := by
        rw [phantomStreams_def]; exact lt_min (hG_pos k₀) hβ1
      exact lt_of_lt_of_le hk₀_pos (Finset.single_le_sum
        (f := fun k ↦ phantomStreams βhat (net.numRxAntennas k)) (fun _ _ ↦ Nat.zero_le _) hk₀)
    · rw [finSumFinEquiv_apply_right]; dsimp only [sched]
      rw [phantomSchedule_totalStreamsAt_natAdd, hUC s_uc]; exact hL
  have htotal : sched.totalStreamSize ≠ 0 := by
    rw [DeliverySchedule.totalStreamSize_def]
    have hsum : (∑ s : Fin sched.numTransmissions, sched.streamSize s) =
        (sched.numTransmissions : ℝ) * f₀ := by
      have hs' : ∀ s : Fin sched.numTransmissions, sched.streamSize s = f₀ :=
        fun s ↦ phantomSchedule_streamSize _ _ _ _ _ _ _ _ _ s
      rw [Finset.sum_congr rfl fun s _ ↦ hs' s, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hsum]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hS)) hf₀
  have hlim := tendsto_sumRate_div_log_snr net sched rate hstreams htotal hrate
  have hcons := phantomSchedule_bit_conservation net L t Ωhat βhat Ghat S_UC U Gg Kg ucUsers
    ucStreams hN ht htΩ hΩK hβ1 hβG hK hdisj hcov hcard hG hUC hSUC
  have hdof_eq :
      (net.numUsers : ℝ) * net.fileSize * net.missingFraction / sched.totalStreamSize =
        phantomDoF net.numUsers L Ωhat βhat Ghat Gg Kg βg := by
    rw [dof_eq_weighted_streams net sched hcons]
    exact phantomSchedule_dof net.numUsers L t Ωhat βhat Ghat S_UC net.numRxAntennas U Gg Kg
      ucUsers ucStreams f₀ hf₀ hL htΩ hΩK hβG hK hdisj hcov hcard hG hUC hSUC
  rwa [hdof_eq] at hlim

end

end Papers.arxiv_2501_10854
