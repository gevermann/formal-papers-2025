module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Mobini, Ahmet Hasim Gokceoglu, Li
   Wang, Gunnar Peters, Hyundong Shin, Hien Quoc Ngo, "Cluster-wise processing in
   fronthaul-aware cell-free massive MIMO systems", arXiv:2510.16432 (v1),
   https://arxiv.org/abs/2510.16432v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Partition.Finpartition

/-!
# Shared Architecture, Channel, Signal, and Fronthaul Definitions

Core mathematical definitions and equational API lemmas for the cluster-wise cell-free massive
MIMO system model of Zahra Mobini, Ahmet Hasim Gokceoglu, Li Wang, Gunnar Peters, Hyundong Shin,
and Hien Quoc Ngo, "Cluster-wise processing in fronthaul-aware cell-free massive MIMO systems",
`arXiv:2510.16432v1`.

## Main declarations

* `Papers.arxiv_2510_16432.ClusterPartition`: Disjoint partition of `M` access points into
  `S` processing clusters together with user-to-cluster assignment `Fin K → Fin S`, plus
  `usersIn`, `usersOut`, `apsOut`, `apCluster`, and `toFinpartition`.
* `Papers.arxiv_2510_16432.centralizedPartition` / `distributedPartition` /
  `multiApClusterPartition`: Centralized (`S = 1`), distributed (`S = M`), and non-degenerate
  multi-AP (`M = 4, K = 4, S = 2`) cluster partitions.
* `Papers.arxiv_2510_16432.channelVec`, `pilotObservation`, `mmseGain`, `mmseEstVariance`,
  `mmseChannelEst`: Channel model and uplink linear MMSE estimation operators.
* `Papers.arxiv_2510_16432.IsBinaryAssociation`, `IsClusterConsistent`, `apTransmitSignal`,
  `apTransmitPower`, `receivedSignal`, `desiredSignalTerm`, `intraClusterInterfTerm`,
  `interClusterInterfTerm`: Downlink payload signal and received-signal decomposition terms.
* `Papers.arxiv_2510_16432.fronthaulData`, `fronthaulPrecoding`, `fronthaulAlpha1`,
  `fronthaulAlpha2`, `fronthaulKMax`, `modulationRateUpperBound`: Per-AP eCPRI fronthaul
  capacity and modulation-constrained rate definitions.

## Source correspondence

* Section II (`Final_Submission.tex` lines 323–470): `ClusterPartition`, `centralizedPartition`,
  `distributedPartition`, `multiApClusterPartition`, `channelVec`, `pilotObservation`, `mmseGain`,
  `mmseEstVariance`, `mmseChannelEst`, `IsBinaryAssociation`, `IsClusterConsistent`,
  `apTransmitSignal`, `apTransmitPower`, `receivedSignal`, `fronthaulData`, `fronthaulPrecoding`,
  `fronthaulAlpha1`, `fronthaulAlpha2`, `fronthaulKMax`, `modulationRateUpperBound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_16432

open Complex
open scoped BigOperators InnerProductSpace

/-! ### Cluster-wise network architecture -/

/-- A cluster-wise cell-free massive MIMO partition of `M` access points into `S` pairwise
disjoint processing clusters, paired with an assignment of each of the `K` users to a single
serving processing cluster. -/
@[ext]
structure ClusterPartition (M K S : ℕ) where
  /-- Processing cluster `\mathcal{C}_s \subseteq \mathcal{M}` for cluster index `s`. -/
  cluster : Fin S → Finset (Fin M)
  /-- Distinct processing clusters are disjoint. -/
  pairwise_disjoint : Pairwise fun s₁ s₂ ↦ Disjoint (cluster s₁) (cluster s₂)
  /-- Every access point belongs to some processing cluster. -/
  cover : Finset.univ.biUnion cluster = Finset.univ
  /-- Serving processing cluster index assigned to each user `k`. -/
  userCluster : Fin K → Fin S

section ArchitectureAPI

variable {M K S : ℕ} (P : ClusterPartition M K S)

/-- Users `\mathcal{U}_s` assigned to processing cluster `s`. -/
def ClusterPartition.usersIn (s : Fin S) : Finset (Fin K) :=
  Finset.univ.filter fun k ↦ P.userCluster k = s

theorem ClusterPartition.usersIn_def (s : Fin S) :
    P.usersIn s = Finset.univ.filter fun k ↦ P.userCluster k = s := by
  rw [ClusterPartition.usersIn]

@[simp]
theorem ClusterPartition.mem_usersIn_iff (s : Fin S) (k : Fin K) :
    k ∈ P.usersIn s ↔ P.userCluster k = s := by
  simp [ClusterPartition.usersIn_def]

/-- Users `\mathcal{U}_{-s} = \mathcal{K} \setminus \mathcal{U}_s` not assigned to cluster `s`. -/
def ClusterPartition.usersOut (s : Fin S) : Finset (Fin K) :=
  Finset.univ \ P.usersIn s

theorem ClusterPartition.usersOut_def (s : Fin S) :
    P.usersOut s = Finset.univ \ P.usersIn s := by
  rw [ClusterPartition.usersOut]

@[simp]
theorem ClusterPartition.mem_usersOut_iff (s : Fin S) (k : Fin K) :
    k ∈ P.usersOut s ↔ P.userCluster k ≠ s := by
  simp [ClusterPartition.usersOut_def]

/-- Access points `\mathcal{C}_{-s} = \mathcal{M} \setminus \mathcal{C}_s` outside cluster `s`. -/
def ClusterPartition.apsOut (s : Fin S) : Finset (Fin M) :=
  Finset.univ \ P.cluster s

theorem ClusterPartition.apsOut_def (s : Fin S) :
    P.apsOut s = Finset.univ \ P.cluster s := by
  rw [ClusterPartition.apsOut]

@[simp]
theorem ClusterPartition.mem_apsOut_iff (s : Fin S) (m : Fin M) :
    m ∈ P.apsOut s ↔ m ∉ P.cluster s := by
  simp [ClusterPartition.apsOut_def]

/-- Every access point `m` belongs to a unique processing cluster `s`. -/
theorem ClusterPartition.existsUnique_cluster (m : Fin M) :
    ∃! s : Fin S, m ∈ P.cluster s := by
  have hm : m ∈ Finset.univ.biUnion P.cluster := by
    rw [P.cover]
    exact Finset.mem_univ m
  rcases Finset.mem_biUnion.mp hm with ⟨s, _, hms⟩
  refine ⟨s, hms, fun s' hms' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (P.pairwise_disjoint hne) hms' hms

/-- Processing cluster index containing access point `m`. -/
noncomputable def ClusterPartition.apCluster (m : Fin M) : Fin S :=
  (P.existsUnique_cluster m).choose

theorem ClusterPartition.mem_cluster_apCluster (m : Fin M) :
    m ∈ P.cluster (P.apCluster m) := by
  rw [ClusterPartition.apCluster]
  exact (P.existsUnique_cluster m).choose_spec.1

theorem ClusterPartition.apCluster_eq_iff (m : Fin M) (s : Fin S) :
    P.apCluster m = s ↔ m ∈ P.cluster s := by
  constructor
  · rintro rfl
    exact P.mem_cluster_apCluster m
  · intro hms
    rw [ClusterPartition.apCluster]
    exact ((P.existsUnique_cluster m).choose_spec.2 s hms).symm

/-- The nonempty parts of a `ClusterPartition` form a canonical `Finpartition` of `Finset.univ`. -/
noncomputable def ClusterPartition.toFinpartition :
    Finpartition (Finset.univ : Finset (Fin M)) where
  parts := (Finset.univ.image P.cluster).erase ∅
  supIndep := by
    classical
    intro A hA B hB hAB
    rw [Finset.mem_erase, Finset.mem_image] at hB
    rcases hB with ⟨_, s, _, rfl⟩
    simp only [Finset.sup_eq_biUnion, Finset.disjoint_biUnion_right, id_eq]
    intro C hC
    have hCA : C ∈ (Finset.univ.image P.cluster).erase ∅ := hA hC
    rw [Finset.mem_erase, Finset.mem_image] at hCA
    rcases hCA with ⟨_, t, _, rfl⟩
    have hst : s ≠ t := by
      intro hEq
      subst hEq
      exact hAB hC
    exact P.pairwise_disjoint hst
  sup_parts := by
    classical
    ext m
    simp only [Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · intro _
      trivial
    · intro _
      rcases P.existsUnique_cluster m with ⟨s, hms, _⟩
      exact ⟨P.cluster s, ⟨Finset.nonempty_iff_ne_empty.mp ⟨m, hms⟩, s, rfl⟩, hms⟩
  bot_notMem := by
    classical
    exact Finset.notMem_erase ∅ _

/-- Disjoint union decomposition `\mathcal{M} = \mathcal{C}_s \cup \mathcal{C}_{-s}`. -/
theorem ClusterPartition.cluster_disjUnion_apsOut (s : Fin S) :
    P.cluster s ∪ P.apsOut s = Finset.univ ∧ Disjoint (P.cluster s) (P.apsOut s) := by
  refine ⟨?_, ?_⟩
  · ext m
    by_cases hm : m ∈ P.cluster s <;> simp [ClusterPartition.apsOut_def]
  · rw [ClusterPartition.apsOut_def]
    exact Finset.disjoint_sdiff

/-- Disjoint union decomposition `\mathcal{K} = \mathcal{U}_s \cup \mathcal{U}_{-s}`. -/
theorem ClusterPartition.usersIn_disjUnion_usersOut (s : Fin S) :
    P.usersIn s ∪ P.usersOut s = Finset.univ ∧ Disjoint (P.usersIn s) (P.usersOut s) := by
  refine ⟨?_, ?_⟩
  · ext k
    by_cases hk : P.userCluster k = s <;> simp [ClusterPartition.usersOut_def]
  · rw [ClusterPartition.usersOut_def]
    exact Finset.disjoint_sdiff

end ArchitectureAPI

/-- Fully centralized network-wide architecture (`S = 1`) in which a single processing cluster
contains all `M` access points and serves all `K` users. -/
def centralizedPartition (M K : ℕ) : ClusterPartition M K 1 where
  cluster _ := Finset.univ
  pairwise_disjoint i j hij := (hij (Subsingleton.elim i j)).elim
  cover := by simp
  userCluster _ := 0

@[simp]
theorem centralizedPartition_cluster (M K : ℕ) (s : Fin 1) :
    (centralizedPartition M K).cluster s = Finset.univ := by
  rw [centralizedPartition]

@[simp]
theorem centralizedPartition_userCluster (M K : ℕ) (k : Fin K) :
    (centralizedPartition M K).userCluster k = 0 := by
  rw [centralizedPartition]

/-- Fully distributed architecture (`S = M`) in which each access point forms its own singleton
processing cluster. -/
def distributedPartition (M K : ℕ) (assign : Fin K → Fin M) : ClusterPartition M K M where
  cluster m := {m}
  pairwise_disjoint m₁ m₂ hne := Finset.disjoint_singleton.mpr hne
  cover := by
    ext m
    simp
  userCluster := assign

@[simp]
theorem distributedPartition_cluster (M K : ℕ) (assign : Fin K → Fin M) (m : Fin M) :
    (distributedPartition M K assign).cluster m = {m} := by
  rw [distributedPartition]

/-- Non-degenerate multi-AP two-cluster architecture (`M = 4`, `K = 4`, `S = 2`) where each
processing cluster contains two access points coherently serving multiple users. -/
def multiApClusterPartition : ClusterPartition 4 4 2 where
  cluster s := if s = 0 then {0, 1} else {2, 3}
  pairwise_disjoint s₁ s₂ hne := by
    fin_cases s₁ <;> fin_cases s₂ <;> simp_all
  cover := by
    ext m
    fin_cases m <;> simp [Fin.exists_fin_two]
  userCluster k := if k.val < 2 then 0 else 1

@[simp]
theorem multiApClusterPartition_cluster_zero :
    multiApClusterPartition.cluster 0 = {0, 1} := by
  rw [multiApClusterPartition]
  simp

@[simp]
theorem multiApClusterPartition_cluster_one :
    multiApClusterPartition.cluster 1 = {2, 3} := by
  rw [multiApClusterPartition]
  simp

@[simp]
theorem multiApClusterPartition_userCluster (k : Fin 4) :
    multiApClusterPartition.userCluster k = if k.val < 2 then 0 else 1 := by
  rw [multiApClusterPartition]

/-! ### Channel model, orthogonal pilots & linear MMSE channel estimation -/

/-- Complex downlink/uplink fading channel vector
`\mathbf{g}_{mk} = \sqrt{\beta_{mk}} \mathbf{h}_{mk}` in `\mathbb{C}^L`. -/
noncomputable def channelVec {L : ℕ} (β : ℝ) (h : EuclideanSpace ℂ (Fin L)) :
    EuclideanSpace ℂ (Fin L) :=
  (Real.sqrt β : ℂ) • h

theorem channelVec_def {L : ℕ} (β : ℝ) (h : EuclideanSpace ℂ (Fin L)) :
    channelVec β h = (Real.sqrt β : ℂ) • h := by
  rw [channelVec]

@[simp]
theorem channelVec_apply {L : ℕ} (β : ℝ) (h : EuclideanSpace ℂ (Fin L)) (ℓ : Fin L) :
    channelVec β h ℓ = (Real.sqrt β : ℂ) * h ℓ := by
  rw [channelVec_def]
  rfl

/-- De-spread uplink pilot observation `\mathbf{y}_{p,mk} = \sqrt{\tau_{\mathrm{u}}
\varrho_{\mathrm{u}}} \mathbf{g}_{mk} + \mathbf{w}_{mk}`. -/
noncomputable def pilotObservation {L : ℕ} (τu Pu : ℝ)
    (g w : EuclideanSpace ℂ (Fin L)) : EuclideanSpace ℂ (Fin L) :=
  (Real.sqrt (τu * Pu) : ℂ) • g + w

theorem pilotObservation_def {L : ℕ} (τu Pu : ℝ)
    (g w : EuclideanSpace ℂ (Fin L)) :
    pilotObservation τu Pu g w = (Real.sqrt (τu * Pu) : ℂ) • g + w := by
  rw [pilotObservation]

@[simp]
theorem pilotObservation_apply {L : ℕ} (τu Pu : ℝ)
    (g w : EuclideanSpace ℂ (Fin L)) (ℓ : Fin L) :
    pilotObservation τu Pu g w ℓ = (Real.sqrt (τu * Pu) : ℂ) * g ℓ + w ℓ := by
  rw [pilotObservation_def]
  rfl

/-- Scalar linear MMSE gain `c = \sqrt{\tau_{\mathrm{u}} \varrho_{\mathrm{u}}} \beta /
(\tau_{\mathrm{u}} \varrho_{\mathrm{u}} \beta + 1)`. -/
noncomputable def mmseGain (τu Pu β : ℝ) : ℝ :=
  Real.sqrt (τu * Pu) * β / (τu * Pu * β + 1)

theorem mmseGain_def (τu Pu β : ℝ) :
    mmseGain τu Pu β = Real.sqrt (τu * Pu) * β / (τu * Pu * β + 1) := by
  rw [mmseGain]

/-- Variance `\gamma_{mk} = \tau_{\mathrm{u}} \varrho_{\mathrm{u}} \beta_{mk}^2 /
(\tau_{\mathrm{u}} \varrho_{\mathrm{u}} \beta_{mk} + 1)` of each entry of the MMSE channel
estimate `\hat{\mathbf{g}}_{mk}`. -/
noncomputable def mmseEstVariance (τu Pu β : ℝ) : ℝ :=
  τu * Pu * β ^ 2 / (τu * Pu * β + 1)

theorem mmseEstVariance_def (τu Pu β : ℝ) :
    mmseEstVariance τu Pu β = τu * Pu * β ^ 2 / (τu * Pu * β + 1) := by
  rw [mmseEstVariance]

/-- Linear MMSE channel estimate `\hat{\mathbf{g}}_{mk} = c \mathbf{y}_{p,mk}`. -/
noncomputable def mmseChannelEst {L : ℕ} (τu Pu β : ℝ)
    (g w : EuclideanSpace ℂ (Fin L)) : EuclideanSpace ℂ (Fin L) :=
  (mmseGain τu Pu β : ℂ) • pilotObservation τu Pu g w

theorem mmseChannelEst_def {L : ℕ} (τu Pu β : ℝ)
    (g w : EuclideanSpace ℂ (Fin L)) :
    mmseChannelEst τu Pu β g w = (mmseGain τu Pu β : ℂ) • pilotObservation τu Pu g w := by
  rw [mmseChannelEst]

@[simp]
theorem mmseChannelEst_apply {L : ℕ} (τu Pu β : ℝ)
    (g w : EuclideanSpace ℂ (Fin L)) (ℓ : Fin L) :
    mmseChannelEst τu Pu β g w ℓ =
      (mmseGain τu Pu β : ℂ) * ((Real.sqrt (τu * Pu) : ℂ) * g ℓ + w ℓ) := by
  rw [mmseChannelEst_def]
  simp only [PiLp.smul_apply, smul_eq_mul, pilotObservation_apply]

/-! ### Downlink association, signals & fronthaul definitions -/

/-- Binary user-AP association matrix `a_{mk} \in \{0, 1\}`. -/
def IsBinaryAssociation {M K : ℕ} (a : Fin M → Fin K → ℝ) : Prop :=
  ∀ m k, a m k = 0 ∨ a m k = 1

@[simp]
theorem isBinaryAssociation_iff {M K : ℕ} (a : Fin M → Fin K → ℝ) :
    IsBinaryAssociation a ↔ ∀ m k, a m k = 0 ∨ a m k = 1 := by
  rw [IsBinaryAssociation]

/-- Cluster-consistent association: each access point in `\mathcal{C}_s` associates only with
users assigned to `\mathcal{U}_s`. -/
def IsClusterConsistent {M K S : ℕ} (P : ClusterPartition M K S)
    (a : Fin M → Fin K → ℝ) : Prop :=
  ∀ s : Fin S, ∀ m ∈ P.cluster s, ∀ k ∉ P.usersIn s, a m k = 0

@[simp]
theorem isClusterConsistent_iff {M K S : ℕ} (P : ClusterPartition M K S)
    (a : Fin M → Fin K → ℝ) :
    IsClusterConsistent P a ↔
      ∀ s : Fin S, ∀ m ∈ P.cluster s, ∀ k ∉ P.usersIn s, a m k = 0 := by
  rw [IsClusterConsistent]

/-- Downlink `L \times 1` signal `\mathbf{s}_m = \sum_{k \in \mathcal{U}_s} a_{mk}
\sqrt{\eta_{mk}} \mathbf{q}_{mk} x_k` transmitted by access point `m` in cluster `s`. -/
noncomputable def apTransmitSignal {M K S L : ℕ} (P : ClusterPartition M K S)
    (s : Fin S) (a η : Fin M → Fin K → ℝ)
    (q : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    (x : Fin K → ℂ) (m : Fin M) : EuclideanSpace ℂ (Fin L) :=
  ∑ k ∈ P.usersIn s, (((a m k * Real.sqrt (η m k) : ℝ) : ℂ) * x k) • q m k

theorem apTransmitSignal_def {M K S L : ℕ} (P : ClusterPartition M K S)
    (s : Fin S) (a η : Fin M → Fin K → ℝ)
    (q : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    (x : Fin K → ℂ) (m : Fin M) :
    apTransmitSignal P s a η q x m =
      ∑ k ∈ P.usersIn s, (((a m k * Real.sqrt (η m k) : ℝ) : ℂ) * x k) • q m k := by
  rw [apTransmitSignal]

/-- Average transmit power `\sum_{k \in \mathcal{U}_s} \|a_{mk}\sqrt{\eta_{mk}}
\mathbf{q}_{mk}\|_2^2` at access point `m` in processing cluster `s`. -/
noncomputable def apTransmitPower {M K S L : ℕ} (P : ClusterPartition M K S) (s : Fin S)
    (a η : Fin M → Fin K → ℝ) (q : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    (m : Fin M) : ℝ :=
  ∑ k ∈ P.usersIn s, ‖((a m k * Real.sqrt (η m k) : ℝ) : ℂ) • q m k‖ ^ 2

theorem apTransmitPower_def {M K S L : ℕ} (P : ClusterPartition M K S) (s : Fin S)
    (a η : Fin M → Fin K → ℝ) (q : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    (m : Fin M) :
    apTransmitPower P s a η q m =
      ∑ k ∈ P.usersIn s, ‖((a m k * Real.sqrt (η m k) : ℝ) : ℂ) • q m k‖ ^ 2 := by
  rw [apTransmitPower]

/-- Total downlink baseband signal `r_k = \sum_{m \in \mathcal{M}} \mathbf{g}_{mk}^H
\mathbf{s}_m + n_k` observed at user `k`. -/
noncomputable def receivedSignal {M K S L : ℕ} (P : ClusterPartition M K S)
    (a η : Fin M → Fin K → ℝ)
    (g q : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    (x n : Fin K → ℂ) (k : Fin K) : ℂ :=
  (∑ m : Fin M, ⟪g m k, apTransmitSignal P (P.apCluster m) a η q x m⟫_ℂ) + n k

theorem receivedSignal_def {M K S L : ℕ} (P : ClusterPartition M K S)
    (a η : Fin M → Fin K → ℝ)
    (g q : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    (x n : Fin K → ℂ) (k : Fin K) :
    receivedSignal P a η g q x n k =
      (∑ m : Fin M, ⟪g m k, apTransmitSignal P (P.apCluster m) a η q x m⟫_ℂ) + n k := by
  rw [receivedSignal]

/-- Desired signal component `\sum_{m \in \mathcal{C}_s} a_{mk}\sqrt{\eta_{mk}} \mathbf{g}_{mk}^H
\mathbf{q}_{mk} x_k` received at user `k \in \mathcal{U}_s`. -/
noncomputable def desiredSignalTerm {M K S L : ℕ} (P : ClusterPartition M K S) (s : Fin S)
    (a η : Fin M → Fin K → ℝ)
    (g q : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    (x : Fin K → ℂ) (k : Fin K) : ℂ :=
  ∑ m ∈ P.cluster s, ((a m k * Real.sqrt (η m k) : ℝ) : ℂ) * ⟪g m k, q m k⟫_ℂ * x k

theorem desiredSignalTerm_def {M K S L : ℕ} (P : ClusterPartition M K S) (s : Fin S)
    (a η : Fin M → Fin K → ℝ)
    (g q : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    (x : Fin K → ℂ) (k : Fin K) :
    desiredSignalTerm P s a η g q x k =
      ∑ m ∈ P.cluster s, ((a m k * Real.sqrt (η m k) : ℝ) : ℂ) * ⟪g m k, q m k⟫_ℂ * x k := by
  rw [desiredSignalTerm]

/-- Intra-cluster interference component `\sum_{m \in \mathcal{C}_s} \sum_{k' \in \mathcal{U}_s,
k' \ne k} a_{mk'}\sqrt{\eta_{mk'}} \mathbf{g}_{mk}^H \mathbf{q}_{mk'} x_{k'}` at user `k`. -/
noncomputable def intraClusterInterfTerm {M K S L : ℕ} (P : ClusterPartition M K S) (s : Fin S)
    (a η : Fin M → Fin K → ℝ)
    (g q : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    (x : Fin K → ℂ) (k : Fin K) : ℂ :=
  ∑ m ∈ P.cluster s, ∑ k' ∈ (P.usersIn s).erase k,
    ((a m k' * Real.sqrt (η m k') : ℝ) : ℂ) * ⟪g m k, q m k'⟫_ℂ * x k'

theorem intraClusterInterfTerm_def {M K S L : ℕ} (P : ClusterPartition M K S) (s : Fin S)
    (a η : Fin M → Fin K → ℝ)
    (g q : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    (x : Fin K → ℂ) (k : Fin K) :
    intraClusterInterfTerm P s a η g q x k =
      ∑ m ∈ P.cluster s, ∑ k' ∈ (P.usersIn s).erase k,
        ((a m k' * Real.sqrt (η m k') : ℝ) : ℂ) * ⟪g m k, q m k'⟫_ℂ * x k' := by
  rw [intraClusterInterfTerm]

/-- Inter-cluster interference component `\sum_{m \in \mathcal{C}_{-s}} \sum_{k' \in
\mathcal{U}_{-s}} a_{mk'}\sqrt{\eta_{mk'}} \mathbf{g}_{mk}^H \mathbf{q}_{mk'} x_{k'}` at user
`k`. -/
noncomputable def interClusterInterfTerm {M K S L : ℕ} (P : ClusterPartition M K S) (s : Fin S)
    (a η : Fin M → Fin K → ℝ)
    (g q : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    (x : Fin K → ℂ) (k : Fin K) : ℂ :=
  ∑ m ∈ P.apsOut s, ∑ k' ∈ P.usersOut s,
    ((a m k' * Real.sqrt (η m k') : ℝ) : ℂ) * ⟪g m k, q m k'⟫_ℂ * x k'

theorem interClusterInterfTerm_def {M K S L : ℕ} (P : ClusterPartition M K S) (s : Fin S)
    (a η : Fin M → Fin K → ℝ)
    (g q : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    (x : Fin K → ℂ) (k : Fin K) :
    interClusterInterfTerm P s a η g q x k =
      ∑ m ∈ P.apsOut s, ∑ k' ∈ P.usersOut s,
        ((a m k' * Real.sqrt (η m k') : ℝ) : ℂ) * ⟪g m k, q m k'⟫_ℂ * x k' := by
  rw [interClusterInterfTerm]

/-- Fronthaul consumption `\mathrm{FH}_{m,\mathrm{da}}` for downlink payload data transmission at
access point `m` in processing cluster `s`. -/
noncomputable def fronthaulData {M K S : ℕ} (P : ClusterPartition M K S) (s : Fin S)
    (Mmo Nsub No εcp δda : ℝ) (a : Fin M → Fin K → ℝ) (m : Fin M) : ℝ :=
  Real.logb 2 Mmo * Nsub * No * (∑ k ∈ P.usersIn s, a m k) / (εcp * δda)

theorem fronthaulData_def {M K S : ℕ} (P : ClusterPartition M K S) (s : Fin S)
    (Mmo Nsub No εcp δda : ℝ) (a : Fin M → Fin K → ℝ) (m : Fin M) :
    fronthaulData P s Mmo Nsub No εcp δda a m =
      Real.logb 2 Mmo * Nsub * No * (∑ k ∈ P.usersIn s, a m k) / (εcp * δda) := by
  rw [fronthaulData]

/-- Fronthaul consumption `\mathrm{FH}_{m,\mathrm{pr}}` for transmitting downlink precoding vectors
at access point `m` in processing cluster `s`. -/
noncomputable def fronthaulPrecoding {M K S : ℕ} (P : ClusterPartition M K S) (s : Fin S)
    (L : ℕ) (Nbits NGran εcp δpr : ℝ) (a : Fin M → Fin K → ℝ) (m : Fin M) : ℝ :=
  2 * (L : ℝ) * (∑ k ∈ P.usersIn s, a m k) * Nbits * NGran / (εcp * δpr)

theorem fronthaulPrecoding_def {M K S : ℕ} (P : ClusterPartition M K S) (s : Fin S)
    (L : ℕ) (Nbits NGran εcp δpr : ℝ) (a : Fin M → Fin K → ℝ) (m : Fin M) :
    fronthaulPrecoding P s L Nbits NGran εcp δpr a m =
      2 * (L : ℝ) * (∑ k ∈ P.usersIn s, a m k) * Nbits * NGran / (εcp * δpr) := by
  rw [fronthaulPrecoding]

/-- Fronthaul data-rate scaling constant `\alpha_1 = N_{\mathrm{sub}} N_{\mathrm{o}} /
(\varepsilon_{\mathrm{cp}} \delta_{\mathrm{da}})`. -/
noncomputable def fronthaulAlpha1 (Nsub No εcp δda : ℝ) : ℝ :=
  Nsub * No / (εcp * δda)

theorem fronthaulAlpha1_def (Nsub No εcp δda : ℝ) :
    fronthaulAlpha1 Nsub No εcp δda = Nsub * No / (εcp * δda) := by
  rw [fronthaulAlpha1]

/-- Fronthaul precoding-weight scaling constant `\alpha_2 = 2 L N_{\mathrm{bits}} N_{\mathrm{Gran}}
/ (\varepsilon_{\mathrm{cp}} \delta_{\mathrm{pr}})`. -/
noncomputable def fronthaulAlpha2 (L : ℕ) (Nbits NGran εcp δpr : ℝ) : ℝ :=
  2 * (L : ℝ) * Nbits * NGran / (εcp * δpr)

theorem fronthaulAlpha2_def (L : ℕ) (Nbits NGran εcp δpr : ℝ) :
    fronthaulAlpha2 L Nbits NGran εcp δpr = 2 * (L : ℝ) * Nbits * NGran / (εcp * δpr) := by
  rw [fronthaulAlpha2]

/-- Maximum number of associated users per access point
`K_{\mathrm{max}} = \lfloor \mathrm{FH}_{\mathrm{max}} / (\alpha_1 \log_2(M_{\mathrm{mo}}) +
\alpha_2) \rfloor`. -/
noncomputable def fronthaulKMax (FHmax α1 Mmo α2 : ℝ) : ℤ :=
  ⌊FHmax / (α1 * Real.logb 2 Mmo + α2)⌋

theorem fronthaulKMax_def (FHmax α1 Mmo α2 : ℝ) :
    fronthaulKMax FHmax α1 Mmo α2 = ⌊FHmax / (α1 * Real.logb 2 Mmo + α2)⌋ := by
  rw [fronthaulKMax]

/-- Modulation-constrained spectral efficiency upper bound `\min(\bar{\mathcal{C}},
\log_2(M_{\mathrm{mo}}))`, which bounds any rate simultaneously below the AWGN capacity
`\bar{\mathcal{C}}` and constellation entropy `\log_2(M_{\mathrm{mo}})`. -/
noncomputable def modulationRateUpperBound (cBar Mmo : ℝ) : ℝ :=
  min cBar (Real.logb 2 Mmo)

theorem modulationRateUpperBound_def (cBar Mmo : ℝ) :
    modulationRateUpperBound cBar Mmo = min cBar (Real.logb 2 Mmo) := by
  rw [modulationRateUpperBound]

end Papers.arxiv_2510_16432

end
