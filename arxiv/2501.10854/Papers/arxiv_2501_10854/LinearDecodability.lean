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

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2501_10854.SystemModel
public import Papers.arxiv_2501_10854.Schemes

/-!
# Linear Decodability of the Phantom Multicast Delivery Scheme

Formalization of Section III-C, Theorem 1 (`DoF.tex`), and Appendix A
(`Proof_Theorem_sbpkt_removal_L_D.tex`, Eqs. (25)–(28)) of `arXiv:2501.10854v3`, establishing the
rank-nullity capacity chain, per-subfile nullspace beamformer linear independence, complete
inter-user interference cancellation, and zero-forcing linear recovery conditions after removing
`βhat - β_k` subpackets per user in Step 3 of the Phantom scheme.

## Main declarations

- `packetIndexSet`, `balancedSubfileAssign`, `removedSubfileAssign`, `subpacketMultiplicity`,
  `balancedSubfileAssign_multiplicity_le`, `removedSubfileAssign_multiplicity_le`:
  Round-robin subpacket index assignment across `SfP_k`, Step-3 arbitrary subpacket removal via
  an embedding `Fin m ↪ Fin βhat`, and the multiplicity bound
  `θ_{k, P} ≤ βhat ⌈/⌉ binom(Ωhat - 1, t)`.
- `interferingUsers`, `IntfStreamIdx`, `equivIntfChannel`, `beamformerNullspace`,
  `rank_nullity_equivIntfChannel`, `le_finrank_beamformerNullspace`:
  Equivalent interference channel `barH_{P, k} = [(H_{k'})ᴴ U_{k'}]ᴴ` (Eq. (25)) over
  `k' ∈ K_MC \ (P ∪ {k})`, its nullspace `Null(barH_{P, k})` (Eq. (26)), and the rank-nullity
  lower bound on `finrank ℂ (beamformerNullspace ...)`.
- `phantom_ceil_le_residual_tx`, `phantom_intf_streams_le`, `phantom_nullspace_capacity`,
  `exists_linearIndependent_in_beamformerNullspace`:
  Capacity inequality chain (Eqs. (27)–(28)) connecting `PhantomFeasible` to the nullspace
  dimension, yielding `θ_{k, P}` linearly independent transmit beamformers inside
  `Null(barH_{P, k})`.
- `phantomTxSignal`, `userRxSignal`, `userCachedInterference`, `txBeamformerMatrix`,
  `phantom_interference_nulling`, `phantom_linear_decodability`,
  `phantom_linear_decodability_noiseless`, `isUnit_effectiveChannel_implies_le_rx`,
  `isUnit_effectiveMimoChannel_iff_linearIndependent`, `exists_phantom_nullspace_beamformers`,
  `phantom_theorem1`:
  Transmitted and received MIMO signals, cache-aided subtraction of cached interference,
  unconditional derivation from `PhantomFeasible` of `β_k ≤ G_k`, per-subfile nullspace capacity,
  per-subfile linearly independent nullspace transmit beamformers, and complete inter-user
  interference cancellation (`phantom_theorem1`), paired with exact linear-independence
  characterization of `IsUnit (effectiveMimoChannel ...)` and post-inversion zero-forcing recovery
  via `(U_kᴴ H_k W_k)⁻¹` (`phantom_linear_decodability`).
- `exists_zeroIntf_surjective_realization`, `exists_linearly_decodable_zeroIntf_realization`,
  `exists_asymmetric_interfering_realization`,
  `collinear_surjective_not_isUnit_effectiveMimoChannel`:
  Unconditional symbol recovery for all full-row-rank channels in the zero-interference regime
  (`Ωhat = t + 1`), constructive interfering realization (`Ωhat = 3 > t + 1 = 2`,
  `G = ![1, 2, 2, 2]`), and collinear full-row-rank counterexample witnessing the implicit generic
  channel subspace requirement when `Ωhat > t + 1`.

## Source correspondence

- Section III-C, Theorem 1 (`DoF.tex`), and Appendix A
  (`Proof_Theorem_sbpkt_removal_L_D.tex`, Eqs. (25)–(28), `arXiv:2501.10854v3`).

## Formalization notes

- In Section III-C, Theorem 1 (`DoF.tex`) and Appendix A (`Proof_Theorem_sbpkt_removal_L_D.tex`),
  the manuscript states linear decodability without making explicit a generic/i.i.d. channel
  subspace assumption across users beyond per-user full row rank (`SystemModel.tex`, footnote 1):
  Appendix A proves `β_k ≤ G_k`, per-subfile nullspace capacity, per-subfile beamformer linear
  independence, and inter-user interference nulling (`phantom_theorem1`), whereas cross-user
  channel alignment in the interfering regime `Ωhat > t + 1` can force `effectiveMimoChannel` to
  be singular even when every `H_k` has full row rank
  (`collinear_surjective_not_isUnit_effectiveMimoChannel`). In the zero-interference regime
  `Ωhat = t + 1`, full row rank of each `H_k` suffices unconditionally
  (`exists_zeroIntf_surjective_realization`), and in the interfering regime `Ωhat > t + 1`,
  `phantom_linear_decodability` and `exists_asymmetric_interfering_realization` establish full
  symbol recovery whenever `effectiveMimoChannel` is invertible. See
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2501_10854

open scoped Matrix

@[expose] public section

/-! ### Balanced Subfile Assignment and Stream Removal -/

/-- Family of `t`-element subsets of `K_MC \ {k}` indexing the missing subfiles of user `k`
served within a multicast group `K_MC`. -/
def packetIndexSet {K : ℕ} (K_MC : Finset (Fin K)) (t : ℕ) (k : Fin K) :
    Finset (Finset (Fin K)) :=
  (K_MC.erase k).powersetCard t

/-- Definition lemma for `packetIndexSet`. -/
theorem packetIndexSet_def {K : ℕ} (K_MC : Finset (Fin K)) (t : ℕ) (k : Fin K) :
    packetIndexSet K_MC t k = (K_MC.erase k).powersetCard t := rfl

/-- Membership characterization for `packetIndexSet`. -/
@[simp]
theorem mem_packetIndexSet_iff {K : ℕ} {K_MC : Finset (Fin K)} {t : ℕ} {k : Fin K}
    {P : Finset (Fin K)} :
    P ∈ packetIndexSet K_MC t k ↔ P ⊆ K_MC.erase k ∧ P.card = t := by
  rw [packetIndexSet_def, Finset.mem_powersetCard]

/-- When `k ∈ K_MC` and `|K_MC| = Ωhat`, `packetIndexSet` has cardinality `binom(Ωhat - 1, t)`. -/
theorem card_packetIndexSet {K t Ωhat : ℕ} {K_MC : Finset (Fin K)} {k : Fin K}
    (hk : k ∈ K_MC) (hcard : K_MC.card = Ωhat) :
    (packetIndexSet K_MC t k).card = Nat.choose (Ωhat - 1) t := by
  rw [packetIndexSet_def, Finset.card_powersetCard, Finset.card_erase_of_mem hk, hcard]

/-- When `t + 1 ≤ Ωhat`, `k ∈ K_MC`, and `|K_MC| = Ωhat`, `packetIndexSet` is nonempty. -/
theorem card_packetIndexSet_pos {K t Ωhat : ℕ} {K_MC : Finset (Fin K)} {k : Fin K}
    (htΩ : t + 1 ≤ Ωhat) (hk : k ∈ K_MC) (hcard : K_MC.card = Ωhat) :
    0 < (packetIndexSet K_MC t k).card := by
  rw [card_packetIndexSet hk hcard]
  exact Nat.choose_pos (Nat.le_sub_one_of_lt htΩ)

/-- Round-robin balanced assignment of `βhat` subpackets of user `k` to subfile index sets in
`packetIndexSet K_MC t k`. -/
noncomputable def balancedSubfileAssign {K : ℕ} (K_MC : Finset (Fin K))
    (t Ωhat βhat : ℕ) (k : Fin K) (htΩ : t + 1 ≤ Ωhat) (hk : k ∈ K_MC)
    (hcard : K_MC.card = Ωhat) : Fin βhat → Finset (Fin K) :=
  fun j ↦
    let S := (packetIndexSet K_MC t k).card
    have hS : 0 < S := card_packetIndexSet_pos htΩ hk hcard
    ((packetIndexSet K_MC t k).equivFin.symm ⟨j.1 % S, Nat.mod_lt j.1 hS⟩).1

/-- Definition lemma for `balancedSubfileAssign`. -/
theorem balancedSubfileAssign_def {K : ℕ} (K_MC : Finset (Fin K))
    (t Ωhat βhat : ℕ) (k : Fin K) (htΩ : t + 1 ≤ Ωhat) (hk : k ∈ K_MC)
    (hcard : K_MC.card = Ωhat) :
    balancedSubfileAssign K_MC t Ωhat βhat k htΩ hk hcard =
      fun j ↦
        let S := (packetIndexSet K_MC t k).card
        have hS : 0 < S := card_packetIndexSet_pos htΩ hk hcard
        ((packetIndexSet K_MC t k).equivFin.symm ⟨j.1 % S, Nat.mod_lt j.1 hS⟩).1 := rfl

/-- Every index assigned by `balancedSubfileAssign` belongs to `packetIndexSet K_MC t k`. -/
theorem balancedSubfileAssign_mem {K : ℕ} (K_MC : Finset (Fin K))
    (t Ωhat βhat : ℕ) (k : Fin K) (htΩ : t + 1 ≤ Ωhat) (hk : k ∈ K_MC)
    (hcard : K_MC.card = Ωhat) (j : Fin βhat) :
    balancedSubfileAssign K_MC t Ωhat βhat k htΩ hk hcard j ∈ packetIndexSet K_MC t k := by
  rw [balancedSubfileAssign_def]
  exact ((packetIndexSet K_MC t k).equivFin.symm _).2

/-- Subpacket index assignment after removing `βhat - m` streams from a base assignment via an
arbitrary injective embedding `dropEmbed : Fin m ↪ Fin βhat`. -/
def removedSubfileAssign {K m βhat : ℕ} (base : Fin βhat → Finset (Fin K))
    (dropEmbed : Fin m ↪ Fin βhat) : Fin m → Finset (Fin K) :=
  base ∘ dropEmbed

/-- Definition lemma for `removedSubfileAssign`. -/
theorem removedSubfileAssign_def {K m βhat : ℕ} (base : Fin βhat → Finset (Fin K))
    (dropEmbed : Fin m ↪ Fin βhat) :
    removedSubfileAssign base dropEmbed = base ∘ dropEmbed := rfl

/-- Evaluation lemma for `removedSubfileAssign`. -/
@[simp]
theorem removedSubfileAssign_apply {K m βhat : ℕ} (base : Fin βhat → Finset (Fin K))
    (dropEmbed : Fin m ↪ Fin βhat) (j : Fin m) :
    removedSubfileAssign base dropEmbed j = base (dropEmbed j) := rfl

/-- Retaining streams via `dropEmbed` preserves membership in any target family of index sets. -/
theorem removedSubfileAssign_mem {K m βhat : ℕ} {base : Fin βhat → Finset (Fin K)}
    {F : Finset (Finset (Fin K))} (hbase : ∀ i, base i ∈ F)
    (dropEmbed : Fin m ↪ Fin βhat) (j : Fin m) :
    removedSubfileAssign base dropEmbed j ∈ F :=
  hbase (dropEmbed j)

/-- Multiplicity `θ_{k, P}` counting how many streams of an assignment use subfile index `P`. -/
def subpacketMultiplicity {K m : ℕ} (assign : Fin m → Finset (Fin K))
    (P : Finset (Fin K)) : ℕ :=
  (Finset.univ.filter fun j ↦ assign j = P).card

/-- Definition lemma for `subpacketMultiplicity`. -/
theorem subpacketMultiplicity_def {K m : ℕ} (assign : Fin m → Finset (Fin K))
    (P : Finset (Fin K)) :
    subpacketMultiplicity assign P = (Finset.univ.filter fun j ↦ assign j = P).card := rfl

/-- If all assigned indices lie in `F` and `P ∉ F`, then `P` has multiplicity `0`. -/
theorem subpacketMultiplicity_eq_zero_of_not_mem {K m : ℕ} {assign : Fin m → Finset (Fin K)}
    {F : Finset (Finset (Fin K))} {P : Finset (Fin K)}
    (hmem : ∀ j, assign j ∈ F) (hP : P ∉ F) :
    subpacketMultiplicity assign P = 0 := by
  rw [subpacketMultiplicity_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hEq
  exact hP (hEq ▸ hmem j)

/-- Round-robin assignment limits the multiplicity of every subfile index `P` to at most
`βhat ⌈/⌉ binom(Ωhat - 1, t)`. -/
theorem balancedSubfileAssign_multiplicity_le {K : ℕ} (K_MC : Finset (Fin K))
    (t Ωhat βhat : ℕ) (k : Fin K) (htΩ : t + 1 ≤ Ωhat) (hk : k ∈ K_MC)
    (hcard : K_MC.card = Ωhat) (P : Finset (Fin K)) :
    subpacketMultiplicity (balancedSubfileAssign K_MC t Ωhat βhat k htΩ hk hcard) P ≤
      βhat ⌈/⌉ Nat.choose (Ωhat - 1) t := by
  by_cases hP : P ∈ packetIndexSet K_MC t k
  · let S := (packetIndexSet K_MC t k).card
    have hS_eq : S = Nat.choose (Ωhat - 1) t := card_packetIndexSet hk hcard
    have hS : 0 < S := card_packetIndexSet_pos htΩ hk hcard
    let r : Fin S := (packetIndexSet K_MC t k).equivFin ⟨P, hP⟩
    have hmem_iff : ∀ j : Fin βhat,
        balancedSubfileAssign K_MC t Ωhat βhat k htΩ hk hcard j = P ↔ j.1 % S = r.1 := by
      intro j
      rw [balancedSubfileAssign_def]
      dsimp only
      change ((packetIndexSet K_MC t k).equivFin.symm _).1 =
        (⟨P, hP⟩ : ↥(packetIndexSet K_MC t k)).1 ↔ j.1 % S = r.1
      rw [Subtype.coe_inj, Equiv.symm_apply_eq]
      exact Fin.ext_iff
    let s := Finset.univ.filter fun j : Fin βhat ↦
      balancedSubfileAssign K_MC t Ωhat βhat k htΩ hk hcard j = P
    let f : Fin βhat → Fin (βhat ⌈/⌉ S) := fun j ↦ ⟨j.1 / S, by
      have hmul : S * (j.1 / S) ≤ j.1 := Nat.mul_div_le j.1 S
      have hlt : S * (j.1 / S) < βhat := lt_of_le_of_lt hmul j.2
      by_contra hge
      push Not at hge
      have hle : βhat ≤ S * (j.1 / S) := (ceilDiv_le_iff_le_mul hS).mp hge
      exact not_lt_of_ge hle hlt⟩
    have hmaps : Set.MapsTo f (s : Set (Fin βhat))
        ((Finset.univ : Finset (Fin (βhat ⌈/⌉ S))) : Set (Fin (βhat ⌈/⌉ S))) :=
      fun _ _ ↦ Finset.mem_univ _
    have hinj : (s : Set (Fin βhat)).InjOn f := by
      intro j₁ hj₁ j₂ hj₂ heq
      have hmod₁ : j₁.1 % S = r.1 := (hmem_iff j₁).mp (Finset.mem_filter.mp hj₁).2
      have hmod₂ : j₂.1 % S = r.1 := (hmem_iff j₂).mp (Finset.mem_filter.mp hj₂).2
      have hdiv : j₁.1 / S = j₂.1 / S := congrArg Fin.val heq
      apply Fin.ext
      calc
        j₁.1 = S * (j₁.1 / S) + j₁.1 % S := (Nat.div_add_mod j₁.1 S).symm
        _ = S * (j₂.1 / S) + j₂.1 % S := by rw [hdiv, hmod₁, hmod₂]
        _ = j₂.1 := Nat.div_add_mod j₂.1 S
    have hle := Finset.card_le_card_of_injOn f hmaps hinj
    rw [Finset.card_fin, hS_eq] at hle
    exact hle
  · rw [subpacketMultiplicity_eq_zero_of_not_mem
      (balancedSubfileAssign_mem K_MC t Ωhat βhat k htΩ hk hcard) hP]
    exact Nat.zero_le _

/-- Removing streams via an injection `Fin m ↪ Fin βhat` cannot increase the multiplicity of any
subfile index `P`. -/
theorem subpacketMultiplicity_removedSubfileAssign_le {K m βhat : ℕ}
    (base : Fin βhat → Finset (Fin K)) (dropEmbed : Fin m ↪ Fin βhat)
    (P : Finset (Fin K)) :
    subpacketMultiplicity (removedSubfileAssign base dropEmbed) P ≤
      subpacketMultiplicity base P := by
  rw [subpacketMultiplicity_def, subpacketMultiplicity_def]
  refine Finset.card_le_card_of_injOn (fun j ↦ dropEmbed j) ?_ ?_
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, by simpa [removedSubfileAssign_apply] using hj.2⟩
  · intro j₁ _ j₂ _ heq
    exact dropEmbed.injective heq

/-- After arbitrary removal of `βhat - m` streams via `dropEmbed`, the multiplicity of every
subfile index `P` remains bounded by `βhat ⌈/⌉ binom(Ωhat - 1, t)`. -/
theorem removedSubfileAssign_multiplicity_le {K m : ℕ} (K_MC : Finset (Fin K))
    (t Ωhat βhat : ℕ) (k : Fin K) (htΩ : t + 1 ≤ Ωhat) (hk : k ∈ K_MC)
    (hcard : K_MC.card = Ωhat) (dropEmbed : Fin m ↪ Fin βhat) (P : Finset (Fin K)) :
    subpacketMultiplicity
        (removedSubfileAssign (balancedSubfileAssign K_MC t Ωhat βhat k htΩ hk hcard) dropEmbed)
        P ≤
      βhat ⌈/⌉ Nat.choose (Ωhat - 1) t :=
  le_trans (subpacketMultiplicity_removedSubfileAssign_le _ dropEmbed P)
    (balancedSubfileAssign_multiplicity_le K_MC t Ωhat βhat k htΩ hk hcard P)

/-! ### Equivalent Interference Channel and Rank-Nullity Bound -/

/-- Set of users `K_MC \ (P ∪ {k})` experiencing uncached interference from a subpacket of user
`k` with subfile index `P`. -/
def interferingUsers {K : ℕ} (K_MC P : Finset (Fin K)) (k : Fin K) : Finset (Fin K) :=
  (K_MC.erase k) \ P

/-- Definition lemma for `interferingUsers`. -/
theorem interferingUsers_def {K : ℕ} (K_MC P : Finset (Fin K)) (k : Fin K) :
    interferingUsers K_MC P k = (K_MC.erase k) \ P := rfl

/-- Membership characterization for `interferingUsers`. -/
@[simp]
theorem mem_interferingUsers_iff {K : ℕ} {K_MC P : Finset (Fin K)} {k k' : Fin K} :
    k' ∈ interferingUsers K_MC P k ↔ k' ∈ K_MC ∧ k' ≠ k ∧ k' ∉ P := by
  rw [interferingUsers_def, Finset.mem_sdiff, Finset.mem_erase]
  tauto

/-- When `k ∈ K_MC`, `P ⊆ K_MC \ {k}`, `|K_MC| = Ωhat`, and `|P| = t`, there are exactly
`Ωhat - t - 1` interfering users. -/
theorem card_interferingUsers {K t Ωhat : ℕ} {K_MC P : Finset (Fin K)} {k : Fin K}
    (hk : k ∈ K_MC) (hPsub : P ⊆ K_MC.erase k) (hcard : K_MC.card = Ωhat)
    (hPcard : P.card = t) :
    (interferingUsers K_MC P k).card = Ωhat - t - 1 := by
  rw [interferingUsers_def, Finset.card_sdiff_of_subset hPsub, Finset.card_erase_of_mem hk,
    hcard, hPcard]
  omega

/-- Row index type enumerating all `∑ k' ∈ K_MC \ (P ∪ {k}) β_{k'}` interfered receive streams
stacked into the equivalent interference channel matrix. -/
abbrev IntfStreamIdx {K : ℕ} (K_MC P : Finset (Fin K)) (k : Fin K) (β : Fin K → ℕ) :=
  Σ k' : interferingUsers K_MC P k, Fin (β k'.1)

/-- Total number of rows of `equivIntfChannel` equals `∑ k' ∈ interferingUsers K_MC P k, β k'`.
-/
theorem card_intfStreamIdx {K : ℕ} (K_MC P : Finset (Fin K)) (k : Fin K) (β : Fin K → ℕ) :
    Fintype.card (IntfStreamIdx K_MC P k β) = ∑ k' ∈ interferingUsers K_MC P k, β k' := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_coe_sort (interferingUsers K_MC P k) β

/-- Equivalent interference channel matrix `barH_{P, k} = [(H_{k'})ᴴ U_{k'}]ᴴ` vertically
stacking `(U_{k'})ᴴ H_{k'}` over all `k' ∈ K_MC \ (P ∪ {k})`. -/
def equivIntfChannel {K L : ℕ} {G β : Fin K → ℕ} (K_MC P : Finset (Fin K)) (k : Fin K)
    (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (U : ∀ k', Matrix (Fin (G k')) (Fin (β k')) ℂ) :
    Matrix (IntfStreamIdx K_MC P k β) (Fin L) ℂ :=
  Matrix.of fun ⟨k', r⟩ c ↦ ((U k'.1)ᴴ * H k'.1) r c

/-- Definition lemma for `equivIntfChannel`. -/
theorem equivIntfChannel_def {K L : ℕ} {G β : Fin K → ℕ} (K_MC P : Finset (Fin K))
    (k : Fin K) (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (U : ∀ k', Matrix (Fin (G k')) (Fin (β k')) ℂ) :
    equivIntfChannel K_MC P k H U = Matrix.of fun ⟨k', r⟩ c ↦ ((U k'.1)ᴴ * H k'.1) r c := rfl

/-- Entrywise evaluation of `equivIntfChannel`. -/
@[simp]
theorem equivIntfChannel_apply {K L : ℕ} {G β : Fin K → ℕ} (K_MC P : Finset (Fin K))
    (k : Fin K) (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (U : ∀ k', Matrix (Fin (G k')) (Fin (β k')) ℂ)
    (p : IntfStreamIdx K_MC P k β) (c : Fin L) :
    equivIntfChannel K_MC P k H U p c = ((U p.1.1)ᴴ * H p.1.1) p.2 c := by
  rcases p with ⟨k', r⟩
  rfl

/-- Equivalence between `equivIntfChannel` and vertical stacking of `((H k')ᴴ * U k')ᴴ`. -/
theorem equivIntfChannel_eq_conjTranspose {K L : ℕ} {G β : Fin K → ℕ}
    (K_MC P : Finset (Fin K)) (k : Fin K)
    (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (U : ∀ k', Matrix (Fin (G k')) (Fin (β k')) ℂ)
    (p : IntfStreamIdx K_MC P k β) (c : Fin L) :
    equivIntfChannel K_MC P k H U p c = (((H p.1.1)ᴴ * U p.1.1)ᴴ) p.2 c := by
  rw [equivIntfChannel_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Action of `equivIntfChannel` on a transmit beamforming vector `w : Fin L → ℂ`. -/
theorem equivIntfChannel_mulVec_apply {K L : ℕ} {G β : Fin K → ℕ}
    (K_MC P : Finset (Fin K)) (k : Fin K)
    (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (U : ∀ k', Matrix (Fin (G k')) (Fin (β k')) ℂ)
    (w : Fin L → ℂ) (p : IntfStreamIdx K_MC P k β) :
    (equivIntfChannel K_MC P k H U *ᵥ w) p = (((U p.1.1)ᴴ * H p.1.1) *ᵥ w) p.2 := by
  rcases p with ⟨k', r⟩
  simp only [Matrix.mulVec, dotProduct, equivIntfChannel_apply]

/-- Nullspace `Null(barH_{P, k})` of admissible zero-forcing transmit beamformers for a
subpacket of user `k` with index set `P`. -/
def beamformerNullspace {K L : ℕ} {G β : Fin K → ℕ} (K_MC P : Finset (Fin K)) (k : Fin K)
    (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (U : ∀ k', Matrix (Fin (G k')) (Fin (β k')) ℂ) :
    Submodule ℂ (Fin L → ℂ) :=
  LinearMap.ker (equivIntfChannel K_MC P k H U).mulVecLin

/-- Definition lemma for `beamformerNullspace`. -/
theorem beamformerNullspace_def {K L : ℕ} {G β : Fin K → ℕ} (K_MC P : Finset (Fin K))
    (k : Fin K) (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (U : ∀ k', Matrix (Fin (G k')) (Fin (β k')) ℂ) :
    beamformerNullspace K_MC P k H U =
      LinearMap.ker (equivIntfChannel K_MC P k H U).mulVecLin := rfl

/-- A vector `w` lies in `beamformerNullspace K_MC P k H U` iff `(U k')ᴴ *ᵥ (H k' *ᵥ w) = 0` for
every interfering user `k' ∈ K_MC \ (P ∪ {k})`. -/
@[simp]
theorem mem_beamformerNullspace_iff {K L : ℕ} {G β : Fin K → ℕ} (K_MC P : Finset (Fin K))
    (k : Fin K) (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (U : ∀ k', Matrix (Fin (G k')) (Fin (β k')) ℂ) (w : Fin L → ℂ) :
    w ∈ beamformerNullspace K_MC P k H U ↔
      ∀ k' ∈ interferingUsers K_MC P k, (U k')ᴴ *ᵥ (H k' *ᵥ w) = 0 := by
  rw [beamformerNullspace_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hw k' hk'
    rw [Matrix.mulVec_mulVec]
    ext r
    have hpr := congrFun hw ⟨⟨k', hk'⟩, r⟩
    simpa [equivIntfChannel_mulVec_apply] using hpr
  · intro hw
    ext ⟨⟨k', hk'⟩, r⟩
    rw [equivIntfChannel_mulVec_apply, ← Matrix.mulVec_mulVec, hw k' hk']
    rfl

/-- Rank-nullity identity for the equivalent interference channel `barH_{P, k}`. -/
theorem rank_nullity_equivIntfChannel {K L : ℕ} {G β : Fin K → ℕ} (K_MC P : Finset (Fin K))
    (k : Fin K) (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (U : ∀ k', Matrix (Fin (G k')) (Fin (β k')) ℂ) :
    Module.finrank ℂ (LinearMap.range (equivIntfChannel K_MC P k H U).mulVecLin) +
        Module.finrank ℂ (beamformerNullspace K_MC P k H U) =
      L := by
  rw [beamformerNullspace_def,
    LinearMap.finrank_range_add_finrank_ker (equivIntfChannel K_MC P k H U).mulVecLin,
    Module.finrank_fin_fun]

/-- The rank of `barH_{P, k}` is bounded above by the total number of interfered streams
`∑ k' ∈ K_MC \ (P ∪ {k}), β_{k'}`. -/
theorem finrank_range_equivIntfChannel_le {K L : ℕ} {G β : Fin K → ℕ}
    (K_MC P : Finset (Fin K)) (k : Fin K)
    (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (U : ∀ k', Matrix (Fin (G k')) (Fin (β k')) ℂ) :
    Module.finrank ℂ (LinearMap.range (equivIntfChannel K_MC P k H U).mulVecLin) ≤
      ∑ k' ∈ interferingUsers K_MC P k, β k' := by
  refine (Submodule.finrank_le _).trans_eq ?_
  rw [Module.finrank_fintype_fun_eq_card, card_intfStreamIdx]

/-- Nullity lower bound: `L - ∑ k' ∈ K_MC \ (P ∪ {k}), β_{k'} ≤ finrank ℂ Null(barH_{P, k})`.
-/
theorem le_finrank_beamformerNullspace {K L : ℕ} {G β : Fin K → ℕ} (K_MC P : Finset (Fin K))
    (k : Fin K) (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (U : ∀ k', Matrix (Fin (G k')) (Fin (β k')) ℂ) :
    L - ∑ k' ∈ interferingUsers K_MC P k, β k' ≤
      Module.finrank ℂ (beamformerNullspace K_MC P k H U) := by
  have hrn := rank_nullity_equivIntfChannel K_MC P k H U
  have hle := finrank_range_equivIntfChannel_le K_MC P k H U
  omega

/-- When `equivIntfChannel` has full row rank (surjective `mulVecLin`), its nullity equals
`L - ∑ k' ∈ K_MC \ (P ∪ {k}), β_{k'}` identically. -/
theorem finrank_beamformerNullspace_eq_of_range_eq_top {K L : ℕ} {G β : Fin K → ℕ}
    (K_MC P : Finset (Fin K)) (k : Fin K)
    (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (U : ∀ k', Matrix (Fin (G k')) (Fin (β k')) ℂ)
    (hrange : LinearMap.range (equivIntfChannel K_MC P k H U).mulVecLin = ⊤) :
    Module.finrank ℂ (beamformerNullspace K_MC P k H U) =
      L - ∑ k' ∈ interferingUsers K_MC P k, β k' := by
  have hrn := rank_nullity_equivIntfChannel K_MC P k H U
  have htop :
      Module.finrank ℂ (LinearMap.range (equivIntfChannel K_MC P k H U).mulVecLin) =
        ∑ k' ∈ interferingUsers K_MC P k, β k' := by
    rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card, card_intfStreamIdx]
  omega

/-! ### Capacity Inequality Chain and Linearly Independent Beamformers -/

/-- Phantom multicast feasibility implies that the worst-case multiplicity after balanced assignment
does not exceed the symmetric residual spatial dimension `L - (Ωhat - t - 1) * βhat`. -/
theorem phantom_ceil_le_residual_tx {L Ghat t Ωhat βhat : ℕ}
    (hfeas : PhantomFeasible L Ghat t Ωhat βhat) :
    βhat ⌈/⌉ Nat.choose (Ωhat - 1) t ≤ L - (Ωhat - t - 1) * βhat := by
  rw [phantomFeasible_def] at hfeas
  rcases hfeas with ⟨htΩ, _, _, hbound⟩
  have hchoose_pos : 0 < Nat.choose (Ωhat - 1) t :=
    Nat.choose_pos (Nat.le_sub_one_of_lt htΩ)
  exact (ceilDiv_le_iff_le_mul hchoose_pos).mpr (by simpa [Nat.mul_comm] using hbound)

/-- Under per-user stream capping `β_{k'} ≤ βhat`, total interfering streams satisfy
`∑ k' ∈ K_MC \ (P ∪ {k}), β_{k'} ≤ (Ωhat - t - 1) * βhat`. -/
theorem phantom_intf_streams_le {K t Ωhat βhat : ℕ} {K_MC P : Finset (Fin K)} {k : Fin K}
    {β : Fin K → ℕ} (hk : k ∈ K_MC) (hPsub : P ⊆ K_MC.erase k) (hcard : K_MC.card = Ωhat)
    (hPcard : P.card = t) (hβ : ∀ k' ∈ K_MC, β k' ≤ βhat) :
    ∑ k' ∈ interferingUsers K_MC P k, β k' ≤ (Ωhat - t - 1) * βhat := by
  have hsum : ∑ k' ∈ interferingUsers K_MC P k, β k' ≤
      ∑ _k' ∈ interferingUsers K_MC P k, βhat := by
    refine Finset.sum_le_sum fun k' hk' ↦ hβ k' (mem_interferingUsers_iff.mp hk').1
  rw [Finset.sum_const, smul_eq_mul, card_interferingUsers hk hPsub hcard hPcard] at hsum
  exact hsum

/-- Capacity theorem for subpacket removal: under `PhantomFeasible` and `β_{k'} ≤ βhat`,
the multiplicity `θ_{k, P}` of any subfile index `P` after removal is bounded above by
`finrank ℂ Null(barH_{P, k})`. -/
theorem phantom_nullspace_capacity {K L Ghat t Ωhat βhat m : ℕ} {G β : Fin K → ℕ}
    {K_MC : Finset (Fin K)} {k : Fin K}
    (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (U : ∀ k', Matrix (Fin (G k')) (Fin (β k')) ℂ)
    (hfeas : PhantomFeasible L Ghat t Ωhat βhat) (hk : k ∈ K_MC)
    (hcard : K_MC.card = Ωhat) (hβ : ∀ k' ∈ K_MC, β k' ≤ βhat)
    (dropEmbed : Fin m ↪ Fin βhat) (P : Finset (Fin K)) :
    subpacketMultiplicity
        (removedSubfileAssign (balancedSubfileAssign K_MC t Ωhat βhat k hfeas.1 hk hcard)
          dropEmbed) P ≤
      Module.finrank ℂ (beamformerNullspace K_MC P k H U) := by
  by_cases hP : P ∈ packetIndexSet K_MC t k
  · have hP' := mem_packetIndexSet_iff.mp hP
    have h1 := removedSubfileAssign_multiplicity_le K_MC t Ωhat βhat k hfeas.1 hk hcard
      dropEmbed P
    have h2 := phantom_ceil_le_residual_tx hfeas
    have h3 := phantom_intf_streams_le hk hP'.1 hcard hP'.2 hβ
    have h4 := Nat.sub_le_sub_left h3 L
    have h5 := le_finrank_beamformerNullspace K_MC P k H U
    exact le_trans h1 (le_trans h2 (le_trans h4 h5))
  · rw [subpacketMultiplicity_eq_zero_of_not_mem
      (removedSubfileAssign_mem (balancedSubfileAssign_mem K_MC t Ωhat βhat k hfeas.1 hk hcard)
        dropEmbed) hP]
    exact Nat.zero_le _

/-- Existence of `θ_{k, P}` linearly independent transmit beamforming vectors inside
`Null(barH_{P, k})` after arbitrary removal of `βhat - m` streams. -/
theorem exists_linearIndependent_in_beamformerNullspace
    {K L Ghat t Ωhat βhat m : ℕ} {G β : Fin K → ℕ}
    {K_MC : Finset (Fin K)} {k : Fin K}
    (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (U : ∀ k', Matrix (Fin (G k')) (Fin (β k')) ℂ)
    (hfeas : PhantomFeasible L Ghat t Ωhat βhat) (hk : k ∈ K_MC)
    (hcard : K_MC.card = Ωhat) (hβ : ∀ k' ∈ K_MC, β k' ≤ βhat)
    (dropEmbed : Fin m ↪ Fin βhat) (P : Finset (Fin K)) :
    let θ := subpacketMultiplicity
      (removedSubfileAssign (balancedSubfileAssign K_MC t Ωhat βhat k hfeas.1 hk hcard) dropEmbed)
      P
    ∃ v : Fin θ → (Fin L → ℂ),
      (∀ i, v i ∈ beamformerNullspace K_MC P k H U) ∧ LinearIndependent ℂ v := by
  intro θ
  have hθ : θ ≤ Module.finrank ℂ (beamformerNullspace K_MC P k H U) :=
    phantom_nullspace_capacity H U hfeas hk hcard hβ dropEmbed P
  let b := Module.finBasis ℂ (beamformerNullspace K_MC P k H U)
  refine ⟨fun i ↦ (b (Fin.castLE hθ i) : Fin L → ℂ), fun i ↦ (b (Fin.castLE hθ i)).2, ?_⟩
  have hcomp : LinearIndependent ℂ (fun i : Fin θ ↦ b (Fin.castLE hθ i)) :=
    b.linearIndependent.comp (Fin.castLE hθ) (Fin.castLE_injective hθ)
  exact hcomp.map' (beamformerNullspace K_MC P k H U).subtype
    (Submodule.ker_subtype (beamformerNullspace K_MC P k H U))

/-! ### Signal Model, Cache Cancellation, and Linear Decodability -/

/-- Multicast transmission vector `x_MC = ∑ k'' ∈ K_MC, ∑ j : Fin (β k''), sym k'' j • w k'' j`.
-/
def phantomTxSignal {K L : ℕ} (K_MC : Finset (Fin K)) (β : Fin K → ℕ)
    (sym : ∀ k'', Fin (β k'') → ℂ) (w : ∀ k'', Fin (β k'') → Fin L → ℂ) : Fin L → ℂ :=
  ∑ k'' ∈ K_MC, ∑ j : Fin (β k''), sym k'' j • w k'' j

/-- Definition lemma for `phantomTxSignal`. -/
theorem phantomTxSignal_def {K L : ℕ} (K_MC : Finset (Fin K)) (β : Fin K → ℕ)
    (sym : ∀ k'', Fin (β k'') → ℂ) (w : ∀ k'', Fin (β k'') → Fin L → ℂ) :
    phantomTxSignal K_MC β sym w = ∑ k'' ∈ K_MC, ∑ j : Fin (β k''), sym k'' j • w k'' j := rfl

/-- Received signal vector `y_k = H_k x_MC + z_k` at user `k`. -/
def userRxSignal {L Gk : ℕ} (H_k : Matrix (Fin Gk) (Fin L) ℂ) (x_MC : Fin L → ℂ)
    (z_k : Fin Gk → ℂ) : Fin Gk → ℂ :=
  H_k *ᵥ x_MC + z_k

/-- Definition lemma for `userRxSignal`. -/
theorem userRxSignal_def {L Gk : ℕ} (H_k : Matrix (Fin Gk) (Fin L) ℂ) (x_MC : Fin L → ℂ)
    (z_k : Fin Gk → ℂ) :
    userRxSignal H_k x_MC z_k = H_k *ᵥ x_MC + z_k := rfl

/-- Portion of `H_k x_MC` known to user `k` via its local cache, comprising all streams of
users `k'' ∈ K_MC \ {k}` whose subfile index `P k'' j` contains `k`. -/
def userCachedInterference {K L Gk : ℕ} (K_MC : Finset (Fin K)) {β : Fin K → ℕ}
    (P : ∀ k'', Fin (β k'') → Finset (Fin K)) (k : Fin K)
    (H_k : Matrix (Fin Gk) (Fin L) ℂ) (sym : ∀ k'', Fin (β k'') → ℂ)
    (w : ∀ k'', Fin (β k'') → Fin L → ℂ) : Fin Gk → ℂ :=
  ∑ k'' ∈ K_MC.erase k,
    ∑ j ∈ (Finset.univ : Finset (Fin (β k''))).filter (fun j ↦ k ∈ P k'' j),
      H_k *ᵥ (sym k'' j • w k'' j)

/-- Definition lemma for `userCachedInterference`. -/
theorem userCachedInterference_def {K L Gk : ℕ} (K_MC : Finset (Fin K)) {β : Fin K → ℕ}
    (P : ∀ k'', Fin (β k'') → Finset (Fin K)) (k : Fin K)
    (H_k : Matrix (Fin Gk) (Fin L) ℂ) (sym : ∀ k'', Fin (β k'') → ℂ)
    (w : ∀ k'', Fin (β k'') → Fin L → ℂ) :
    userCachedInterference K_MC P k H_k sym w =
      ∑ k'' ∈ K_MC.erase k,
        ∑ j ∈ (Finset.univ : Finset (Fin (β k''))).filter (fun j ↦ k ∈ P k'' j),
          H_k *ᵥ (sym k'' j • w k'' j) := rfl

/-- Transmit beamforming matrix `W_k ∈ ℂ^{L × β_k}` whose columns are the vectors `w k j`. -/
def txBeamformerMatrix {L m : ℕ} (w : Fin m → Fin L → ℂ) : Matrix (Fin L) (Fin m) ℂ :=
  Matrix.of fun r j ↦ w j r

/-- Definition lemma for `txBeamformerMatrix`. -/
theorem txBeamformerMatrix_def {L m : ℕ} (w : Fin m → Fin L → ℂ) :
    txBeamformerMatrix w = Matrix.of fun r j ↦ w j r := rfl

/-- Entrywise evaluation of `txBeamformerMatrix`. -/
@[simp]
theorem txBeamformerMatrix_apply {L m : ℕ} (w : Fin m → Fin L → ℂ) (r : Fin L) (j : Fin m) :
    txBeamformerMatrix w r j = w j r := rfl

/-- Matrix-vector product `W_k *ᵥ s` equals the linear combination `∑ j, s j • w j`. -/
theorem txBeamformerMatrix_mulVec {L m : ℕ} (w : Fin m → Fin L → ℂ) (s : Fin m → ℂ) :
    txBeamformerMatrix w *ᵥ s = ∑ j : Fin m, s j • w j := by
  ext r
  simp only [Matrix.mulVec, dotProduct, txBeamformerMatrix_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Interference-nulling and cache-cancellation identity: after user `k ∈ K_MC` cancels cached
interference from its received signal and applies `(U k)ᴴ`, every remaining inter-stream term
from `k'' ≠ k` is zero-forced by `w k'' j ∈ Null(barH_{P k'' j, k''})`, leaving only the
intended effective signal `(U k)ᴴ H_k W_k *ᵥ sym k` plus filtered noise `(U k)ᴴ *ᵥ z_k`. -/
theorem phantom_interference_nulling {K L : ℕ} {G β : Fin K → ℕ}
    (K_MC : Finset (Fin K)) (P : ∀ k'', Fin (β k'') → Finset (Fin K)) (k : Fin K)
    (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (U : ∀ k', Matrix (Fin (G k')) (Fin (β k')) ℂ)
    (sym : ∀ k'', Fin (β k'') → ℂ) (w : ∀ k'', Fin (β k'') → Fin L → ℂ)
    (z_k : Fin (G k) → ℂ) (hk : k ∈ K_MC)
    (hw : ∀ k'' ∈ K_MC, ∀ j, w k'' j ∈ beamformerNullspace K_MC (P k'' j) k'' H U) :
    (U k)ᴴ *ᵥ
        (userRxSignal (H k) (phantomTxSignal K_MC β sym w) z_k -
          userCachedInterference K_MC P k (H k) sym w) =
      ((U k)ᴴ * H k * txBeamformerMatrix (w k)) *ᵥ sym k + (U k)ᴴ *ᵥ z_k := by
  have hmulSum :
      H k *ᵥ phantomTxSignal K_MC β sym w =
        ∑ k'' ∈ K_MC, ∑ j : Fin (β k''), H k *ᵥ (sym k'' j • w k'' j) := by
    rw [phantomTxSignal_def, ← Matrix.mulVecLin_apply, map_sum]
    refine Finset.sum_congr rfl fun k'' _ ↦ ?_
    rw [map_sum]
    simp only [Matrix.mulVecLin_apply]
  have hsplit :
      H k *ᵥ phantomTxSignal K_MC β sym w - userCachedInterference K_MC P k (H k) sym w =
        (∑ j : Fin (β k), H k *ᵥ (sym k j • w k j)) +
          ∑ k'' ∈ K_MC.erase k,
            ∑ j ∈ (Finset.univ : Finset (Fin (β k''))).filter (fun j ↦ k ∉ P k'' j),
              H k *ᵥ (sym k'' j • w k'' j) := by
    rw [hmulSum, userCachedInterference_def, ← Finset.add_sum_erase K_MC _ hk]
    have hinner :
        ∑ k'' ∈ K_MC.erase k, (∑ j : Fin (β k''), H k *ᵥ (sym k'' j • w k'' j)) =
          (∑ k'' ∈ K_MC.erase k,
            ∑ j ∈ (Finset.univ : Finset (Fin (β k''))).filter (fun j ↦ k ∈ P k'' j),
              H k *ᵥ (sym k'' j • w k'' j)) +
            ∑ k'' ∈ K_MC.erase k,
              ∑ j ∈ (Finset.univ : Finset (Fin (β k''))).filter (fun j ↦ k ∉ P k'' j),
                H k *ᵥ (sym k'' j • w k'' j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k'' _ ↦ ?_
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ k ∈ P k'' j) _).symm
    rw [hinner]
    abel
  have hrx_sub :
      userRxSignal (H k) (phantomTxSignal K_MC β sym w) z_k -
          userCachedInterference K_MC P k (H k) sym w =
        ((∑ j : Fin (β k), H k *ᵥ (sym k j • w k j)) +
          ∑ k'' ∈ K_MC.erase k,
            ∑ j ∈ (Finset.univ : Finset (Fin (β k''))).filter (fun j ↦ k ∉ P k'' j),
              H k *ᵥ (sym k'' j • w k'' j)) + z_k := by
    rw [userRxSignal_def, ← hsplit]
    abel
  rw [hrx_sub, ← Matrix.mulVecLin_apply, map_add, map_add]
  have hnull :
      (U k)ᴴ.mulVecLin
          (∑ k'' ∈ K_MC.erase k,
            ∑ j ∈ (Finset.univ : Finset (Fin (β k''))).filter (fun j ↦ k ∉ P k'' j),
              H k *ᵥ (sym k'' j • w k'' j)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun k'' hk'' ↦ ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hk''_mem : k'' ∈ K_MC := Finset.mem_of_mem_erase hk''
    have hk_ne : k ≠ k'' := (Finset.ne_of_mem_erase hk'').symm
    have hnot : k ∉ P k'' j := (Finset.mem_filter.mp hj).2
    have hk_intf : k ∈ interferingUsers K_MC (P k'' j) k'' :=
      mem_interferingUsers_iff.mpr ⟨hk, hk_ne, hnot⟩
    have hzero : (U k)ᴴ *ᵥ (H k *ᵥ w k'' j) = 0 :=
      (mem_beamformerNullspace_iff K_MC (P k'' j) k'' H U (w k'' j)).mp (hw k'' hk''_mem j) k
        hk_intf
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_smul, hzero, smul_zero]
  have hsig :
      (U k)ᴴ.mulVecLin (∑ j : Fin (β k), H k *ᵥ (sym k j • w k j)) =
        ((U k)ᴴ * H k * txBeamformerMatrix (w k)) *ᵥ sym k := by
    have hlin : (∑ j : Fin (β k), H k *ᵥ (sym k j • w k j)) =
        H k *ᵥ (txBeamformerMatrix (w k) *ᵥ sym k) := by
      rw [txBeamformerMatrix_mulVec, ← Matrix.mulVecLin_apply, map_sum]
      rfl
    rw [Matrix.mulVecLin_apply, hlin, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  rw [hsig, hnull, add_zero, Matrix.mulVecLin_apply]

/-- Linear decodability of multicast transmissions: whenever the effective channel matrix
`E = (U k)ᴴ * H k * txBeamformerMatrix (w k)` is invertible and every beamformer `w k'' j` lies
in `Null(barH_{P k'' j, k''})`, applying `E⁻¹` to the cache-cancelled received signal recovers
`sym k` up to the filtered noise term `E⁻¹ *ᵥ ((U k)ᴴ *ᵥ z_k)`. -/
theorem phantom_linear_decodability {K L : ℕ} {G β : Fin K → ℕ}
    (K_MC : Finset (Fin K)) (P : ∀ k'', Fin (β k'') → Finset (Fin K)) (k : Fin K)
    (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (U : ∀ k', Matrix (Fin (G k')) (Fin (β k')) ℂ)
    (sym : ∀ k'', Fin (β k'') → ℂ) (w : ∀ k'', Fin (β k'') → Fin L → ℂ)
    (z_k : Fin (G k) → ℂ) (hk : k ∈ K_MC)
    (hw : ∀ k'' ∈ K_MC, ∀ j, w k'' j ∈ beamformerNullspace K_MC (P k'' j) k'' H U)
    (hunit : IsUnit ((U k)ᴴ * H k * txBeamformerMatrix (w k))) :
    ((U k)ᴴ * H k * txBeamformerMatrix (w k))⁻¹ *ᵥ
        ((U k)ᴴ *ᵥ
          (userRxSignal (H k) (phantomTxSignal K_MC β sym w) z_k -
            userCachedInterference K_MC P k (H k) sym w)) =
      sym k + ((U k)ᴴ * H k * txBeamformerMatrix (w k))⁻¹ *ᵥ ((U k)ᴴ *ᵥ z_k) := by
  rw [phantom_interference_nulling K_MC P k H U sym w z_k hk hw,
    ← Matrix.mulVecLin_apply, map_add, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
    Matrix.one_mulVec]

/-- Noiseless specialization of `phantom_linear_decodability`: with `z_k = 0`, linear decoding
recovers `sym k` identically. -/
theorem phantom_linear_decodability_noiseless {K L : ℕ} {G β : Fin K → ℕ}
    (K_MC : Finset (Fin K)) (P : ∀ k'', Fin (β k'') → Finset (Fin K)) (k : Fin K)
    (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (U : ∀ k', Matrix (Fin (G k')) (Fin (β k')) ℂ)
    (sym : ∀ k'', Fin (β k'') → ℂ) (w : ∀ k'', Fin (β k'') → Fin L → ℂ)
    (hk : k ∈ K_MC)
    (hw : ∀ k'' ∈ K_MC, ∀ j, w k'' j ∈ beamformerNullspace K_MC (P k'' j) k'' H U)
    (hunit : IsUnit ((U k)ᴴ * H k * txBeamformerMatrix (w k))) :
    ((U k)ᴴ * H k * txBeamformerMatrix (w k))⁻¹ *ᵥ
        ((U k)ᴴ *ᵥ
          (userRxSignal (H k) (phantomTxSignal K_MC β sym w) 0 -
            userCachedInterference K_MC P k (H k) sym w)) =
      sym k := by
  rw [phantom_linear_decodability K_MC P k H U sym w 0 hk hw hunit,
    Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]

/-- Necessary receive-antenna condition: invertibility of the effective channel matrix
`(U k)ᴴ * H k * txBeamformerMatrix (w k)` implies `β k ≤ G k`. -/
theorem isUnit_effectiveChannel_implies_le_rx {L Gk βk : ℕ}
    (H_k : Matrix (Fin Gk) (Fin L) ℂ) (U_k : Matrix (Fin Gk) (Fin βk) ℂ)
    (w_k : Fin βk → Fin L → ℂ)
    (hunit : IsUnit (U_kᴴ * H_k * txBeamformerMatrix w_k)) :
    βk ≤ Gk := by
  have hinj_eff : Function.Injective (U_kᴴ * H_k * txBeamformerMatrix w_k).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hinj_right : Function.Injective (H_k * txBeamformerMatrix w_k).mulVecLin := by
    intro v₁ v₂ hv
    apply hinj_eff
    have hv' : (H_k * txBeamformerMatrix w_k) *ᵥ v₁ = (H_k * txBeamformerMatrix w_k) *ᵥ v₂ :=
      hv
    change (U_kᴴ * H_k * txBeamformerMatrix w_k) *ᵥ v₁ =
      (U_kᴴ * H_k * txBeamformerMatrix w_k) *ᵥ v₂
    rw [Matrix.mul_assoc]
    calc
      (U_kᴴ * (H_k * txBeamformerMatrix w_k)) *ᵥ v₁
          = U_kᴴ *ᵥ ((H_k * txBeamformerMatrix w_k) *ᵥ v₁) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = U_kᴴ *ᵥ ((H_k * txBeamformerMatrix w_k) *ᵥ v₂) := congrArg (U_kᴴ *ᵥ ·) hv'
      _ = (U_kᴴ * (H_k * txBeamformerMatrix w_k)) *ᵥ v₂ := Matrix.mulVec_mulVec _ _ _
  have hrng := LinearMap.finrank_range_of_inj hinj_right
  have hle := Submodule.finrank_le (LinearMap.range (H_k * txBeamformerMatrix w_k).mulVecLin)
  rw [Module.finrank_fin_fun] at hrng hle
  exact hrng.symm.trans_le hle

/-- Effective `β_k × β_k` MIMO channel matrix `(U_k)ᴴ * H_k * txBeamformerMatrix w_k`. -/
def effectiveMimoChannel {L Gk βk : ℕ} (H_k : Matrix (Fin Gk) (Fin L) ℂ)
    (U_k : Matrix (Fin Gk) (Fin βk) ℂ) (w_k : Fin βk → Fin L → ℂ) :
    Matrix (Fin βk) (Fin βk) ℂ :=
  U_kᴴ * H_k * txBeamformerMatrix w_k

/-- Definition lemma for `effectiveMimoChannel`. -/
theorem effectiveMimoChannel_def {L Gk βk : ℕ} (H_k : Matrix (Fin Gk) (Fin L) ℂ)
    (U_k : Matrix (Fin Gk) (Fin βk) ℂ) (w_k : Fin βk → Fin L → ℂ) :
    effectiveMimoChannel H_k U_k w_k = U_kᴴ * H_k * txBeamformerMatrix w_k := rfl

/-- Exact linear-algebraic characterization of effective MIMO channel invertibility:
`effectiveMimoChannel H_k U_k w_k` is invertible iff the `β_k` projected spatial signatures
`j ↦ U_kᴴ *ᵥ (H_k *ᵥ w_k j)` are linearly independent over `ℂ`. -/
theorem isUnit_effectiveMimoChannel_iff_linearIndependent {L Gk βk : ℕ}
    (H_k : Matrix (Fin Gk) (Fin L) ℂ) (U_k : Matrix (Fin Gk) (Fin βk) ℂ)
    (w_k : Fin βk → Fin L → ℂ) :
    IsUnit (effectiveMimoChannel H_k U_k w_k) ↔
      LinearIndependent ℂ (fun j : Fin βk ↦ U_kᴴ *ᵥ (H_k *ᵥ w_k j)) := by
  have hmul : ∀ g : Fin βk → ℂ,
      effectiveMimoChannel H_k U_k w_k *ᵥ g =
        ∑ j : Fin βk, g j • (U_kᴴ *ᵥ (H_k *ᵥ w_k j)) := by
    intro g
    rw [effectiveMimoChannel_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, txBeamformerMatrix_mulVec,
      ← Matrix.mulVecLin_apply H_k, map_sum, ← Matrix.mulVecLin_apply U_kᴴ, map_sum]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul]
  rw [← Matrix.mulVec_injective_iff_isUnit, Fintype.linearIndependent_iff]
  constructor
  · intro hinj g hg j
    have hg0 : g = 0 := hinj (by rw [hmul, hg, Matrix.mulVec_zero])
    exact congrFun hg0 j
  · intro hli g₁ g₂ heq
    ext j
    have hsub : effectiveMimoChannel H_k U_k w_k *ᵥ (g₁ - g₂) = 0 := by
      rw [Matrix.mulVec_sub, heq, sub_self]
    rw [hmul] at hsub
    exact sub_eq_zero.mp (hli (g₁ - g₂) hsub j)

/-- Unconditional nullspace beamformer construction: for any `PhantomFeasible` parameters, any
multicast group `K_MC` of size `Ωhat`, any channels `H` and receive combiners `U`, and any per-user
stream-removal embeddings `dropEmbed`, there exist transmit beamformers `w` such that:
1. every beamformer `w k'' j` (`k'' ∈ K_MC`) lies in `beamformerNullspace K_MC (P k'' j) k'' H U`;
2. within every subfile index `P₀`, all beamformers of user `k''` assigned to `P₀` are linearly
   independent over `ℂ`;
3. every user satisfies `β k ≤ G k`; and
4. at every user `k ∈ K_MC`, cache cancellation plus `(U k)ᴴ` completely eliminates all uncached
   inter-user interference, leaving `effectiveMimoChannel (H k) (U k) (w k) *ᵥ sym k` plus
   `(U k)ᴴ *ᵥ z_k`. -/
theorem exists_phantom_nullspace_beamformers {K L Ghat t Ωhat βhat : ℕ} {G : Fin K → ℕ}
    (K_MC : Finset (Fin K))
    (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (U : ∀ k', Matrix (Fin (G k')) (Fin (phantomStreams βhat (G k'))) ℂ)
    (hfeas : PhantomFeasible L Ghat t Ωhat βhat) (hcard : K_MC.card = Ωhat)
    (dropEmbed : ∀ k'', Fin (phantomStreams βhat (G k'')) ↪ Fin βhat) :
    let β : Fin K → ℕ := fun k' ↦ phantomStreams βhat (G k')
    let P : ∀ k'', Fin (β k'') → Finset (Fin K) := fun k'' ↦
      if hk'' : k'' ∈ K_MC then
        removedSubfileAssign (balancedSubfileAssign K_MC t Ωhat βhat k'' hfeas.1 hk'' hcard)
          (dropEmbed k'')
      else fun _ ↦ ∅
    ∃ w : ∀ k'', Fin (β k'') → Fin L → ℂ,
      (∀ k'' ∈ K_MC, ∀ j, w k'' j ∈ beamformerNullspace K_MC (P k'' j) k'' H U) ∧
        (∀ k'' ∈ K_MC, ∀ P₀ : Finset (Fin K),
          LinearIndependent ℂ (fun j : {j : Fin (β k'') // P k'' j = P₀} ↦ w k'' j.1)) ∧
        (∀ k ∈ K_MC, β k ≤ G k) ∧
        (∀ k ∈ K_MC, ∀ (sym : ∀ k'', Fin (β k'') → ℂ) (z_k : Fin (G k) → ℂ),
          (U k)ᴴ *ᵥ
              (userRxSignal (H k) (phantomTxSignal K_MC β sym w) z_k -
                userCachedInterference K_MC P k (H k) sym w) =
            effectiveMimoChannel (H k) (U k) (w k) *ᵥ sym k + (U k)ᴴ *ᵥ z_k) := by
  intro β P
  have hβ_le : ∀ k' ∈ K_MC, β k' ≤ βhat := fun k' _ ↦ by
    dsimp only [β]; rw [phantomStreams_def]; exact min_le_right _ _
  have hex : ∀ (k'' : Fin K) (hk'' : k'' ∈ K_MC) (P₀ : Finset (Fin K)),
      ∃ v : Fin (subpacketMultiplicity (P k'') P₀) → (Fin L → ℂ),
        (∀ i, v i ∈ beamformerNullspace K_MC P₀ k'' H U) ∧ LinearIndependent ℂ v := by
    intro k'' hk'' P₀
    have hPk : P k'' = removedSubfileAssign
        (balancedSubfileAssign K_MC t Ωhat βhat k'' hfeas.1 hk'' hcard) (dropEmbed k'') := by
      simp only [P, hk'', ↓reduceDIte]
    rw [hPk]
    exact exists_linearIndependent_in_beamformerNullspace H U hfeas hk'' hcard hβ_le
      (dropEmbed k'') P₀
  choose v hv_mem hv_li using hex
  let S : ∀ (k'' : Fin K), Finset (Fin K) → Finset (Fin (β k'')) :=
    fun k'' Q ↦ Finset.univ.filter (fun j : Fin (β k'') ↦ P k'' j = Q)
  let eqv : ∀ (k'' : Fin K) (Q : Finset (Fin K)),
      ↥(S k'' Q) ≃ Fin (subpacketMultiplicity (P k'') Q) :=
    fun k'' Q ↦ (S k'' Q).equivFinOfCardEq (subpacketMultiplicity_def (P k'') Q).symm
  let w : ∀ k'', Fin (β k'') → Fin L → ℂ := fun k'' j ↦
    if hk'' : k'' ∈ K_MC then
      v k'' hk'' (P k'' j)
        (eqv k'' (P k'' j) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩)
    else 0
  have hw_null : ∀ k'' ∈ K_MC, ∀ j, w k'' j ∈ beamformerNullspace K_MC (P k'' j) k'' H U := by
    intro k'' hk'' j
    simp only [w, hk'', ↓reduceDIte]
    exact hv_mem k'' hk'' (P k'' j) _
  refine ⟨w, hw_null, ?_, ?_, ?_⟩
  · intro k'' hk'' P₀
    have hval : ∀ (Q₁ Q₂ : Finset (Fin K)) (_ : Q₁ = Q₂) (x : Fin (β k''))
        (hx₁ : x ∈ S k'' Q₁) (hx₂ : x ∈ S k'' Q₂),
        v k'' hk'' Q₁ (eqv k'' Q₁ ⟨x, hx₁⟩) = v k'' hk'' Q₂ (eqv k'' Q₂ ⟨x, hx₂⟩) := by
      rintro Q _ rfl x _ _
      rfl
    let idxMap : {j : Fin (β k'') // P k'' j = P₀} → Fin (subpacketMultiplicity (P k'') P₀) :=
      fun j ↦ eqv k'' P₀ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, j.2⟩⟩
    have hinj : Function.Injective idxMap := by
      intro j₁ j₂ heq
      have hsub := (eqv k'' P₀).injective heq
      exact Subtype.ext (congrArg (fun x : ↥(S k'' P₀) ↦ x.1) hsub)
    have hfun : (fun j : {j : Fin (β k'') // P k'' j = P₀} ↦ w k'' j.1) =
        (v k'' hk'' P₀) ∘ idxMap := by
      ext ⟨j₀, hj₀⟩ r
      simp only [w, hk'', ↓reduceDIte, Function.comp_apply, idxMap]
      exact congrFun (hval (P k'' j₀) P₀ hj₀ j₀
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, rfl⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩)) r
    rw [hfun]
    exact (hv_li k'' hk'' P₀).comp idxMap hinj
  · intro k _
    dsimp only [β]; rw [phantomStreams_def]; exact min_le_left _ _
  · intro k hk sym z_k
    rw [effectiveMimoChannel_def]
    exact phantom_interference_nulling K_MC P k H U sym w z_k hk hw_null

/-- Multicast interference-nulling and per-subfile nullspace capacity under subpacket removal:
for any `PhantomFeasible` parameters, any multicast subset `K_MC` of size `Ωhat`, any channels `H`
and receive combiners `U`, and any removal of `βhat - β k` subpackets per user via `dropEmbed`
(`β k = min (G k) βhat`), every user `k ∈ K_MC` satisfies `β k ≤ G k`, every subfile index `P₀` has
multiplicity `θ_{k, P₀} ≤ finrank ℂ Null(barH_{P₀, k})`, and there exist transmit beamformers `w`
in `beamformerNullspace` that are linearly independent within every subfile index `P₀` and cancel
all uncached inter-user interference across `K_MC`. -/
theorem phantom_theorem1 {K L Ghat t Ωhat βhat : ℕ} {G : Fin K → ℕ}
    (K_MC : Finset (Fin K))
    (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (U : ∀ k', Matrix (Fin (G k')) (Fin (phantomStreams βhat (G k'))) ℂ)
    (hfeas : PhantomFeasible L Ghat t Ωhat βhat) (hcard : K_MC.card = Ωhat)
    (dropEmbed : ∀ k'', Fin (phantomStreams βhat (G k'')) ↪ Fin βhat) :
    let β : Fin K → ℕ := fun k' ↦ phantomStreams βhat (G k')
    let P : ∀ k'', Fin (β k'') → Finset (Fin K) := fun k'' ↦
      if hk'' : k'' ∈ K_MC then
        removedSubfileAssign (balancedSubfileAssign K_MC t Ωhat βhat k'' hfeas.1 hk'' hcard)
          (dropEmbed k'')
      else fun _ ↦ ∅
    (∀ k ∈ K_MC, β k ≤ G k) ∧
      (∀ k ∈ K_MC, ∀ P₀ : Finset (Fin K),
        subpacketMultiplicity (P k) P₀ ≤
          Module.finrank ℂ (beamformerNullspace K_MC P₀ k H U)) ∧
      ∃ w : ∀ k'', Fin (β k'') → Fin L → ℂ,
        (∀ k'' ∈ K_MC, ∀ j, w k'' j ∈ beamformerNullspace K_MC (P k'' j) k'' H U) ∧
          (∀ k'' ∈ K_MC, ∀ P₀ : Finset (Fin K),
            LinearIndependent ℂ (fun j : {j : Fin (β k'') // P k'' j = P₀} ↦ w k'' j.1)) ∧
          (∀ k ∈ K_MC, ∀ (sym : ∀ k'', Fin (β k'') → ℂ) (z_k : Fin (G k) → ℂ),
            (U k)ᴴ *ᵥ
                (userRxSignal (H k) (phantomTxSignal K_MC β sym w) z_k -
                  userCachedInterference K_MC P k (H k) sym w) =
              effectiveMimoChannel (H k) (U k) (w k) *ᵥ sym k + (U k)ᴴ *ᵥ z_k) := by
  intro β P
  have hβ_le : ∀ k' ∈ K_MC, β k' ≤ βhat := fun k' _ ↦ by
    dsimp only [β]; rw [phantomStreams_def]; exact min_le_right _ _
  obtain ⟨w, hw_null, hw_li, hβG, hnull⟩ :=
    exists_phantom_nullspace_beamformers K_MC H U hfeas hcard dropEmbed
  refine ⟨hβG, ?_, w, hw_null, hw_li, hnull⟩
  intro k hk P₀
  have hPk : P k = removedSubfileAssign
      (balancedSubfileAssign K_MC t Ωhat βhat k hfeas.1 hk hcard) (dropEmbed k) := by
    simp only [P, hk, ↓reduceDIte]
  rw [hPk]
  exact phantom_nullspace_capacity H U hfeas hk hcard hβ_le (dropEmbed k) P₀

/-! ### Constructive Non-Vacuous Realizations -/

private lemma rectId_conjTranspose_mulVec {G β : ℕ} (hβG : β ≤ G) (v : Fin G → ℂ)
    (r : Fin β) :
    ((Matrix.of fun (a : Fin G) (b : Fin β) ↦ if a.1 = b.1 then (1 : ℂ) else 0)ᴴ *ᵥ v) r =
      v ⟨r.1, lt_of_lt_of_le r.2 hβG⟩ := by
  let rG : Fin G := ⟨r.1, lt_of_lt_of_le r.2 hβG⟩
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single rG]
  · simp [Matrix.conjTranspose_apply, Matrix.of_apply, rG]
  · intro b _ hb
    have hne : b.1 ≠ r.1 := fun h ↦ hb (Fin.ext h)
    simp [Matrix.conjTranspose_apply, Matrix.of_apply, hne]
  · intro hnot
    exact absurd (Finset.mem_univ rG) hnot

private lemma rectId_conjTranspose_mul_apply {G β L : ℕ} (hβG : β ≤ G)
    (A : Matrix (Fin G) (Fin L) ℂ) (r : Fin β) (c : Fin L) :
    ((Matrix.of fun (a : Fin G) (b : Fin β) ↦ if a.1 = b.1 then (1 : ℂ) else 0)ᴴ * A) r c =
      A ⟨r.1, lt_of_lt_of_le r.2 hβG⟩ c := by
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
    rectId_conjTranspose_mulVec hβG (fun b ↦ A b c) r

/-- Constructive zero-interference realization (`Ωhat = t + 1`): for every `K, L, t, βhat, Ghat`
satisfying `PhantomFeasible L Ghat t (t + 1) βhat`, every receive antenna profile `G` with
`β k = phantomStreams βhat (G k)`, and any `(t + 1)`-user multicast subset `K_MC`, there exist
explicit packet indices `P`, channels `H`, combiners `U`, and nullspace beamformers `w` whose
effective channel `(U k)ᴴ * H k * W_k` equals `1` for every `k ∈ K_MC`. -/
theorem exists_linearly_decodable_zeroIntf_realization
    (K L t βhat Ghat : ℕ) (hfeas : PhantomFeasible L Ghat t (t + 1) βhat)
    (G : Fin K → ℕ) (K_MC : Finset (Fin K)) (hcard : K_MC.card = t + 1) :
    let β : Fin K → ℕ := fun k ↦ phantomStreams βhat (G k)
    ∃ (P : ∀ k, Fin (β k) → Finset (Fin K))
      (H : ∀ k, Matrix (Fin (G k)) (Fin L) ℂ)
      (U : ∀ k, Matrix (Fin (G k)) (Fin (β k)) ℂ)
      (w : ∀ k, Fin (β k) → Fin L → ℂ),
      (∀ k ∈ K_MC, ∀ j,
        P k j ∈ packetIndexSet K_MC t k ∧
          w k j ∈ beamformerNullspace K_MC (P k j) k H U) ∧
        (∀ k ∈ K_MC, effectiveMimoChannel (H k) (U k) (w k) = 1) := by
  intro β
  have hsym : SymMimoFeasible L Ghat t (t + 1) βhat :=
    (phantomFeasible_iff_symMimoFeasible le_rfl hfeas.2.1).mp hfeas
  have hβhatL : βhat ≤ L := symMimoFeasible_le_tx hsym
  let P : ∀ k, Fin (β k) → Finset (Fin K) := fun k j ↦
    if hk : k ∈ K_MC then balancedSubfileAssign K_MC t (t + 1) (β k) k le_rfl hk hcard j
    else ∅
  let H : ∀ k, Matrix (Fin (G k)) (Fin L) ℂ := fun _ ↦
    Matrix.of fun r c ↦ if r.1 = c.1 then (1 : ℂ) else 0
  let U : ∀ k, Matrix (Fin (G k)) (Fin (β k)) ℂ := fun _ ↦
    Matrix.of fun r j ↦ if r.1 = j.1 then (1 : ℂ) else 0
  let w : ∀ k, Fin (β k) → Fin L → ℂ := fun _ j c ↦ if j.1 = c.1 then (1 : ℂ) else 0
  refine ⟨P, H, U, w, ?_, ?_⟩
  · intro k hk j
    have hPmem : P k j ∈ packetIndexSet K_MC t k := by
      simp only [P, hk, ↓reduceDIte]
      exact balancedSubfileAssign_mem K_MC t (t + 1) (β k) k le_rfl hk hcard j
    refine ⟨hPmem, ?_⟩
    rw [mem_beamformerNullspace_iff]
    intro k' hk'
    have hP' := mem_packetIndexSet_iff.mp hPmem
    have hcard_zero : (interferingUsers K_MC (P k j) k).card = 0 := by
      rw [card_interferingUsers hk hP'.1 hcard hP'.2]; omega
    have hempty : interferingUsers K_MC (P k j) k = ∅ := Finset.card_eq_zero.mp hcard_zero
    rw [hempty] at hk'
    exact absurd hk' (Finset.notMem_empty k')
  · intro k _
    have hβG : β k ≤ G k := by dsimp only [β]; rw [phantomStreams_def]; exact min_le_left _ _
    have hβL : β k ≤ L := by
      dsimp only [β]; rw [phantomStreams_def]
      exact le_trans (min_le_right (G k) βhat) hβhatL
    rw [effectiveMimoChannel_def]
    ext i j
    rw [Matrix.mul_apply]
    let jL : Fin L := ⟨j.1, lt_of_lt_of_le j.2 hβL⟩
    rw [Finset.sum_eq_single jL]
    · have hUH := rectId_conjTranspose_mul_apply hβG (H k) i jL
      simpa [U, H, txBeamformerMatrix_apply, w, jL, Matrix.one_apply, Fin.ext_iff] using hUH
    · intro c _ hc
      have hne : j.1 ≠ c.1 := fun h ↦ hc (Fin.ext h.symm)
      simp only [txBeamformerMatrix_apply, w, hne, ↓reduceIte, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ jL) hnot

/-- Canonical `(t + 1)`-element multicast subset `{0, ..., t}` inside `Fin K`. -/
def canonicalZeroIntfSubset (K t : ℕ) (htK : t + 1 ≤ K) : Finset (Fin K) :=
  (Finset.univ : Finset (Fin (t + 1))).map ⟨Fin.castLE htK, Fin.castLE_injective htK⟩

/-- Cardinality of `canonicalZeroIntfSubset`. -/
@[simp]
theorem card_canonicalZeroIntfSubset (K t : ℕ) (htK : t + 1 ≤ K) :
    (canonicalZeroIntfSubset K t htK).card = t + 1 := by
  simp [canonicalZeroIntfSubset]

/-- Existence of a linearly decodable zero-interference realization whenever `t + 1 ≤ K`. -/
theorem exists_kMC_zeroIntf_realization
    (K L t βhat Ghat : ℕ) (htK : t + 1 ≤ K) (hfeas : PhantomFeasible L Ghat t (t + 1) βhat)
    (G : Fin K → ℕ) :
    let β : Fin K → ℕ := fun k ↦ phantomStreams βhat (G k)
    let K_MC := canonicalZeroIntfSubset K t htK
    ∃ (P : ∀ k, Fin (β k) → Finset (Fin K))
      (H : ∀ k, Matrix (Fin (G k)) (Fin L) ℂ)
      (U : ∀ k, Matrix (Fin (G k)) (Fin (β k)) ℂ)
      (w : ∀ k, Fin (β k) → Fin L → ℂ),
      (∀ k ∈ K_MC, ∀ j,
        P k j ∈ packetIndexSet K_MC t k ∧
          w k j ∈ beamformerNullspace K_MC (P k j) k H U) ∧
        (∀ k ∈ K_MC, effectiveMimoChannel (H k) (U k) (w k) = 1) :=
  exists_linearly_decodable_zeroIntf_realization K L t βhat Ghat hfeas G
    (canonicalZeroIntfSubset K t htK) (card_canonicalZeroIntfSubset K t htK)

/-- Constructive interfering asymmetric realization (`Ωhat = 3 > t + 1 = 2`): exhibits concrete
matrices `H`, `U`, and nullspace beamformers `w` for `K = 4`, `L = 3`, `t = 1`, `Ωhat = 3`,
`βhat = 2`, `Ghat = 2`, `G = ![1, 2, 2, 2]`, and `K_MC = {0, 1, 2}` (`β = ![1, 2, 2, 2]`),
where every stream in `K_MC` faces nonempty uncached interference and achieves noiseless linear
recovery of arbitrary symbols `sym` with `(U k)ᴴ * H k * W_k = 1`. -/
theorem exists_asymmetric_interfering_realization :
    let G : Fin 4 → ℕ := ![1, 2, 2, 2]
    let β : Fin 4 → ℕ := fun k ↦ phantomStreams 2 (G k)
    let K_MC : Finset (Fin 4) := {0, 1, 2}
    1 + 1 < 3 ∧ K_MC.card = 3 ∧ PhantomFeasible 3 2 1 3 2 ∧ G 0 < G 1 ∧
      ∃ (P : ∀ k, Fin (β k) → Finset (Fin 4))
        (H : ∀ k, Matrix (Fin (G k)) (Fin 3) ℂ)
        (U : ∀ k, Matrix (Fin (G k)) (Fin (β k)) ℂ)
        (w : ∀ k, Fin (β k) → Fin 3 → ℂ),
        (∀ k ∈ K_MC, ∀ j,
          P k j ∈ packetIndexSet K_MC 1 k ∧
            (interferingUsers K_MC (P k j) k).Nonempty ∧
            subpacketMultiplicity (P k) (P k j) ≤ 2 ⌈/⌉ Nat.choose (3 - 1) 1 ∧
            w k j ∈ beamformerNullspace K_MC (P k j) k H U) ∧
          (∀ k ∈ K_MC, effectiveMimoChannel (H k) (U k) (w k) = 1) ∧
          (∀ (sym : ∀ k'', Fin (β k'') → ℂ) (k : Fin 4), k ∈ K_MC →
            (effectiveMimoChannel (H k) (U k) (w k))⁻¹ *ᵥ
              ((U k)ᴴ *ᵥ
                (userRxSignal (H k) (phantomTxSignal K_MC β sym w) 0 -
                  userCachedInterference K_MC P k (H k) sym w)) = sym k) := by
  intro G β K_MC
  have hlt : 1 + 1 < 3 := by decide
  have hcard : K_MC.card = 3 := by decide
  have hfeas : PhantomFeasible 3 2 1 3 2 := by rw [phantomFeasible_def]; decide
  have hasym : G 0 < G 1 := by decide
  refine ⟨hlt, hcard, hfeas, hasym, ?_⟩
  let P : ∀ k, Fin (β k) → Finset (Fin 4) := fun k j ↦
    if k = 0 then {1}
    else if k = 1 then (if j.1 = 0 then {0} else {2})
    else if k = 2 then (if j.1 = 0 then {0} else {1})
    else {0}
  let H : ∀ k, Matrix (Fin (G k)) (Fin 3) ℂ := fun k ↦
    Matrix.of fun r c ↦
      if k = 0 then (if c.1 = 0 then 1 else 0)
      else if k = 1 then (if r.1 = c.1 then 1 else 0)
      else if k = 2 then (if (r.1 = 0 ∧ c.1 = 2) ∨ (r.1 = 1 ∧ c.1 = 1) then 1 else 0)
      else (if r.1 = c.1 then 1 else 0)
  let U : ∀ k, Matrix (Fin (G k)) (Fin (β k)) ℂ := fun _ ↦
    Matrix.of fun r j ↦ if r.1 = j.1 then 1 else 0
  let w : ∀ k, Fin (β k) → Fin 3 → ℂ := fun k j c ↦
    if k = 0 then (if c.1 = 0 then 1 else 0)
    else if k = 1 then (if c.1 = j.1 then 1 else 0)
    else if k = 2 then (if (j.1 = 0 ∧ c.1 = 2) ∨ (j.1 = 1 ∧ c.1 = 1) then 1 else 0)
    else 0
  have hβ_le : ∀ x : Fin 4, β x ≤ G x := fun x ↦ by
    dsimp only [β]; rw [phantomStreams_def]; exact min_le_left _ _
  have hβ_eq : ∀ x : Fin 4, β x = if x = 0 then 1 else 2 := fun x ↦ by
    dsimp only [β, G]; rw [phantomStreams_def]; fin_cases x <;> decide
  have hnull : ∀ k ∈ K_MC, ∀ j,
      P k j ∈ packetIndexSet K_MC 1 k ∧
        (interferingUsers K_MC (P k j) k).Nonempty ∧
        subpacketMultiplicity (P k) (P k j) ≤ 2 ⌈/⌉ Nat.choose (3 - 1) 1 ∧
        w k j ∈ beamformerNullspace K_MC (P k j) k H U := by
    intro k hk j
    have hk_mem : k = 0 ∨ k = 1 ∨ k = 2 := by
      dsimp only [K_MC] at hk
      fin_cases k <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr rfl) | exact absurd hk (by decide)
    rcases j with ⟨j, hj⟩
    have hj' : j < if k = 0 then 1 else 2 := by simpa [hβ_eq k] using hj
    have hPmem : P k ⟨j, hj⟩ ∈ packetIndexSet K_MC 1 k := by
      rcases hk_mem with rfl | rfl | rfl
      · change j < 1 at hj'; have hj0 : j = 0 := by omega
        subst hj0; simp [K_MC, P, packetIndexSet_def]
      · change j < 2 at hj'; interval_cases j <;> simp [K_MC, P, packetIndexSet_def]
      · change j < 2 at hj'; interval_cases j <;> simp [K_MC, P, packetIndexSet_def]
    have hintf : (interferingUsers K_MC (P k ⟨j, hj⟩) k).Nonempty := by
      rcases hk_mem with rfl | rfl | rfl
      · change j < 1 at hj'; have hj0 : j = 0 := by omega
        subst hj0; refine ⟨2, by simp [K_MC, P, interferingUsers_def]⟩
      · change j < 2 at hj'; interval_cases j
        · refine ⟨2, by simp [K_MC, P, interferingUsers_def]⟩
        · refine ⟨0, by simp [K_MC, P, interferingUsers_def]⟩
      · change j < 2 at hj'; interval_cases j
        · refine ⟨1, by simp [K_MC, P, interferingUsers_def]⟩
        · refine ⟨0, by simp [K_MC, P, interferingUsers_def]⟩
    have hmult :
        subpacketMultiplicity (P k) (P k ⟨j, hj⟩) ≤ 2 ⌈/⌉ Nat.choose (3 - 1) 1 := by
      have hceil : 2 ⌈/⌉ Nat.choose (3 - 1) 1 = 1 := by decide
      rw [hceil, subpacketMultiplicity_def, Finset.card_le_one]
      intro ⟨a, ha_lt⟩ ha ⟨b, hb_lt⟩ hb
      rw [Finset.mem_filter] at ha hb
      have ha' : a < if k = 0 then 1 else 2 := by simpa [hβ_eq k] using ha_lt
      have hb' : b < if k = 0 then 1 else 2 := by simpa [hβ_eq k] using hb_lt
      ext
      rcases hk_mem with rfl | rfl | rfl
      · change a < 1 at ha'; change b < 1 at hb'; dsimp only; omega
      · change a < 2 at ha'; change b < 2 at hb'
        have hPa := ha.2.trans hb.2.symm
        dsimp only [P] at hPa
        interval_cases a <;> interval_cases b <;> simp at hPa ⊢
      · change a < 2 at ha'; change b < 2 at hb'
        have hPa := ha.2.trans hb.2.symm
        dsimp only [P] at hPa
        interval_cases a <;> interval_cases b <;> simp at hPa ⊢
    refine ⟨hPmem, hintf, hmult, ?_⟩
    rw [mem_beamformerNullspace_iff]
    intro k' hk'
    ext ⟨r, hr⟩
    rw [rectId_conjTranspose_mulVec (hβ_le k') _ ⟨r, hr⟩]
    have hr' : r < if k' = 0 then 1 else 2 := by simpa [hβ_eq k'] using hr
    rw [interferingUsers_def] at hk'; dsimp only [K_MC, P] at hk'
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rcases hk_mem with rfl | rfl | rfl
    · change j < 1 at hj'; have hj0 : j = 0 := by omega
      subst hj0
      have hk2 : k' = 2 := by
        fin_cases k' <;> simp at hk' ⊢
      subst hk2; change r < 2 at hr'
      interval_cases r <;> fin_cases c <;> simp [H, w]
    · change j < 2 at hj'
      have hk_or : (j = 0 ∧ k' = 2) ∨ (j = 1 ∧ k' = 0) := by
        interval_cases j <;> fin_cases k' <;> simp at hk' ⊢
      rcases hk_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change r < 2 at hr'; interval_cases r <;> fin_cases c <;> simp [H, w]
      · change r < 1 at hr'; have hr0 : r = 0 := by omega
        subst hr0; fin_cases c <;> simp [H, w]
    · change j < 2 at hj'
      have hk_or : (j = 0 ∧ k' = 1) ∨ (j = 1 ∧ k' = 0) := by
        interval_cases j <;> fin_cases k' <;> simp at hk' ⊢
      rcases hk_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change r < 2 at hr'; interval_cases r <;> fin_cases c <;> simp [H, w]
      · change r < 1 at hr'; have hr0 : r = 0 := by omega
        subst hr0; fin_cases c <;> simp [H, w]
  have heff : ∀ k ∈ K_MC, effectiveMimoChannel (H k) (U k) (w k) = 1 := by
    intro k hk
    have hk_mem : k = 0 ∨ k = 1 ∨ k = 2 := by
      dsimp only [K_MC] at hk
      fin_cases k <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr rfl) | exact absurd hk (by decide)
    rw [effectiveMimoChannel_def]
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Fin.ext_iff]
    have hi' : i < if k = 0 then 1 else 2 := by simpa [hβ_eq k] using hi
    have hj' : j < if k = 0 then 1 else 2 := by simpa [hβ_eq k] using hj
    have hsum : ∀ c : Fin 3,
        ((U k)ᴴ * H k) ⟨i, hi⟩ c = H k ⟨i, lt_of_lt_of_le hi (hβ_le k)⟩ c :=
      fun c ↦ rectId_conjTranspose_mul_apply (hβ_le k) (H k) ⟨i, hi⟩ c
    simp only [hsum, txBeamformerMatrix_apply]
    rw [Fin.sum_univ_three]
    rcases hk_mem with rfl | rfl | rfl
    · change i < 1 at hi'; change j < 1 at hj'
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0 hj0; simp [H, w]
    · change i < 2 at hi'; change j < 2 at hj'
      interval_cases i <;> interval_cases j <;> simp [H, w]
    · change i < 2 at hi'; change j < 2 at hj'
      interval_cases i <;> interval_cases j <;> simp [H, w]
  refine ⟨P, H, U, w, hnull, heff, ?_⟩
  intro sym k hk
  have hunit : IsUnit ((U k)ᴴ * H k * txBeamformerMatrix (w k)) := by
    rw [← effectiveMimoChannel_def, heff k hk]; exact isUnit_one
  rw [effectiveMimoChannel_def]
  exact phantom_linear_decodability_noiseless K_MC P k H U sym w hk
    (fun k'' hk'' j ↦ (hnull k'' hk'' j).2.2.2) hunit

/-- Unconditional zero-interference linear decodability for arbitrary full-row-rank channels
(`Ωhat = t + 1`): for any `PhantomFeasible L Ghat t (t + 1) βhat`, any `(t + 1)`-user multicast
subset `K_MC`, any per-user stream-removal embeddings `dropEmbed`, and any channel family `H`
whose served users have surjective linear maps `(H k).mulVecLin`, there exist receive combiners
`U` and nullspace transmit beamformers `w` achieving `effectiveMimoChannel (H k) (U k) (w k) = 1`
and exact zero-forcing symbol recovery at every `k ∈ K_MC`. -/
theorem exists_zeroIntf_surjective_realization {K L Ghat t βhat : ℕ} {G : Fin K → ℕ}
    (K_MC : Finset (Fin K))
    (H : ∀ k', Matrix (Fin (G k')) (Fin L) ℂ)
    (hfeas : PhantomFeasible L Ghat t (t + 1) βhat) (hcard : K_MC.card = t + 1)
    (dropEmbed : ∀ k'', Fin (phantomStreams βhat (G k'')) ↪ Fin βhat)
    (hsurj : ∀ k ∈ K_MC, Function.Surjective (H k).mulVecLin) :
    let β : Fin K → ℕ := fun k' ↦ phantomStreams βhat (G k')
    let P : ∀ k'', Fin (β k'') → Finset (Fin K) := fun k'' ↦
      if hk'' : k'' ∈ K_MC then
        removedSubfileAssign
          (balancedSubfileAssign K_MC t (t + 1) βhat k'' hfeas.1 hk'' hcard)
          (dropEmbed k'')
      else fun _ ↦ ∅
    ∃ (U : ∀ k', Matrix (Fin (G k')) (Fin (β k')) ℂ)
      (w : ∀ k'', Fin (β k'') → Fin L → ℂ),
      (∀ k ∈ K_MC, ∀ j,
        P k j ∈ packetIndexSet K_MC t k ∧
          w k j ∈ beamformerNullspace K_MC (P k j) k H U) ∧
        (∀ k ∈ K_MC, effectiveMimoChannel (H k) (U k) (w k) = 1) ∧
        (∀ k ∈ K_MC, ∀ (sym : ∀ k'', Fin (β k'') → ℂ) (z_k : Fin (G k) → ℂ),
          (effectiveMimoChannel (H k) (U k) (w k))⁻¹ *ᵥ
              ((U k)ᴴ *ᵥ
                (userRxSignal (H k) (phantomTxSignal K_MC β sym w) z_k -
                  userCachedInterference K_MC P k (H k) sym w)) =
            sym k + (U k)ᴴ *ᵥ z_k) := by
  intro β P
  have hβG : ∀ k', β k' ≤ G k' := fun k' ↦ by
    dsimp only [β]; rw [phantomStreams_def]; exact min_le_left _ _
  let U : ∀ k', Matrix (Fin (G k')) (Fin (β k')) ℂ := fun _ ↦
    Matrix.of fun r j ↦ if r.1 = j.1 then 1 else 0
  have hex : ∀ (k : Fin K) (_ : k ∈ K_MC) (j : Fin (β k)),
      ∃ v : Fin L → ℂ, H k *ᵥ v = fun r : Fin (G k) ↦ if r.1 = j.1 then 1 else 0 := by
    intro k hk j
    obtain ⟨v, hv⟩ := hsurj k hk (fun r : Fin (G k) ↦ if r.1 = j.1 then 1 else 0)
    exact ⟨v, by simpa [Matrix.mulVecLin_apply] using hv⟩
  choose v hv using hex
  let w : ∀ k'', Fin (β k'') → Fin L → ℂ := fun k'' j ↦
    if hk'' : k'' ∈ K_MC then v k'' hk'' j else 0
  have hnull : ∀ k ∈ K_MC, ∀ j,
      P k j ∈ packetIndexSet K_MC t k ∧
        w k j ∈ beamformerNullspace K_MC (P k j) k H U := by
    intro k hk j
    have hPmem : P k j ∈ packetIndexSet K_MC t k := by
      simp only [P, hk, ↓reduceDIte]
      exact removedSubfileAssign_mem
        (balancedSubfileAssign_mem K_MC t (t + 1) βhat k hfeas.1 hk hcard) (dropEmbed k) j
    refine ⟨hPmem, ?_⟩
    rw [mem_beamformerNullspace_iff]
    intro k' hk'
    have hP' := mem_packetIndexSet_iff.mp hPmem
    have hcard_zero : (interferingUsers K_MC (P k j) k).card = 0 := by
      rw [card_interferingUsers hk hP'.1 hcard hP'.2]; omega
    have hempty : interferingUsers K_MC (P k j) k = ∅ := Finset.card_eq_zero.mp hcard_zero
    rw [hempty] at hk'
    exact absurd hk' (Finset.notMem_empty k')
  have heff : ∀ k ∈ K_MC, effectiveMimoChannel (H k) (U k) (w k) = 1 := by
    intro k hk
    rw [effectiveMimoChannel_def, Matrix.mul_assoc]
    ext i j
    rw [rectId_conjTranspose_mul_apply (hβG k) (H k * txBeamformerMatrix (w k)) i j]
    have hcol : (H k * txBeamformerMatrix (w k)) ⟨i.1, lt_of_lt_of_le i.2 (hβG k)⟩ j =
        (H k *ᵥ w k j) ⟨i.1, lt_of_lt_of_le i.2 (hβG k)⟩ := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, txBeamformerMatrix_apply]
    have hw_eq : w k j = v k hk j := by simp [w, hk]
    rw [hcol, hw_eq, hv k hk j]
    simp [Matrix.one_apply, Fin.ext_iff]
  refine ⟨U, w, hnull, heff, ?_⟩
  intro k hk sym z_k
  have hunit : IsUnit ((U k)ᴴ * H k * txBeamformerMatrix (w k)) := by
    rw [← effectiveMimoChannel_def, heff k hk]; exact isUnit_one
  have hdec := phantom_linear_decodability K_MC P k H U sym w z_k hk
    (fun k'' hk'' j ↦ (hnull k'' hk'' j).2) hunit
  rw [← effectiveMimoChannel_def] at hdec
  rw [hdec, heff k hk, inv_one, Matrix.one_mulVec]

private lemma mulVec_eq_zero_of_isUnit_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hAB : IsUnit (A * B)) {v : Fin n → ℂ} (hv : A *ᵥ v = 0) : v = 0 := by
  have hdet_AB : IsUnit (A * B).det := (Matrix.isUnit_iff_isUnit_det (A * B)).mp hAB
  rw [Matrix.det_mul] at hdet_AB
  have hA : IsUnit A :=
    (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_of_mul_isUnit_left hdet_AB)
  exact Matrix.mulVec_injective_of_isUnit hA (by rw [hv, Matrix.mulVec_zero])

/-- Collinear full-row-rank counterexample in the interfering regime (`Ωhat = 3 > t + 1 = 2`):
on `K = 4`, `L = 3`, `t = 1`, `Ωhat = 3`, `βhat = 2`, `Ghat = 2`, `G = ![1, 2, 2, 2]`, and
`K_MC = {0, 1, 2}`, there exist channels `H` such that every user `k` has full row rank
(`Function.Surjective (H k).mulVecLin`), `PhantomFeasible 3 2 1 3 2` holds, yet for every subpacket
removal `dropEmbed` (and in fact for any packet-index assignment `P` with `P k j ∈ packetIndexSet`),
no receive combiners `U` and nullspace transmit beamformers `w` can make
`effectiveMimoChannel (H k) (U k) (w k)` invertible for all `k ∈ K_MC`. -/
theorem collinear_surjective_not_isUnit_effectiveMimoChannel :
    let G : Fin 4 → ℕ := ![1, 2, 2, 2]
    let β : Fin 4 → ℕ := fun k ↦ phantomStreams 2 (G k)
    let K_MC : Finset (Fin 4) := {0, 1, 2}
    let H : ∀ k, Matrix (Fin (G k)) (Fin 3) ℂ := fun _ ↦
      Matrix.of fun r c ↦ if r.1 = c.1 then 1 else 0
    1 + 1 < 3 ∧ K_MC.card = 3 ∧ PhantomFeasible 3 2 1 3 2 ∧
      (∀ k, 1 ≤ G k ∧ G k ≤ 2) ∧
      (∀ k, Function.Surjective (H k).mulVecLin) ∧
      (∀ (P : ∀ k, Fin (β k) → Finset (Fin 4)),
        (∀ k ∈ K_MC, ∀ j, P k j ∈ packetIndexSet K_MC 1 k) →
        ¬ ∃ (U : ∀ k, Matrix (Fin (G k)) (Fin (β k)) ℂ)
            (w : ∀ k, Fin (β k) → Fin 3 → ℂ),
            (∀ k'' ∈ K_MC, ∀ j, w k'' j ∈ beamformerNullspace K_MC (P k'' j) k'' H U) ∧
              (∀ k ∈ K_MC, IsUnit (effectiveMimoChannel (H k) (U k) (w k)))) ∧
      (∀ dropEmbed : ∀ k'', Fin (β k'') ↪ Fin 2,
        let P : ∀ k'', Fin (β k'') → Finset (Fin 4) := fun k'' ↦
          if hk'' : k'' ∈ K_MC then
            removedSubfileAssign
              (balancedSubfileAssign K_MC 1 3 2 k'' (by decide) hk'' (by decide))
              (dropEmbed k'')
          else fun _ ↦ ∅
        ¬ ∃ (U : ∀ k, Matrix (Fin (G k)) (Fin (β k)) ℂ)
            (w : ∀ k, Fin (β k) → Fin 3 → ℂ),
            (∀ k'' ∈ K_MC, ∀ j, w k'' j ∈ beamformerNullspace K_MC (P k'' j) k'' H U) ∧
              (∀ k ∈ K_MC, IsUnit (effectiveMimoChannel (H k) (U k) (w k)))) := by
  intro G β K_MC H
  have hlt : 1 + 1 < 3 := by decide
  have hcard : K_MC.card = 3 := by decide
  have hfeas : PhantomFeasible 3 2 1 3 2 := by rw [phantomFeasible_def]; decide
  have hGbnd : ∀ k : Fin 4, 1 ≤ G k ∧ G k ≤ 2 := fun k ↦ by
    dsimp only [G]; fin_cases k <;> decide
  have hsurj : ∀ k : Fin 4, Function.Surjective (H k).mulVecLin := by
    intro k y
    have hG3 : G k ≤ 3 := le_trans (hGbnd k).2 (by decide)
    refine ⟨fun c ↦ if hc : c.1 < G k then y ⟨c.1, hc⟩ else 0, ?_⟩
    ext r
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, H, Matrix.of_apply]
    let c₀ : Fin 3 := ⟨r.1, lt_of_lt_of_le r.2 hG3⟩
    rw [Finset.sum_eq_single c₀]
    · simp [c₀, r.2]
    · intro c _ hc
      have hne : r.1 ≠ c.1 := fun h ↦ hc (Fin.ext h.symm)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ c₀) hnot
  have hno : ∀ (P : ∀ k, Fin (β k) → Finset (Fin 4)),
      (∀ k ∈ K_MC, ∀ j, P k j ∈ packetIndexSet K_MC 1 k) →
      ¬ ∃ (U : ∀ k, Matrix (Fin (G k)) (Fin (β k)) ℂ)
          (w : ∀ k, Fin (β k) → Fin 3 → ℂ),
          (∀ k'' ∈ K_MC, ∀ j, w k'' j ∈ beamformerNullspace K_MC (P k'' j) k'' H U) ∧
            (∀ k ∈ K_MC, IsUnit (effectiveMimoChannel (H k) (U k) (w k))) := by
    intro P hP ⟨U, w, hw, hunit⟩
    let j₀ : Fin (β 0) := ⟨0, by dsimp only [β, G]; rw [phantomStreams_def]; decide⟩
    have hP0_mem : P 0 j₀ ∈ ({{1}, {2}} : Finset (Finset (Fin 4))) := by
      have hm := hP 0 (by decide) j₀
      have hset : packetIndexSet K_MC 1 0 = {{1}, {2}} := by
        dsimp only [K_MC]; rw [packetIndexSet_def]; decide
      rwa [hset] at hm
    have hw0_zero : w 0 j₀ 0 = 0 := by
      have hmem0 := hw 0 (by decide) j₀
      rw [mem_beamformerNullspace_iff] at hmem0
      rcases Finset.mem_insert.mp hP0_mem with hP1 | hP2
      · have hint2 : (2 : Fin 4) ∈ interferingUsers K_MC (P 0 j₀) 0 := by
          rw [hP1, interferingUsers_def]; decide
        have hnull2 := hmem0 2 hint2
        have hu2 : IsUnit ((U 2)ᴴ * (H 2 * txBeamformerMatrix (w 2))) := by
          have hu := hunit 2 (by decide)
          rwa [effectiveMimoChannel_def, Matrix.mul_assoc] at hu
        have hv2 : H 2 *ᵥ w 0 j₀ = 0 :=
          mulVec_eq_zero_of_isUnit_mul (U 2)ᴴ (H 2 * txBeamformerMatrix (w 2)) hu2 hnull2
        have hr0 := congrFun hv2 ⟨0, by decide⟩
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, H] using hr0
      · have hP2' : P 0 j₀ = {2} := Finset.mem_singleton.mp hP2
        have hint1 : (1 : Fin 4) ∈ interferingUsers K_MC (P 0 j₀) 0 := by
          rw [hP2', interferingUsers_def]; decide
        have hnull1 := hmem0 1 hint1
        have hu1 : IsUnit ((U 1)ᴴ * (H 1 * txBeamformerMatrix (w 1))) := by
          have hu := hunit 1 (by decide)
          rwa [effectiveMimoChannel_def, Matrix.mul_assoc] at hu
        have hv1 : H 1 *ᵥ w 0 j₀ = 0 :=
          mulVec_eq_zero_of_isUnit_mul (U 1)ᴴ (H 1 * txBeamformerMatrix (w 1)) hu1 hnull1
        have hr0 := congrFun hv1 ⟨0, by decide⟩
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, H] using hr0
    have heff0_zero : effectiveMimoChannel (H 0) (U 0) (w 0) = 0 := by
      have hHW0 : H 0 * txBeamformerMatrix (w 0) = 0 := by
        ext ⟨r, hr⟩ ⟨j, hj⟩
        have hr0 : r = 0 := by
          change r < 1 at hr; omega
        have hj0 : j = 0 := by
          change j < min 1 2 at hj; omega
        subst hr0 hj0
        have hj_eq : (⟨0, hj⟩ : Fin (β 0)) = j₀ := rfl
        rw [hj_eq, Matrix.mul_apply, Fin.sum_univ_three]
        simp [H, txBeamformerMatrix_apply, hw0_zero]
      rw [effectiveMimoChannel_def, Matrix.mul_assoc, hHW0, Matrix.mul_zero]
    have hu0 := hunit 0 (by decide)
    rw [heff0_zero] at hu0
    have hnt : Nontrivial (Matrix (Fin (β 0)) (Fin (β 0)) ℂ) := by
      have hne : (1 : Matrix (Fin (β 0)) (Fin (β 0)) ℂ) j₀ j₀ ≠
          (0 : Matrix (Fin (β 0)) (Fin (β 0)) ℂ) j₀ j₀ := by simp
      exact ⟨⟨1, 0, fun h ↦ hne (by rw [h])⟩⟩
    exact not_isUnit_zero hu0
  refine ⟨hlt, hcard, hfeas, hGbnd, hsurj, hno, ?_⟩
  intro dropEmbed
  refine hno _ fun k hk j ↦ ?_
  simp only [hk, ↓reduceDIte]
  exact removedSubfileAssign_mem
    (balancedSubfileAssign_mem K_MC 1 3 2 k (by decide) hk (by decide)) (dropEmbed k) j

end

end Papers.arxiv_2501_10854
