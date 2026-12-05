module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gómez Aíza, "The Ising model and
   random fields of scales", arXiv:2507.00071 (v1), https://arxiv.org/abs/2507.00071v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00071.Thermodynamics
public import Papers.arxiv_2507_00071.ScaleNetworks
public import Papers.arxiv_2507_00071.ScaleBalance

/-!
# Dedicated Simulation Controls, Subspace/Freeze Algorithms, and Restricted Glauber Dynamics

Formalization of the dedicated algorithmic controls and restricted Markov-chain dynamics from
`arXiv:2507.00071v1` (`RFS.tex`, Sections 3.6.1–3.6.5 and Section 3.7, lines 1483–1820), proved
under standard Lean axioms:

- Startup spin configurations, restricted Boltzmann–Gibbs distributions on `restrictedConfigs X F`,
  single-site product factorization, independent `Bernoulli(1/2)` specialization, and zero- and
  negative-temperature Dirac limits (§3.1, §3.6.1–3.6.2).
- Global and length-local `Subspace` / `Release Subspace` and `Freeze` / `Release Freeze`
  operators, finite-step stabilization of antitone and monotone chains, fixed-point saturation,
  and empty-set collapse (§3.6.3–3.6.4).
- First Symbol Rule spin configurations respecting active subsets and frozen regions (§3.6.5).
- Single-site spin flips on `restrictedConfigs X F`, restricted local energy differences, detailed
  balance for restricted Boltzmann distributions, and frozen-region external magnetic field
  spin counts (§3.7).

## Main declarations
- `startupSpinConfig`, `startupSpinConfig_mem_restrictedConfigs`, `restrictedEnergy`,
  `restrictedBoltzmann`, `isProbDist_restrictedBoltzmann`,
  `restrictedBoltzmann_singleSite_eq_prod`, `restrictedBoltzmann_singleSite_eq_prod_half`,
  `tendsto_restrictedBoltzmann_neg_atTop_of_unique_max`,
  `tendsto_restrictedBoltzmann_neg_atBot_of_unique_min`.
- `subspaceStep`, `subspaceLocalStep`, `releaseSubspace`, `releaseSubspaceLocal`,
  `exists_stabilize_antitone_finset`, `subspaceChain`, `exists_stabilize_subspaceChain`.
- `freezeStep`, `freezeLocalStep`, `releaseFreeze`, `releaseFreezeLocal`, `freezeSelected`,
  `exists_stabilize_monotone_finset_subset`.
- `firstSymbolRuleConfig`, `firstSymbolRuleConfig_mem_restrictedConfigs`,
  `firstSymbolRuleConfig_eq_true_iff`.
- `restrictedFlipSite`, `restrictedFlipSite_involutive`,
  `deltaEnergy_restrictedEnergy_interactionHamiltonian`,
  `detailedBalance_restrictedBoltzmann_glauberAcceptReversible`,
  `detailedBalance_restrictedBoltzmann_glauberAcceptPrinted`, `frozenActiveSpinCount`.

## Source correspondence
- `RFS.tex`, §3.6.1 (L1498–1534), §3.6.2 (L1535–1563), §3.6.3 (L1565–1660, `eq:speed`),
  §3.6.4 (L1661–1749), §3.6.5 (L1750–1785), and §3.7 (L1787–1820).
-/

public section
namespace Papers.arxiv_2507_00071
open ProbabilityTheory

/-! ### Startup Configuration and Restricted Boltzmann Distributions (§3.6.1–3.6.2) -/

/-- Default startup configuration `{+1}^X` placing every active site in the `On` (`true`) state. -/
def startupSpinConfig {S : Type*} (X : Finset S) : X → Bool := fun _ ↦ true
theorem startupSpinConfig_def {S : Type*} (X : Finset S) :
    startupSpinConfig X = fun _ ↦ true := by rfl
@[simp] theorem startupSpinConfig_apply {S : Type*} (X : Finset S) (s : X) :
    startupSpinConfig X s = true := by rfl
/-- `startupSpinConfig X` belongs to `restrictedConfigs X F` for every frozen subset `F`. -/
theorem startupSpinConfig_mem_restrictedConfigs {S : Type*} [DecidableEq S]
    (X F : Finset S) : startupSpinConfig X ∈ restrictedConfigs X F := by
  rw [mem_restrictedConfigs_iff]; intro s _; exact startupSpinConfig_apply X s

/-- Restriction of an energy `E : (X → Bool) → ℝ` to `{ω // ω ∈ restrictedConfigs X F}`. -/
def restrictedEnergy {S : Type*} [DecidableEq S] {X F : Finset S}
    (E : (X → Bool) → ℝ) (ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}) : ℝ := E ω.1
theorem restrictedEnergy_def {S : Type*} [DecidableEq S] {X F : Finset S}
    (E : (X → Bool) → ℝ) : restrictedEnergy (F := F) E = fun ω ↦ E ω.1 := by rfl
@[simp] theorem restrictedEnergy_apply {S : Type*} [DecidableEq S] {X F : Finset S}
    (E : (X → Bool) → ℝ) (ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}) :
    restrictedEnergy E ω = E ω.1 := by rfl

/-- Boltzmann equilibrium distribution on `restrictedConfigs X F` with energy `E` and inverse
temperature `β`. -/
noncomputable def restrictedBoltzmann {S : Type*} [DecidableEq S]
    (X F : Finset S) (E : (X → Bool) → ℝ) (β : ℝ) :
    {ω : X → Bool // ω ∈ restrictedConfigs X F} → ℝ := boltzmannDist (restrictedEnergy E) β
theorem restrictedBoltzmann_def {S : Type*} [DecidableEq S]
    (X F : Finset S) (E : (X → Bool) → ℝ) (β : ℝ) :
    restrictedBoltzmann X F E β = boltzmannDist (restrictedEnergy E) β := by rfl
@[simp] theorem restrictedBoltzmann_apply {S : Type*} [DecidableEq S]
    (X F : Finset S) (E : (X → Bool) → ℝ) (β : ℝ)
    (ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}) :
    restrictedBoltzmann X F E β ω =
      Real.exp (-β * E ω.1) / partitionFunction (restrictedEnergy (F := F) E) β := by
  rw [restrictedBoltzmann_def, boltzmannDist_apply, restrictedEnergy_apply]

/-- `restrictedBoltzmann X F E β` is a probability distribution on `restrictedConfigs X F`. -/
theorem isProbDist_restrictedBoltzmann {S : Type*} [DecidableEq S]
    (X F : Finset S) (E : (X → Bool) → ℝ) (β : ℝ) :
    IsProbDist (restrictedBoltzmann X F E β) := isProbDist_boltzmannDist (restrictedEnergy E) β

private def restrictedConfigsEquiv {S : Type*} [DecidableEq S] (X F : Finset S) :
    {ω : X → Bool // ω ∈ restrictedConfigs X F} ≃ ({x : X // x.1 ∉ F} → Bool) where
  toFun ω u := ω.1 u.1
  invFun g := ⟨fun x ↦ if hx : x.1 ∈ F then true else g ⟨x, hx⟩, by
    rw [mem_restrictedConfigs_iff]; intro s hs; simp [hs]⟩
  left_inv ω := Subtype.ext <| funext fun x ↦ by
    dsimp; split_ifs with hx
    · exact (mem_restrictedConfigs_iff.mp ω.2 x hx).symm
    · rfl
  right_inv g := funext fun ⟨x, hx⟩ ↦ by simp [hx]

/-- Single-site product factorization of `restrictedBoltzmann X F (-interactionHamiltonian Φ) β`:
frozen sites contribute `1`, while non-frozen sites factor independently into
`singleSiteBernoulli (-Φ) β x`. -/
theorem restrictedBoltzmann_singleSite_eq_prod {S : Type*} [DecidableEq S]
    (X F : Finset S) {Φ : LocalInteraction X} (hΦ : IsSingleSiteInteraction Φ) (β : ℝ)
    (ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}) :
    restrictedBoltzmann X F (-interactionHamiltonian Φ) β ω =
      ∏ x : X, if x.1 ∈ F then 1 else singleSiteBernoulli (-Φ) β x (ω.1 x) := by
  classical
  have hE : restrictedEnergy (F := F) (-interactionHamiltonian Φ) =
      restrictedEnergy (interactionHamiltonian (-Φ)) := by ext ω'; simp
  rw [restrictedBoltzmann_def, hE, boltzmannDist_apply, partitionFunction_def]
  let w : X → Bool → ℝ := fun x b ↦ Real.exp (-β * (-Φ) {x} (fun _ ↦ b))
  let C : ℝ := ∏ x : {x : X // x.1 ∈ F}, w x.1 true
  have hC_pos : 0 < C := Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  have hfactor : ∀ ω' : {ω : X → Bool // ω ∈ restrictedConfigs X F},
      Real.exp (-β * restrictedEnergy (interactionHamiltonian (-Φ)) ω') =
        C * ∏ u : {x : X // x.1 ∉ F}, w u.1 (ω'.1 u.1) := fun ω' ↦ by
    rw [restrictedEnergy_apply, interactionHamiltonian_eq_sum_singletons hΦ.neg ω'.1,
      Finset.mul_sum, Real.exp_sum,
      ← Fintype.prod_subtype_mul_prod_subtype (fun x : X ↦ x.1 ∈ F) (fun x ↦ w x (ω'.1 x))]
    exact congrArg (· * _) (Finset.prod_congr rfl fun x _ ↦ by
      rw [mem_restrictedConfigs_iff.mp ω'.2 x.1 x.2])
  have hZ : (∑ ω' : {ω : X → Bool // ω ∈ restrictedConfigs X F},
      Real.exp (-β * restrictedEnergy (interactionHamiltonian (-Φ)) ω')) =
      C * ∏ u : {x : X // x.1 ∉ F}, (w u.1 true + w u.1 false) := by
    simp_rw [hfactor]
    rw [Fintype.sum_equiv (restrictedConfigsEquiv X F)
      (fun ω' ↦ C * ∏ u : {x : X // x.1 ∉ F}, w u.1 (ω'.1 u.1))
      (fun g ↦ C * ∏ u : {x : X // x.1 ∉ F}, w u.1 (g u)) (fun _ ↦ rfl),
      ← Finset.mul_sum, ← Fintype.prod_sum (fun (u : {x : X // x.1 ∉ F}) (b : Bool) ↦ w u.1 b)]
    simp_rw [Fintype.sum_bool]
  rw [hfactor ω, hZ, mul_div_mul_left _ _ hC_pos.ne', ← Finset.prod_div_distrib,
    ← Fintype.prod_subtype_mul_prod_subtype (fun x : X ↦ x.1 ∈ F)
      (fun x ↦ if x.1 ∈ F then 1 else singleSiteBernoulli (-Φ) β x (ω.1 x)),
    Finset.prod_eq_one fun x _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd x.2 h, one_mul]
  exact Finset.prod_congr rfl fun u _ ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h u.2, singleSiteBernoulli_def]

/-- When `Φ` is constant on every non-frozen singleton, `restrictedBoltzmann` assigns marginal
`1 / 2` to every non-frozen site (independent `Bernoulli(1/2)` field) and `1` to frozen sites. -/
theorem restrictedBoltzmann_singleSite_eq_prod_half {S : Type*} [DecidableEq S]
    (X F : Finset S) {Φ : LocalInteraction X} (hΦ : IsSingleSiteInteraction Φ) (β : ℝ)
    (hconst : ∀ x : X, x.1 ∉ F → Φ {x} (fun _ ↦ true) = Φ {x} (fun _ ↦ false))
    (ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}) :
    restrictedBoltzmann X F (-interactionHamiltonian Φ) β ω =
      ∏ x : X, if x.1 ∈ F then (1 : ℝ) else 1 / 2 := by
  rw [restrictedBoltzmann_singleSite_eq_prod X F hΦ β ω]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  split_ifs with hx
  · rfl
  · exact singleSiteBernoulli_eq_half (-Φ) β x (by simp [hconst x hx]) (ω.1 x)

/-- Zero-temperature (`β → +∞`) concentration of `restrictedBoltzmann X F (-E) β` onto the unique
energy maximizer in `restrictedConfigs X F`. -/
theorem tendsto_restrictedBoltzmann_neg_atTop_of_unique_max {S : Type*}
    [DecidableEq S] (X F : Finset S) (E : (X → Bool) → ℝ)
    {ω₀ : {ω : X → Bool // ω ∈ restrictedConfigs X F}}
    (hmax : ∀ ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}, ω ≠ ω₀ → E ω.1 < E ω₀.1)
    (ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}) :
    Filter.Tendsto (fun β ↦ restrictedBoltzmann X F (-E) β ω) Filter.atTop
      (nhds (if ω = ω₀ then 1 else 0)) := by
  have heq : restrictedEnergy (F := F) (-E) = -restrictedEnergy E := by ext ω'; simp
  simpa only [restrictedBoltzmann_def, heq] using
    tendsto_boltzmannDist_neg_atTop_of_unique_max (restrictedEnergy (F := F) E) hmax ω

/-- Negative-temperature (`β → -∞`) concentration of `restrictedBoltzmann X F (-E) β` onto the
unique energy minimizer in `restrictedConfigs X F`. -/
theorem tendsto_restrictedBoltzmann_neg_atBot_of_unique_min {S : Type*}
    [DecidableEq S] (X F : Finset S) (E : (X → Bool) → ℝ)
    {ω₀ : {ω : X → Bool // ω ∈ restrictedConfigs X F}}
    (hmin : ∀ ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}, ω ≠ ω₀ → E ω₀.1 < E ω.1)
    (ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}) :
    Filter.Tendsto (fun β ↦ restrictedBoltzmann X F (-E) β ω) Filter.atBot
      (nhds (if ω = ω₀ then 1 else 0)) := by
  have heq : restrictedEnergy (F := F) (-E) = -restrictedEnergy E := by ext ω'; simp
  simpa only [restrictedBoltzmann_def, heq] using
    tendsto_boltzmannDist_neg_atBot_of_unique_min (restrictedEnergy (F := F) E) hmin ω

/-! ### Subspace and Release Subspace Algorithms (§3.6.3) -/

/-- One step of the global `Subspace` restriction operator: retain all active sites in `X` whose
spin under `ω : X → Bool` is `true` (`+1`). -/
def subspaceStep {S : Type*} [DecidableEq S] (X : Finset S) (ω : X → Bool) : Finset S :=
  X.filter fun s ↦ ∃ h : s ∈ X, ω ⟨s, h⟩ = true
theorem subspaceStep_def {S : Type*} [DecidableEq S] (X : Finset S) (ω : X → Bool) :
    subspaceStep X ω = X.filter fun s ↦ ∃ h : s ∈ X, ω ⟨s, h⟩ = true := by rfl
@[simp] theorem mem_subspaceStep_iff {S : Type*} [DecidableEq S] {X : Finset S}
    {ω : X → Bool} {s : S} : s ∈ subspaceStep X ω ↔ ∃ h : s ∈ X, ω ⟨s, h⟩ = true := by
  simp [subspaceStep_def]
theorem subspaceStep_subset {S : Type*} [DecidableEq S] (X : Finset S) (ω : X → Bool) :
    subspaceStep X ω ⊆ X := by rw [subspaceStep_def]; exact Finset.filter_subset _ X
theorem subset_subspaceStep_of_mem_restrictedConfigs {S : Type*} [DecidableEq S]
    {X F : Finset S} (hFX : F ⊆ X) {ω : X → Bool} (hω : ω ∈ restrictedConfigs X F) :
    F ⊆ subspaceStep X ω := fun s hs ↦
  mem_subspaceStep_iff.mpr ⟨hFX hs, mem_restrictedConfigs_iff.mp hω ⟨s, hFX hs⟩ hs⟩
@[simp] theorem subspaceStep_const_false {S : Type*} [DecidableEq S] (X : Finset S) :
    subspaceStep X (fun _ ↦ false) = ∅ := by ext s; simp
@[simp] theorem subspaceStep_const_true {S : Type*} [DecidableEq S] (X : Finset S) :
    subspaceStep X (fun _ ↦ true) = X := by ext s; simp

/-- One step of the local `S_k` subspace restriction operator affecting only length-`k` scales. -/
def subspaceLocalStep (n k : ℕ) (X : Finset (Composition n)) (ω : X → Bool) :
    Finset (Composition n) :=
  (X \ sliceByLength X k) ∪ (subspaceStep X ω ∩ compositionsOfLength n k)
theorem subspaceLocalStep_def (n k : ℕ) (X : Finset (Composition n)) (ω : X → Bool) :
    subspaceLocalStep n k X ω =
      (X \ sliceByLength X k) ∪ (subspaceStep X ω ∩ compositionsOfLength n k) := by rfl
theorem subspaceLocalStep_subset (n k : ℕ) (X : Finset (Composition n)) (ω : X → Bool) :
    subspaceLocalStep n k X ω ⊆ X := by
  rw [subspaceLocalStep_def]
  exact Finset.union_subset Finset.sdiff_subset
    (Finset.inter_subset_left.trans (subspaceStep_subset X ω))
theorem subset_subspaceLocalStep_of_mem_restrictedConfigs {n k : ℕ}
    {X F : Finset (Composition n)} (hFX : F ⊆ X) {ω : X → Bool}
    (hω : ω ∈ restrictedConfigs X F) : F ⊆ subspaceLocalStep n k X ω := by
  intro s hs; rw [subspaceLocalStep_def, Finset.mem_union]
  by_cases hlen : s.length = k
  · exact .inr (Finset.mem_inter.mpr
      ⟨subset_subspaceStep_of_mem_restrictedConfigs hFX hω hs, mem_compositionsOfLength.mpr hlen⟩)
  · exact .inl (Finset.mem_sdiff.mpr ⟨hFX hs, fun h ↦ hlen (mem_sliceByLength.mp h).2⟩)
theorem subspaceLocalStep_length_ne {n k : ℕ} (X : Finset (Composition n)) (ω : X → Bool)
    {s : Composition n} (hs : s.length ≠ k) : s ∈ subspaceLocalStep n k X ω ↔ s ∈ X := by
  rw [subspaceLocalStep_def, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
    mem_sliceByLength, mem_compositionsOfLength]
  exact ⟨fun h ↦ h.elim And.left fun h' ↦ subspaceStep_subset X ω h'.1,
    fun hx ↦ .inl ⟨hx, fun h ↦ hs h.2⟩⟩

/-- Global `Release Subspace` button: restores the active site set to all of `𝒞_n`. -/
def releaseSubspace (n : ℕ) : Finset (Composition n) := Finset.univ
theorem releaseSubspace_def (n : ℕ) : releaseSubspace n = Finset.univ := by rfl
@[simp] theorem mem_releaseSubspace (n : ℕ) (s : Composition n) : s ∈ releaseSubspace n :=
  Finset.mem_univ s

/-- Local `RS` button at length `k`: restores all compositions of length `k` into `X`. -/
def releaseSubspaceLocal (n k : ℕ) (X : Finset (Composition n)) : Finset (Composition n) :=
  X ∪ compositionsOfLength n k
theorem releaseSubspaceLocal_def (n k : ℕ) (X : Finset (Composition n)) :
    releaseSubspaceLocal n k X = X ∪ compositionsOfLength n k := by rfl
@[simp] theorem mem_releaseSubspaceLocal_iff {n k : ℕ} {X : Finset (Composition n)}
    {s : Composition n} : s ∈ releaseSubspaceLocal n k X ↔ s ∈ X ∨ s.length = k := by
  simp [releaseSubspaceLocal_def]

private lemma antitone_finset_le {S : Type*} {X : ℕ → Finset S}
    (hant : ∀ j, X (j + 1) ⊆ X j) : ∀ {a b : ℕ}, a ≤ b → X b ⊆ X a := by
  intro a b hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d with | zero => exact Finset.Subset.refl _ | succ d ih => exact (hant (a + d)).trans ih

/-- Every antitone sequence `X : ℕ → Finset S` (`X (j + 1) ⊆ X j`) eventually stabilizes. -/
theorem exists_stabilize_antitone_finset {S : Type*} (X : ℕ → Finset S)
    (hant : ∀ j, X (j + 1) ⊆ X j) : ∃ M₀ : ℕ, ∀ k : ℕ, X (M₀ + k) = X M₀ := by
  suffices h : ∀ (c : ℕ) (Y : ℕ → Finset S), (∀ j, Y (j + 1) ⊆ Y j) →
      (Y 0).card ≤ c → ∃ M₀ : ℕ, ∀ k : ℕ, Y (M₀ + k) = Y M₀ from h (X 0).card X hant le_rfl
  intro c
  induction c with
  | zero =>
      intro Y hY hc; have h0 : Y 0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
      refine ⟨0, fun k ↦ Finset.Subset.antisymm ?_ ?_⟩
      · rw [zero_add]; exact antitone_finset_le hY (Nat.zero_le k)
      · rw [h0]; exact Finset.empty_subset _
  | succ c ih =>
      intro Y hY hc
      by_cases hall : ∀ k : ℕ, Y (0 + k) = Y 0
      · exact ⟨0, hall⟩
      · push Not at hall; obtain ⟨k₀, hk₀⟩ := hall; rw [zero_add] at hk₀
        have hlt : (Y k₀).card ≤ c := by
          have := Finset.card_lt_card (⟨antitone_finset_le hY (Nat.zero_le k₀),
            fun h ↦ hk₀ (Finset.Subset.antisymm (antitone_finset_le hY (Nat.zero_le k₀)) h)⟩ :
            Y k₀ ⊂ Y 0)
          omega
        obtain ⟨M₁, hM₁⟩ := ih (fun j ↦ Y (k₀ + j))
          (fun j ↦ by simpa [Nat.add_assoc] using hY (k₀ + j)) hlt
        exact ⟨k₀ + M₁, fun k ↦ by simpa [Nat.add_assoc] using hM₁ k⟩

private lemma exists_step_eq_antitone_finset {S : Type*} (X : ℕ → Finset S)
    (hant : ∀ j, X (j + 1) ⊆ X j) : ∃ M₀ ≤ (X 0).card, X (M₀ + 1) = X M₀ := by
  by_contra h; push Not at h
  have hdec : ∀ m ≤ (X 0).card + 1, (X m).card + m ≤ (X 0).card := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
        have hlt := Finset.card_lt_card (⟨hant m, fun hsub ↦
          h m (by omega) (Finset.Subset.antisymm (hant m) hsub)⟩ : X (m + 1) ⊂ X m)
        have := ih (by omega); omega
  have := hdec ((X 0).card + 1) le_rfl; omega

/-- Iterated subspace sequence `X^(j+1) = subspaceStep (X^(j)) (step (X^(j)))` from `X₀`. -/
def subspaceChain {S : Type*} [DecidableEq S] (X₀ : Finset S)
    (step : ∀ Y : Finset S, Y → Bool) : ℕ → Finset S
  | 0 => X₀
  | j + 1 => subspaceStep (subspaceChain X₀ step j) (step (subspaceChain X₀ step j))
@[simp] theorem subspaceChain_zero {S : Type*} [DecidableEq S] (X₀ : Finset S)
    (step : ∀ Y : Finset S, Y → Bool) : subspaceChain X₀ step 0 = X₀ := by rfl
@[simp] theorem subspaceChain_succ {S : Type*} [DecidableEq S] (X₀ : Finset S)
    (step : ∀ Y : Finset S, Y → Bool) (j : ℕ) :
    subspaceChain X₀ step (j + 1) =
      subspaceStep (subspaceChain X₀ step j) (step (subspaceChain X₀ step j)) := by rfl
theorem subspaceChain_antitone {S : Type*} [DecidableEq S] (X₀ : Finset S)
    (step : ∀ Y : Finset S, Y → Bool) (j : ℕ) :
    subspaceChain X₀ step (j + 1) ⊆ subspaceChain X₀ step j := subspaceStep_subset _ _
/-- `subspaceChain X₀ step` stabilizes in `M₀ ≤ X₀.card` steps. -/
theorem exists_stabilize_subspaceChain {S : Type*} [DecidableEq S] (X₀ : Finset S)
    (step : ∀ Y : Finset S, Y → Bool) :
    ∃ M₀ ≤ X₀.card, ∀ k : ℕ, subspaceChain X₀ step (M₀ + k) = subspaceChain X₀ step M₀ := by
  obtain ⟨M₀, hM₀, heq⟩ :=
    exists_step_eq_antitone_finset (subspaceChain X₀ step) (subspaceChain_antitone X₀ step)
  refine ⟨M₀, hM₀, fun k ↦ ?_⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, subspaceChain_succ, ih, ← subspaceChain_succ, heq]

/-- Once `X (M₀ + 1) = X M₀` with `X (M₀ + 1) = subspaceStep (X M₀) ω`, every `s : X M₀` has
spin `ω s = true`. -/
theorem subspaceChain_eq_true_of_step_eq {S : Type*} [DecidableEq S] {X Y : Finset S}
    {ω : X → Bool} (hstep : Y = subspaceStep X ω) (heq : Y = X) (s : X) : ω s = true := by
  have hs : s.1 ∈ subspaceStep X ω := hstep ▸ heq.symm ▸ s.2
  obtain ⟨_, hω⟩ := mem_subspaceStep_iff.mp hs; exact hω
theorem subspaceChain_eq_true_of_stabilize {S : Type*} [DecidableEq S]
    (X : ℕ → Finset S) (ω : ∀ j, X j → Bool) (hchain : ∀ j, X (j + 1) = subspaceStep (X j) (ω j))
    {M₀ : ℕ} (hstab : ∀ k, X (M₀ + k) = X M₀) (k : ℕ) (s : X (M₀ + k)) :
    ω (M₀ + k) s = true :=
  subspaceChain_eq_true_of_step_eq (hchain (M₀ + k)) ((hstab (k + 1)).trans (hstab k).symm) s

/-- If a subspace chain `X (j + 1) = subspaceStep (X j) (ω j)` stabilizes at `M₀` and every site
in `X 0` eventually takes spin `false`, then the stabilized set `X M₀` is empty. -/
theorem subspaceChain_eq_empty_of_eventually_false {S : Type*} [DecidableEq S]
    (X : ℕ → Finset S) (ω : ∀ j, X j → Bool) (hchain : ∀ j, X (j + 1) = subspaceStep (X j) (ω j))
    {M₀ : ℕ} (hstab : ∀ k, X (M₀ + k) = X M₀)
    (hfalse : ∀ s ∈ X 0, ∃ j, ∃ h : s ∈ X j, ω j ⟨s, h⟩ = false) : X M₀ = ∅ := by
  have hant : ∀ j, X (j + 1) ⊆ X j := fun j ↦ hchain j ▸ subspaceStep_subset (X j) (ω j)
  rw [Finset.eq_empty_iff_forall_notMem]; intro s hs
  obtain ⟨j, hj, hω⟩ := hfalse s (antitone_finset_le hant (Nat.zero_le M₀) hs)
  have hs_in : s ∈ X (j + 1) :=
    antitone_finset_le hant (Nat.le_add_left (j + 1) M₀) (hstab (j + 1) ▸ hs)
  rw [hchain j, mem_subspaceStep_iff] at hs_in
  obtain ⟨_, htrue⟩ := hs_in; rw [hω] at htrue; exact Bool.false_ne_true htrue

/-! ### Freeze and Release Freeze Algorithms (§3.6.4) -/

/-- One step of the global `Freeze` operator: adjoin all active `On` sites of `X` to `F`. -/
def freezeStep {S : Type*} [DecidableEq S] (X F : Finset S) (ω : X → Bool) : Finset S :=
  F ∪ subspaceStep X ω
theorem freezeStep_def {S : Type*} [DecidableEq S] (X F : Finset S) (ω : X → Bool) :
    freezeStep X F ω = F ∪ subspaceStep X ω := by rfl
@[simp] theorem mem_freezeStep_iff {S : Type*} [DecidableEq S] {X F : Finset S}
    {ω : X → Bool} {s : S} :
    s ∈ freezeStep X F ω ↔ s ∈ F ∨ ∃ h : s ∈ X, ω ⟨s, h⟩ = true := by simp [freezeStep_def]
theorem subset_freezeStep {S : Type*} [DecidableEq S] (X F : Finset S) (ω : X → Bool) :
    F ⊆ freezeStep X F ω := Finset.subset_union_left
theorem freezeStep_subset {S : Type*} [DecidableEq S] {X F : Finset S} (hFX : F ⊆ X)
    (ω : X → Bool) : freezeStep X F ω ⊆ X := Finset.union_subset hFX (subspaceStep_subset X ω)
theorem freezeStep_const_true {S : Type*} [DecidableEq S] {X F : Finset S} (hFX : F ⊆ X) :
    freezeStep X F (fun _ ↦ true) = X := by
  rw [freezeStep_def, subspaceStep_const_true, Finset.union_eq_right.mpr hFX]

/-- One step of the local `F_k` freeze operator affecting only length-`k` compositions. -/
def freezeLocalStep (n k : ℕ) (X F : Finset (Composition n)) (ω : X → Bool) :
    Finset (Composition n) := F ∪ (subspaceStep X ω ∩ compositionsOfLength n k)
theorem freezeLocalStep_def (n k : ℕ) (X F : Finset (Composition n)) (ω : X → Bool) :
    freezeLocalStep n k X F ω = F ∪ (subspaceStep X ω ∩ compositionsOfLength n k) := by rfl
theorem subset_freezeLocalStep (n k : ℕ) (X F : Finset (Composition n)) (ω : X → Bool) :
    F ⊆ freezeLocalStep n k X F ω := Finset.subset_union_left
theorem freezeLocalStep_subset {n k : ℕ} {X F : Finset (Composition n)} (hFX : F ⊆ X)
    (ω : X → Bool) : freezeLocalStep n k X F ω ⊆ X :=
  Finset.union_subset hFX (Finset.inter_subset_left.trans (subspaceStep_subset X ω))
theorem freezeLocalStep_length_ne {n k : ℕ} (X F : Finset (Composition n)) (ω : X → Bool)
    {s : Composition n} (hs : s.length ≠ k) : s ∈ freezeLocalStep n k X F ω ↔ s ∈ F := by
  rw [freezeLocalStep_def, Finset.mem_union, Finset.mem_inter, mem_compositionsOfLength]
  exact ⟨fun h ↦ h.elim id fun h' ↦ absurd h'.2 hs, Or.inl⟩

/-- Global `Release Freeze` button: clears the frozen region to `∅`. -/
def releaseFreeze {S : Type*} : Finset S := ∅
theorem releaseFreeze_def (S : Type*) : (releaseFreeze : Finset S) = ∅ := by rfl
@[simp] theorem notMem_releaseFreeze {S : Type*} (s : S) : s ∉ (releaseFreeze : Finset S) :=
  Finset.notMem_empty s

/-- Local `RF` button at length `k`: unfreezes all sites of length `k` from `F`. -/
def releaseFreezeLocal (n k : ℕ) (F : Finset (Composition n)) : Finset (Composition n) :=
  F \ compositionsOfLength n k
theorem releaseFreezeLocal_def (n k : ℕ) (F : Finset (Composition n)) :
    releaseFreezeLocal n k F = F \ compositionsOfLength n k := by rfl
@[simp] theorem mem_releaseFreezeLocal_iff {n k : ℕ} {F : Finset (Composition n)}
    {s : Composition n} : s ∈ releaseFreezeLocal n k F ↔ s ∈ F ∧ s.length ≠ k := by
  simp [releaseFreezeLocal_def]

/-- Keyboard `F` shortcut: freeze the currently selected site `s` in the `On` state. -/
def freezeSelected {S : Type*} [DecidableEq S] (F : Finset S) (s : S) : Finset S := insert s F
theorem freezeSelected_def {S : Type*} [DecidableEq S] (F : Finset S) (s : S) :
    freezeSelected F s = insert s F := by rfl
@[simp] theorem mem_freezeSelected_iff {S : Type*} [DecidableEq S] {F : Finset S} {s t : S} :
    t ∈ freezeSelected F s ↔ t = s ∨ t ∈ F := by simp [freezeSelected_def]
theorem subset_freezeSelected {S : Type*} [DecidableEq S] (F : Finset S) (s : S) :
    F ⊆ freezeSelected F s := Finset.subset_insert s F
theorem freezeSelected_subset {S : Type*} [DecidableEq S] {X F : Finset S} (hFX : F ⊆ X)
    {s : S} (hs : s ∈ X) : freezeSelected F s ⊆ X := Finset.insert_subset hs hFX

/-- Every monotone sequence `F : ℕ → Finset S` bounded above by a finite set `X` eventually
stabilizes. -/
theorem exists_stabilize_monotone_finset_subset {S : Type*} {X : Finset S}
    (F : ℕ → Finset S) (hmono : ∀ j, F j ⊆ F (j + 1) ∧ F j ⊆ X) :
    ∃ M₀ : ℕ, ∀ k : ℕ, F (M₀ + k) = F M₀ := by
  classical
  obtain ⟨M₀, hM₀⟩ := exists_stabilize_antitone_finset (fun j ↦ X \ F j)
    (fun j ↦ Finset.sdiff_subset_sdiff (Finset.Subset.refl X) (hmono j).1)
  refine ⟨M₀, fun k ↦ ?_⟩
  rw [← Finset.sdiff_sdiff_eq_self (hmono (M₀ + k)).2, hM₀ k,
    Finset.sdiff_sdiff_eq_self (hmono M₀).2]

/-- If a freeze chain `F (j + 1) = freezeStep X (F j) (ω j)` inside `X` stabilizes at `M₀` and
every site in `X \ F 0` eventually takes spin `true`, then `F M₀ = X`. -/
theorem freezeChain_eq_of_eventually_true {S : Type*} [DecidableEq S] {X : Finset S}
    (F : ℕ → Finset S) (ω : ℕ → X → Bool) (hF0 : F 0 ⊆ X)
    (hchain : ∀ j, F (j + 1) = freezeStep X (F j) (ω j))
    {M₀ : ℕ} (hstab : ∀ k, F (M₀ + k) = F M₀)
    (htrue : ∀ s : X, s.1 ∉ F 0 → ∃ j, ω j s = true) : F M₀ = X := by
  have hsub : ∀ j, F j ⊆ X := fun j ↦ by
    induction j with
    | zero => exact hF0
    | succ j ih => rw [hchain j]; exact freezeStep_subset ih (ω j)
  have hmono : ∀ a b, a ≤ b → F a ⊆ F b := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    induction d with
    | zero => exact Finset.Subset.refl _
    | succ d ih => exact ih.trans (hchain (a + d) ▸ subset_freezeStep X (F (a + d)) (ω (a + d)))
  refine Finset.Subset.antisymm (hsub M₀) fun s hs ↦ ?_
  by_cases hs0 : s ∈ F 0
  · exact hmono 0 M₀ (Nat.zero_le M₀) hs0
  · obtain ⟨j, hω⟩ := htrue ⟨s, hs⟩ hs0
    have hsj : s ∈ F (j + 1) := by rw [hchain j, mem_freezeStep_iff]; exact .inr ⟨hs, hω⟩
    exact hstab (j + 1) ▸ hmono (j + 1) (M₀ + (j + 1)) (Nat.le_add_left (j + 1) M₀) hsj

/-! ### First Symbol Rule Configuration (§3.6.5) -/

/-- Spin configuration on `X ⊆ 𝒞_n` induced by pressing the `First Symbol Rule` button on word
`w : Fin N → α` with frozen region `F`: frozen sites and First Symbol Rule scales are `true`. -/
def firstSymbolRuleConfig {α : Type*} [DecidableEq α] {n N : ℕ} (hn : 1 ≤ n)
    (X F : Finset (Composition n)) (w : Fin N → α) (s : X) : Bool :=
  decide (s.1 ∈ F ∨ s.1 ∈ firstSymbolRuleScales hn w)
theorem firstSymbolRuleConfig_def {α : Type*} [DecidableEq α] {n N : ℕ} (hn : 1 ≤ n)
    (X F : Finset (Composition n)) (w : Fin N → α) :
    firstSymbolRuleConfig hn X F w =
      fun s : X ↦ decide (s.1 ∈ F ∨ s.1 ∈ firstSymbolRuleScales hn w) := by rfl
theorem firstSymbolRuleConfig_apply {α : Type*} [DecidableEq α] {n N : ℕ} (hn : 1 ≤ n)
    (X F : Finset (Composition n)) (w : Fin N → α) (s : X) :
    firstSymbolRuleConfig hn X F w s =
      decide (s.1 ∈ F ∨ s.1 ∈ firstSymbolRuleScales hn w) := by rfl
@[simp] theorem firstSymbolRuleConfig_eq_true_iff {α : Type*} [DecidableEq α] {n N : ℕ}
    (hn : 1 ≤ n) (X F : Finset (Composition n)) (w : Fin N → α) (s : X) :
    firstSymbolRuleConfig hn X F w s = true ↔ s.1 ∈ F ∨ s.1 ∈ firstSymbolRuleScales hn w := by
  rw [firstSymbolRuleConfig_apply, decide_eq_true_eq]
theorem firstSymbolRuleConfig_mem_restrictedConfigs {α : Type*} [DecidableEq α] {n N : ℕ}
    (hn : 1 ≤ n) (X F : Finset (Composition n)) (w : Fin N → α) :
    firstSymbolRuleConfig hn X F w ∈ restrictedConfigs X F := by
  rw [mem_restrictedConfigs_iff]; intro s hs
  exact (firstSymbolRuleConfig_eq_true_iff hn X F w s).mpr (.inl hs)

/-! ### Restricted Glauber Dynamics and External Magnetic Fields (§3.7) -/

/-- Flip the spin of a restricted configuration `ω ∈ restrictedConfigs X F` at a non-frozen
site `x : X` (`x.1 ∉ F`). -/
def restrictedFlipSite {S : Type*} [DecidableEq S] {X F : Finset S}
    (ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}) {x : X} (hx : x.1 ∉ F) :
    {ω : X → Bool // ω ∈ restrictedConfigs X F} :=
  ⟨flipSite ω.1 x, by
    rw [mem_restrictedConfigs_iff]; intro s hs
    have hsx : s ≠ x := fun h ↦ hx (h ▸ hs)
    rw [flipSite_ne ω.1 hsx]; exact mem_restrictedConfigs_iff.mp ω.2 s hs⟩
theorem restrictedFlipSite_def {S : Type*} [DecidableEq S] {X F : Finset S}
    (ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}) {x : X} (hx : x.1 ∉ F) :
    (restrictedFlipSite ω hx).1 = flipSite ω.1 x := by rfl
@[simp] theorem restrictedFlipSite_coe {S : Type*} [DecidableEq S] {X F : Finset S}
    (ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}) {x : X} (hx : x.1 ∉ F) :
    (restrictedFlipSite ω hx : X → Bool) = flipSite ω.1 x := by rfl
@[simp] theorem restrictedFlipSite_restrictedFlipSite {S : Type*} [DecidableEq S]
    {X F : Finset S} (ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}) {x : X}
    (hx : x.1 ∉ F) : restrictedFlipSite (restrictedFlipSite ω hx) hx = ω := by
  apply Subtype.ext; simp
/-- `restrictedFlipSite` at any non-frozen site `x` (`x.1 ∉ F`) is an involution on
`{ω : X → Bool // ω ∈ restrictedConfigs X F}`. -/
theorem restrictedFlipSite_involutive {S : Type*} [DecidableEq S]
    {X F : Finset S} {x : X} (hx : x.1 ∉ F) :
    Function.Involutive (fun ω : {ω : X → Bool // ω ∈ restrictedConfigs X F} ↦
      restrictedFlipSite ω hx) := fun ω ↦ restrictedFlipSite_restrictedFlipSite ω hx

/-- Local energy difference for `restrictedEnergy (interactionHamiltonian Φ)` under
`restrictedFlipSite`. -/
theorem deltaEnergy_restrictedEnergy_interactionHamiltonian {S : Type*}
    [DecidableEq S] {X F : Finset S} (Φ : LocalInteraction X)
    (ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}) {x : X} (hx : x.1 ∉ F) :
    restrictedEnergy (interactionHamiltonian Φ) (restrictedFlipSite ω hx) -
        restrictedEnergy (interactionHamiltonian Φ) ω =
      localEnergy Φ x (flipSite ω.1 x) - localEnergy Φ x ω.1 := by
  rw [restrictedEnergy_apply, restrictedEnergy_apply, restrictedFlipSite_coe,
    ← deltaEnergy_def, deltaEnergy_interactionHamiltonian]

/-- Detailed balance on `restrictedConfigs X F` for `restrictedBoltzmann X F E β` with the
reversible Glauber acceptance probability `1 / (1 + exp(β ΔE))`. -/
theorem detailedBalance_restrictedBoltzmann_glauberAcceptReversible {S : Type*}
    [DecidableEq S] (X F : Finset S) (E : (X → Bool) → ℝ) (β : ℝ)
    (ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}) {x : X} (hx : x.1 ∉ F) :
    restrictedBoltzmann X F E β ω * glauberAcceptReversible β (deltaEnergy E x ω.1) =
      restrictedBoltzmann X F E β (restrictedFlipSite ω hx) *
        glauberAcceptReversible β (deltaEnergy E x (restrictedFlipSite ω hx).1) := by
  rw [restrictedBoltzmann_apply, restrictedBoltzmann_apply, restrictedFlipSite_coe,
    glauberAcceptReversible_def, glauberAcceptReversible_def, deltaEnergy_flipSite,
    deltaEnergy_def]
  set a : ℝ := -β * E ω.1
  set b : ℝ := -β * E (flipSite ω.1 x)
  rw [show β * (E (flipSite ω.1 x) - E ω.1) = a - b by simp [a, b]; ring,
    show β * -(E (flipSite ω.1 x) - E ω.1) = b - a by simp [a, b]; ring,
    div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  rw [mul_one_div, mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
  have ha : Real.exp a * Real.exp (b - a) = Real.exp b := by rw [← Real.exp_add]; ring_nf
  have hb : Real.exp b * Real.exp (a - b) = Real.exp a := by rw [← Real.exp_add]; ring_nf
  linear_combination ha - hb

/-- Detailed balance on `restrictedConfigs X F` for `restrictedBoltzmann X F (-E) β` with the
printed Glauber acceptance probability `1 / (1 + exp(-β ΔE))`. -/
theorem detailedBalance_restrictedBoltzmann_glauberAcceptPrinted {S : Type*}
    [DecidableEq S] (X F : Finset S) (E : (X → Bool) → ℝ) (β : ℝ)
    (ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}) {x : X} (hx : x.1 ∉ F) :
    restrictedBoltzmann X F (-E) β ω * glauberAcceptPrinted β (deltaEnergy E x ω.1) =
      restrictedBoltzmann X F (-E) β (restrictedFlipSite ω hx) *
        glauberAcceptPrinted β (deltaEnergy E x (restrictedFlipSite ω hx).1) := by
  have hEq : ∀ ω' : X → Bool, glauberAcceptPrinted β (deltaEnergy E x ω') =
      glauberAcceptReversible β (deltaEnergy (-E) x ω') := fun _ ↦ by
    simp only [glauberAcceptPrinted_def, glauberAcceptReversible_def, deltaEnergy_def,
      Pi.neg_apply]
    ring_nf
  rw [hEq ω.1, hEq (restrictedFlipSite ω hx).1]
  exact detailedBalance_restrictedBoltzmann_glauberAcceptReversible X F (-E) β ω hx

/-- Frozen-region active spin count `∑_{y ∈ A, y.1 ∈ F} ⟦ω_y = +1⟧` used when the external
magnetic field mode (`M` key) is activated. -/
def frozenActiveSpinCount {S : Type*} [DecidableEq S] {X : Finset S} (A : Finset X)
    (F : Finset S) (ω : X → Bool) : ℕ :=
  ∑ y ∈ A.filter (fun y : X ↦ y.1 ∈ F), if ω y then 1 else 0
theorem frozenActiveSpinCount_def {S : Type*} [DecidableEq S] {X : Finset S} (A : Finset X)
    (F : Finset S) (ω : X → Bool) :
    frozenActiveSpinCount A F ω =
      ∑ y ∈ A.filter (fun y : X ↦ y.1 ∈ F), if ω y then 1 else 0 := by rfl
theorem frozenActiveSpinCount_eq_card_filter {S : Type*} [DecidableEq S] {X F : Finset S}
    (A : Finset X) {ω : X → Bool} (hω : ω ∈ restrictedConfigs X F) :
    frozenActiveSpinCount A F ω = (A.filter fun y : X ↦ y.1 ∈ F).card := by
  rw [frozenActiveSpinCount_def, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [mem_restrictedConfigs_iff.mp hω y (Finset.mem_filter.mp hy).2]; rfl

end Papers.arxiv_2507_00071
end
