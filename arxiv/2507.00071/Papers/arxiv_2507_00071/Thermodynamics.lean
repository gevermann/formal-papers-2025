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

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Data.ZMod.Basic

/-!
# Thermodynamic Formalism, Local Interactions, the Toric Ising Model, and Glauber Dynamics

Finite-volume equilibrium statistical mechanics, local interaction potentials, the discrete-torus
Ising model, and single-spin-flip Glauber dynamics from `arXiv:2507.00071v1` (`RFS.tex`, Section 2,
lines 282–605, and Section 3.1, lines 634–667), formalized under standard Lean axioms.

## Main declarations
- `restrictedConfigs`, `gibbsEntropy`, `gibbsPressure`, `partitionFunction`, `boltzmannDist`,
  `gibbsPressure_le_boltzmannDist`, `gibbsPressure_eq_boltzmannDist_iff`,
  `isGreatest_gibbsPressure`, `boltzmannDist_zero_beta`,
  `tendsto_boltzmannDist_atTop_of_unique_min`, `tendsto_boltzmannDist_neg_atTop_of_unique_max`,
  `tendsto_boltzmannDist_neg_atBot_of_unique_min`.
- `LocalInteraction`, `LocalInteraction.mapReal`, `interactionHamiltonian`,
  `AreDisjointInteractions`, `IsSingleSiteInteraction`, `singleSiteBernoulli`,
  `boltzmannDist_singleSite_eq_prod`, `boltzmannDist_neg_singleSite_eq_prod`.
- `isingUnitOffsets`, `isingNeighbors`, `isingNeighborSpinSum`, `isingGridHamiltonian`,
  `isingStarRegion`, `isingFieldInteraction`, `isingStarInteraction`,
  `interactionHamiltonian_isingField_add_isingStar`, `not_exists_isingStarDecomposition_fin1_zmod2`.
- `flipSite`, `localEnergy`, `deltaEnergy`, `deltaEnergy_interactionHamiltonian`,
  `localEnergy_isingField_add_isingStar`, `deltaEnergy_isingGridHamiltonian`,
  `glauberAcceptPrinted`, `glauberAcceptReversible`, `detailedBalance_glauberAcceptReversible`,
  `detailedBalance_glauberAcceptPrinted_neg`, `exists_not_detailedBalance_glauberAcceptPrinted`.

## Source correspondence
- `RFS.tex`, §2.1 (L285–340, `eq:max`, `eq:boltzman`) & §3.1 (L634–667, `eq:wholeSystem`,
  `eq:subsystems`); §2.2 (L341–395, `eq:interhamilton`); §2.3 (L396–488, `eq:IsingHamiltonian1`–`2`,
  `eq:IsingInter1`–`2`); §2.4 (L489–605, `eq:local0`–`1`, `eq:gd21`–`23`, `eq:GlauberProbability`).

## Formalization notes
- **§2.3 (L398–457)**: Star regions `{x} ∪ N(x)` collide with singletons for `n = 1` and with each
  other (`= univ`) for `d = 1, n ∈ {2, 3}` (`not_exists_isingStarDecomposition_fin1_zmod2`); the
  regime `(2 ≤ d ∧ 2 ≤ n) ∨ (1 ≤ d ∧ 4 ≤ n)` is sharp for star-region injectivity and disjointness.
- **§2.4 (L546, `eq:GlauberProbability`)**: With `ΔE_x(ω) = E(ω') - E(ω)`, acceptance probability
  `1 / (1 + exp(-β ΔE))` violates detailed balance for `boltzmannDist E β`
  (`exists_not_detailedBalance_glauberAcceptPrinted`); it is reversible for `boltzmannDist (-E) β`,
  whereas `1 / (1 + exp(β ΔE))` is reversible for `boltzmannDist E β`.
-/

public section
namespace Papers.arxiv_2507_00071
open ProbabilityTheory

/-! ### Configuration Spaces, Entropy, Pressure, and Variational Principle -/

/-- Boolean configurations on an active subset `X` with spins in `F` frozen to `true`. -/
def restrictedConfigs {S : Type*} [DecidableEq S] (X F : Finset S) : Finset (X → Bool) :=
  Finset.univ.filter fun ω ↦ ∀ s : X, s.1 ∈ F → ω s = true
theorem restrictedConfigs_def {S : Type*} [DecidableEq S] (X F : Finset S) :
    restrictedConfigs X F = Finset.univ.filter fun ω ↦ ∀ s : X, s.1 ∈ F → ω s = true := by rfl
@[simp] theorem mem_restrictedConfigs_iff {S : Type*} [DecidableEq S] {X F : Finset S}
    {ω : X → Bool} : ω ∈ restrictedConfigs X F ↔ ∀ s : X, s.1 ∈ F → ω s = true := by
  simp [restrictedConfigs]
@[simp] theorem restrictedConfigs_empty_right {S : Type*} [DecidableEq S] (X : Finset S) :
    restrictedConfigs X ∅ = Finset.univ := by ext ω; simp
theorem restrictedConfigs_nonempty {S : Type*} [DecidableEq S] (X F : Finset S) :
    (restrictedConfigs X F).Nonempty := ⟨fun _ ↦ true, by simp⟩
/-- The subtype of configurations in `restrictedConfigs X F` is always nonempty. -/
instance instNonemptyRestrictedConfigsSubtype {S : Type*} [DecidableEq S] (X F : Finset S) :
    Nonempty {ω : X → Bool // ω ∈ restrictedConfigs X F} := ⟨⟨fun _ ↦ true, by simp⟩⟩

section Variational
variable {Ω : Type*} [Fintype Ω]
/-- Discrete Gibbs–Shannon entropy `H(p) = -∑ ω, p(ω) log p(ω)`. -/
noncomputable def gibbsEntropy (p : Ω → ℝ) : ℝ := ∑ ω : Ω, Real.negMulLog (p ω)
theorem gibbsEntropy_def (p : Ω → ℝ) : gibbsEntropy p = ∑ ω : Ω, Real.negMulLog (p ω) := by rfl
theorem gibbsEntropy_toProbDist (P : PMF Ω) :
    gibbsEntropy P.toProbDist = InformationTheory.pmfShannonEntropyReal P := by
  rw [gibbsEntropy_def, InformationTheory.pmfShannonEntropyReal_def]; simp [PMF.toProbDist_apply]
/-- Variational pressure functional `Ψ(p) = H(p) - β ∑ ω, p(ω) E(ω)`. -/
noncomputable def gibbsPressure (E : Ω → ℝ) (β : ℝ) (p : Ω → ℝ) : ℝ :=
  gibbsEntropy p - β * ∑ ω : Ω, p ω * E ω
theorem gibbsPressure_def (E : Ω → ℝ) (β : ℝ) (p : Ω → ℝ) :
    gibbsPressure E β p = gibbsEntropy p - β * ∑ ω : Ω, p ω * E ω := by rfl
private lemma gibbsPressure_eq_sum_sub_entropy (E : Ω → ℝ) (β : ℝ) (p : Ω → ℝ) :
    gibbsPressure E β p = (∑ ω ∈ (Finset.univ : Finset Ω), p ω * (-β * E ω)) -
      ∑ ω ∈ (Finset.univ : Finset Ω), p ω * Real.log (p ω) := by
  simp only [gibbsPressure_def, gibbsEntropy_def, Real.negMulLog, Finset.mul_sum,
    ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma isSimplexWeightOn_univ_of_isProbDist {p : Ω → ℝ} (hp : IsProbDist p) :
    (Finset.univ : Finset Ω).IsSimplexWeightOn p := by
  rw [Finset.isSimplexWeightOn_iff]; rw [isProbDist_iff] at hp; exact ⟨fun ω _ ↦ hp.1 ω, hp.2⟩
/-- Canonical partition function `Z = ∑ ω, exp(-β E(ω))`. -/
noncomputable def partitionFunction (E : Ω → ℝ) (β : ℝ) : ℝ := ∑ ω : Ω, Real.exp (-β * E ω)
theorem partitionFunction_def (E : Ω → ℝ) (β : ℝ) :
    partitionFunction E β = ∑ ω : Ω, Real.exp (-β * E ω) := by rfl
theorem partitionFunction_pos [Nonempty Ω] (E : Ω → ℝ) (β : ℝ) : 0 < partitionFunction E β :=
  Finset.sum_exp_pos Finset.univ_nonempty fun ω ↦ -β * E ω
/-- Boltzmann equilibrium distribution `μ(ω) = exp(-β E(ω)) / Z`. -/
noncomputable def boltzmannDist (E : Ω → ℝ) (β : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-β * E ω) / partitionFunction E β
theorem boltzmannDist_def (E : Ω → ℝ) (β : ℝ) :
    boltzmannDist E β = fun ω ↦ Real.exp (-β * E ω) / partitionFunction E β := by rfl
@[simp] theorem boltzmannDist_apply (E : Ω → ℝ) (β : ℝ) (ω : Ω) :
    boltzmannDist E β ω = Real.exp (-β * E ω) / partitionFunction E β := by rfl
theorem boltzmannDist_eq_softmax (E : Ω → ℝ) (β : ℝ) :
    boltzmannDist E β = (Finset.univ : Finset Ω).softmax (fun ω ↦ -β * E ω) := by
  ext ω; simp [Finset.softmax_apply, partitionFunction_def]
theorem isProbDist_boltzmannDist [Nonempty Ω] (E : Ω → ℝ) (β : ℝ) :
    IsProbDist (boltzmannDist E β) := by
  rw [boltzmannDist_eq_softmax, isProbDist_iff]
  have hs := Finset.isSimplexWeightOn_softmax (Finset.univ_nonempty (α := Ω)) (fun ω ↦ -β * E ω)
  rw [Finset.isSimplexWeightOn_iff] at hs; exact ⟨fun ω ↦ hs.1 ω (Finset.mem_univ ω), hs.2⟩
theorem gibbsPressure_boltzmannDist [Nonempty Ω] (E : Ω → ℝ) (β : ℝ) :
    gibbsPressure E β (boltzmannDist E β) = Real.log (partitionFunction E β) := by
  rw [gibbsPressure_eq_sum_sub_entropy, partitionFunction_def, ← Finset.logSumExp_def,
    Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff
      (isSimplexWeightOn_univ_of_isProbDist (isProbDist_boltzmannDist E β))]
  intro ω _; rw [boltzmannDist_eq_softmax]
theorem gibbsPressure_le_boltzmannDist [Nonempty Ω] (E : Ω → ℝ) (β : ℝ) {p : Ω → ℝ}
    (hp : IsProbDist p) : gibbsPressure E β p ≤ gibbsPressure E β (boltzmannDist E β) := by
  rw [gibbsPressure_boltzmannDist, partitionFunction_def, ← Finset.logSumExp_def,
    gibbsPressure_eq_sum_sub_entropy]
  exact Finset.sum_mul_sub_sum_mul_log_le_logSumExp (isSimplexWeightOn_univ_of_isProbDist hp) _
theorem gibbsPressure_eq_boltzmannDist_iff [Nonempty Ω] (E : Ω → ℝ) (β : ℝ) {p : Ω → ℝ}
    (hp : IsProbDist p) :
    gibbsPressure E β p = gibbsPressure E β (boltzmannDist E β) ↔ p = boltzmannDist E β := by
  rw [gibbsPressure_boltzmannDist, partitionFunction_def, ← Finset.logSumExp_def,
    gibbsPressure_eq_sum_sub_entropy,
    Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff (isSimplexWeightOn_univ_of_isProbDist hp),
    boltzmannDist_eq_softmax]
  exact ⟨fun h ↦ funext fun ω ↦ h ω (Finset.mem_univ ω), fun h ω _ ↦ congrFun h ω⟩
theorem isGreatest_gibbsPressure [Nonempty Ω] (E : Ω → ℝ) (β : ℝ) :
    IsGreatest (gibbsPressure E β '' {p | IsProbDist p}) (Real.log (partitionFunction E β)) :=
  ⟨⟨boltzmannDist E β, isProbDist_boltzmannDist E β, gibbsPressure_boltzmannDist E β⟩,
    fun _ ⟨_, hp, hEq⟩ ↦ hEq ▸ gibbsPressure_boltzmannDist E β ▸
      gibbsPressure_le_boltzmannDist E β hp⟩
theorem boltzmannDist_zero_beta [Nonempty Ω] (E : Ω → ℝ) (ω : Ω) :
    boltzmannDist E 0 ω = (Fintype.card Ω : ℝ)⁻¹ := by
  have h0 : (fun ω' : Ω ↦ -(0 : ℝ) * E ω') = fun _ ↦ (0 : ℝ) := by ext; ring
  rw [boltzmannDist_eq_softmax, h0, Finset.softmax_const Finset.univ_nonempty, Finset.card_univ]
theorem tendsto_boltzmannDist_nhds_zero [Nonempty Ω] (E : Ω → ℝ) (ω : Ω) :
    Filter.Tendsto (fun β ↦ boltzmannDist E β ω) (nhds 0) (nhds ((Fintype.card Ω : ℝ)⁻¹)) := by
  have h := Finset.tendsto_softmax_neg_mul_nhds_zero (Finset.univ_nonempty (α := Ω)) E ω
  rw [Finset.card_univ] at h
  exact h.congr fun β ↦ by rw [boltzmannDist_eq_softmax]; congr 1; ext; ring
theorem tendsto_boltzmannDist_atTop_of_unique_min [DecidableEq Ω] (E : Ω → ℝ) {ω₀ : Ω}
    (hmin : ∀ ω, ω ≠ ω₀ → E ω₀ < E ω) (ω : Ω) :
    Filter.Tendsto (fun β ↦ boltzmannDist E β ω) Filter.atTop (nhds (if ω = ω₀ then 1 else 0)) := by
  have hs : (Finset.univ : Finset Ω).Nonempty := ⟨ω₀, Finset.mem_univ ω₀⟩
  have hinf : (Finset.univ : Finset Ω).inf' hs E = E ω₀ := le_antisymm
    (Finset.inf'_le E (Finset.mem_univ ω₀))
    (Finset.le_inf' hs _ fun x _ ↦ if hx : x = ω₀ then hx ▸ le_rfl else (hmin x hx).le)
  have hc : ∀ β, (Finset.univ : Finset Ω).softmax (fun j ↦ -(β * E j)) ω = boltzmannDist E β ω :=
    fun β ↦ by rw [boltzmannDist_eq_softmax]; congr 1; ext; ring
  by_cases hω : ω = ω₀
  · subst hω; simp only [↓reduceIte]
    have hset : {j ∈ ((Finset.univ : Finset Ω) : Set Ω) | E j = (Finset.univ : Finset Ω).inf' hs E}
        = {ω} := by
      ext j; simp only [Finset.mem_coe, Finset.mem_univ, true_and, Set.mem_ofPred,
        Set.mem_singleton_iff, hinf]
      exact ⟨fun hj ↦ by_contra fun hne ↦ (hmin j hne).ne' hj, fun hj ↦ hj ▸ rfl⟩
    have h := Finset.tendsto_softmax_neg_mul_atTop_of_eq_inf' hs E hinf.symm
    rw [hset, Set.ncard_singleton, Nat.cast_one, inv_one] at h; exact h.congr hc
  · simp only [hω, ↓reduceIte]
    exact (Finset.tendsto_softmax_neg_mul_atTop_of_gt hs E (hinf ▸ hmin ω hω)).congr hc
theorem tendsto_boltzmannDist_neg_atTop_of_unique_max [DecidableEq Ω] (E : Ω → ℝ) {ω₀ : Ω}
    (hmax : ∀ ω, ω ≠ ω₀ → E ω < E ω₀) (ω : Ω) :
    Filter.Tendsto (fun β ↦ boltzmannDist (-E) β ω) Filter.atTop
      (nhds (if ω = ω₀ then 1 else 0)) :=
  tendsto_boltzmannDist_atTop_of_unique_min (-E) (fun ω' hne ↦ neg_lt_neg (hmax ω' hne)) ω
theorem tendsto_boltzmannDist_neg_atBot_of_unique_min [DecidableEq Ω] (E : Ω → ℝ) {ω₀ : Ω}
    (hmin : ∀ ω, ω ≠ ω₀ → E ω₀ < E ω) (ω : Ω) :
    Filter.Tendsto (fun β ↦ boltzmannDist (-E) β ω) Filter.atBot
      (nhds (if ω = ω₀ then 1 else 0)) := by
  refine ((tendsto_boltzmannDist_atTop_of_unique_min E hmin ω).comp
    Filter.tendsto_neg_atBot_atTop).congr fun β ↦ ?_
  simp only [Function.comp_apply, boltzmannDist_apply, partitionFunction_def, Pi.neg_apply]
  exact congrArg₂ (· / ·) (by ring_nf) (Finset.sum_congr rfl fun _ _ ↦ by ring_nf)
end Variational

/-! ### Local Interactions and Single-Site Factorization -/

/-- A family of finite-region potentials `Φ_A : (S → Bool) → ℝ` depending only on spins in `A`. -/
structure LocalInteraction (S : Type*) [Fintype S] where
  /-- Region potential `Φ_A(ω)`. -/
  potential : Finset S → (S → Bool) → ℝ
  /-- Locality: `Φ_A(ω) = Φ_A(ω')` whenever `ω` and `ω'` agree on `A`. -/
  isLocal : ∀ A : Finset S, ∀ ω ω', (∀ x ∈ A, ω x = ω' x) → potential A ω = potential A ω'

section Interactions
variable {S : Type*} [Fintype S]

/-- Coercion of a local interaction to its region-indexed potential function. -/
instance instCoeFunLocalInteraction :
    CoeFun (LocalInteraction S) (fun _ ↦ Finset S → (S → Bool) → ℝ) := ⟨LocalInteraction.potential⟩
@[simp] theorem LocalInteraction.mk_apply (p : Finset S → (S → Bool) → ℝ) (h A ω) :
    (LocalInteraction.mk p h) A ω = p A ω := by rfl
@[ext] theorem LocalInteraction.ext {Φ Ψ : LocalInteraction S} (h : ∀ A ω, Φ A ω = Ψ A ω) :
    Φ = Ψ := by cases Φ; cases Ψ; simpa using funext₂ h

/-- Pointwise additive commutative group structure on local interactions. -/
instance instAddCommGroupLocalInteraction : AddCommGroup (LocalInteraction S) where
  zero := ⟨0, fun _ _ _ _ ↦ rfl⟩
  add Φ Ψ :=
    ⟨fun A ω ↦ Φ A ω + Ψ A ω, fun A ω ω' h ↦ by rw [Φ.isLocal A ω ω' h, Ψ.isLocal A ω ω' h]⟩
  neg Φ := ⟨fun A ω ↦ -Φ A ω, fun A ω ω' h ↦ by rw [Φ.isLocal A ω ω' h]⟩
  sub Φ Ψ :=
    ⟨fun A ω ↦ Φ A ω - Ψ A ω, fun A ω ω' h ↦ by rw [Φ.isLocal A ω ω' h, Ψ.isLocal A ω ω' h]⟩
  nsmul n Φ := ⟨fun A ω ↦ n • Φ A ω, fun A ω ω' h ↦ by simp [Φ.isLocal A ω ω' h]⟩
  zsmul z Φ := ⟨fun A ω ↦ z • Φ A ω, fun A ω ω' h ↦ by simp [Φ.isLocal A ω ω' h]⟩
  add_assoc _ _ _ := LocalInteraction.ext fun _ _ ↦ add_assoc _ _ _
  zero_add _ := LocalInteraction.ext fun _ _ ↦ zero_add _
  add_zero _ := LocalInteraction.ext fun _ _ ↦ add_zero _
  sub_eq_add_neg _ _ := LocalInteraction.ext fun _ _ ↦ sub_eq_add_neg _ _
  neg_add_cancel _ := LocalInteraction.ext fun _ _ ↦ neg_add_cancel _
  add_comm _ _ := LocalInteraction.ext fun _ _ ↦ add_comm _ _
/-- Pointwise product of local interactions. -/
instance instMulLocalInteraction : Mul (LocalInteraction S) := ⟨fun Φ Ψ ↦
  ⟨fun A ω ↦ Φ A ω * Ψ A ω, fun A ω ω' h ↦ by rw [Φ.isLocal A ω ω' h, Ψ.isLocal A ω ω' h]⟩⟩
/-- Real scalar multiple of a local interaction. -/
instance instSMulRealLocalInteraction : SMul ℝ (LocalInteraction S) :=
  ⟨fun c Φ ↦ ⟨fun A ω ↦ c * Φ A ω, fun A ω ω' h ↦ by rw [Φ.isLocal A ω ω' h]⟩⟩
@[simp] theorem LocalInteraction.zero_apply (A ω) : (0 : LocalInteraction S) A ω = 0 := by rfl
@[simp] theorem LocalInteraction.add_apply (Φ Ψ : LocalInteraction S) (A ω) :
    (Φ + Ψ) A ω = Φ A ω + Ψ A ω := by rfl
@[simp] theorem LocalInteraction.neg_apply (Φ : LocalInteraction S) (A ω) :
    (-Φ) A ω = -Φ A ω := by rfl
@[simp] theorem LocalInteraction.sub_apply (Φ Ψ : LocalInteraction S) (A ω) :
    (Φ - Ψ) A ω = Φ A ω - Ψ A ω := by rfl
@[simp] theorem LocalInteraction.mul_apply (Φ Ψ : LocalInteraction S) (A ω) :
    (Φ * Ψ) A ω = Φ A ω * Ψ A ω := by rfl
@[simp] theorem LocalInteraction.smul_apply (c : ℝ) (Φ : LocalInteraction S) (A ω) :
    (c • Φ) A ω = c * Φ A ω := by rfl
@[simp] theorem LocalInteraction.sum_apply {ι : Type*} (I : Finset ι)
    (Φ : ι → LocalInteraction S) (A ω) : (∑ i ∈ I, Φ i) A ω = ∑ i ∈ I, Φ i A ω := by
  classical
  induction I using Finset.induction_on with | empty => rfl | insert _ _ h ih => simp [h, ih]
/-- Post-composition `f(Φ)` of a local interaction with `f : ℝ → ℝ`. -/
def LocalInteraction.mapReal (f : ℝ → ℝ) (Φ : LocalInteraction S) : LocalInteraction S :=
  ⟨fun A ω ↦ f (Φ A ω), fun A ω ω' h ↦ congrArg f (Φ.isLocal A ω ω' h)⟩
@[simp] theorem LocalInteraction.mapReal_apply (f : ℝ → ℝ) (Φ : LocalInteraction S) (A ω) :
    Φ.mapReal f A ω = f (Φ A ω) := by rfl
/-- Total Hamiltonian energy `E_Φ(ω) = ∑ A, Φ_A(ω)` induced by `Φ`. -/
def interactionHamiltonian (Φ : LocalInteraction S) (ω : S → Bool) : ℝ := ∑ A : Finset S, Φ A ω
theorem interactionHamiltonian_def (Φ : LocalInteraction S) (ω : S → Bool) :
    interactionHamiltonian Φ ω = ∑ A : Finset S, Φ A ω := by rfl
@[simp] theorem interactionHamiltonian_zero : interactionHamiltonian (0 : LocalInteraction S) = 0 :=
  by ext; simp [interactionHamiltonian]
@[simp] theorem interactionHamiltonian_add (Φ Ψ : LocalInteraction S) :
    interactionHamiltonian (Φ + Ψ) = interactionHamiltonian Φ + interactionHamiltonian Ψ := by
  ext; simp [interactionHamiltonian, Finset.sum_add_distrib]
@[simp] theorem interactionHamiltonian_neg (Φ : LocalInteraction S) :
    interactionHamiltonian (-Φ) = -interactionHamiltonian Φ := by ext; simp [interactionHamiltonian]
@[simp] theorem interactionHamiltonian_sub (Φ Ψ : LocalInteraction S) :
    interactionHamiltonian (Φ - Ψ) = interactionHamiltonian Φ - interactionHamiltonian Ψ := by
  ext; simp [interactionHamiltonian, Finset.sum_sub_distrib]
@[simp] theorem interactionHamiltonian_smul (c : ℝ) (Φ : LocalInteraction S) :
    interactionHamiltonian (c • Φ) = c • interactionHamiltonian Φ := by
  ext; simp [interactionHamiltonian, Finset.mul_sum]
@[simp] theorem interactionHamiltonian_sum {ι : Type*} (I : Finset ι)
    (Φ : ι → LocalInteraction S) :
    interactionHamiltonian (∑ i ∈ I, Φ i) = ∑ i ∈ I, interactionHamiltonian (Φ i) := by
  classical
  induction I using Finset.induction_on with | empty => simp | insert _ _ h ih => simp [h, ih]
/-- Two local interactions are disjoint if on each region at least one vanishes identically. -/
def AreDisjointInteractions (Φ Ψ : LocalInteraction S) : Prop :=
  ∀ A : Finset S, (∀ ω, Φ A ω = 0) ∨ (∀ ω, Ψ A ω = 0)
theorem areDisjointInteractions_def (Φ Ψ : LocalInteraction S) :
    AreDisjointInteractions Φ Ψ = ∀ A : Finset S, (∀ ω, Φ A ω = 0) ∨ (∀ ω, Ψ A ω = 0) := by rfl
@[simp] theorem areDisjointInteractions_iff {Φ Ψ : LocalInteraction S} :
    AreDisjointInteractions Φ Ψ ↔ ∀ A : Finset S, (∀ ω, Φ A ω = 0) ∨ (∀ ω, Ψ A ω = 0) := by rfl
/-- A local interaction is single-site if `Φ_A = 0` whenever `A` is not a singleton. -/
def IsSingleSiteInteraction (Φ : LocalInteraction S) : Prop :=
  ∀ A : Finset S, (¬ ∃ x : S, A = {x}) → ∀ ω, Φ A ω = 0
theorem isSingleSiteInteraction_def (Φ : LocalInteraction S) :
    IsSingleSiteInteraction Φ = ∀ A : Finset S, (¬ ∃ x : S, A = {x}) → ∀ ω, Φ A ω = 0 := by rfl
@[simp] theorem isSingleSiteInteraction_iff {Φ : LocalInteraction S} :
    IsSingleSiteInteraction Φ ↔ ∀ A : Finset S, (¬ ∃ x : S, A = {x}) → ∀ ω, Φ A ω = 0 := by rfl
theorem IsSingleSiteInteraction.neg {Φ : LocalInteraction S} (hΦ : IsSingleSiteInteraction Φ) :
    IsSingleSiteInteraction (-Φ) := fun A hA ω ↦ by simp [hΦ A hA ω]
theorem interactionHamiltonian_eq_sum_singletons {Φ : LocalInteraction S}
    (hΦ : IsSingleSiteInteraction Φ) (ω : S → Bool) :
    interactionHamiltonian Φ ω = ∑ x : S, Φ {x} (fun _ ↦ ω x) := by
  classical
  rw [interactionHamiltonian_def, (Finset.sum_subset (Finset.subset_univ _) fun A _ hnotmem ↦
    hΦ A (fun ⟨x, hx⟩ ↦ hnotmem
      (hx ▸ Finset.mem_image_of_mem (fun y ↦ ({y} : Finset S)) (Finset.mem_univ x))) ω).symm,
    Finset.sum_image fun _ _ _ _ hxy ↦ Finset.singleton_injective hxy]
  exact Finset.sum_congr rfl fun x _ ↦
    Φ.isLocal {x} ω (fun _ ↦ ω x) fun y hy ↦ congrArg ω (Finset.mem_singleton.mp hy)
/-- Single-site Bernoulli marginal induced at site `x` by `Φ` at inverse temperature `β`. -/
noncomputable def singleSiteBernoulli (Φ : LocalInteraction S) (β : ℝ) (x : S) (b : Bool) : ℝ :=
  Real.exp (-β * Φ {x} (fun _ ↦ b)) /
    (Real.exp (-β * Φ {x} (fun _ ↦ true)) + Real.exp (-β * Φ {x} (fun _ ↦ false)))
theorem singleSiteBernoulli_def (Φ : LocalInteraction S) (β : ℝ) (x : S) (b : Bool) :
    singleSiteBernoulli Φ β x b = Real.exp (-β * Φ {x} (fun _ ↦ b)) /
      (Real.exp (-β * Φ {x} (fun _ ↦ true)) + Real.exp (-β * Φ {x} (fun _ ↦ false))) := by rfl
theorem isProbDist_singleSiteBernoulli (Φ : LocalInteraction S) (β : ℝ) (x : S) :
    IsProbDist (singleSiteBernoulli Φ β x) := by
  rw [isProbDist_iff]
  have hd : 0 < Real.exp (-β * Φ {x} (fun _ ↦ true)) + Real.exp (-β * Φ {x} (fun _ ↦ false)) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  exact ⟨fun _ ↦ div_nonneg (Real.exp_pos _).le hd.le, by
    rw [Fintype.sum_bool, singleSiteBernoulli_def, singleSiteBernoulli_def, ← add_div,
      div_self hd.ne']⟩
theorem singleSiteBernoulli_eq_half (Φ : LocalInteraction S) (β : ℝ) (x : S)
    (h : Φ {x} (fun _ ↦ true) = Φ {x} (fun _ ↦ false)) (b : Bool) :
    singleSiteBernoulli Φ β x b = 1 / 2 := by
  have hexp : Real.exp (-β * Φ {x} (fun _ ↦ false)) ≠ 0 := (Real.exp_pos _).ne'
  cases b <;> { rw [singleSiteBernoulli_def, h]; field_simp [hexp]; ring }
theorem boltzmannDist_singleSite_eq_prod [DecidableEq S] {Φ : LocalInteraction S}
    (hΦ : IsSingleSiteInteraction Φ) (β : ℝ) (ω : S → Bool) :
    boltzmannDist (interactionHamiltonian Φ) β ω = ∏ x : S, singleSiteBernoulli Φ β x (ω x) := by
  rw [boltzmannDist_apply, partitionFunction_def]
  have hnum : ∀ ω' : S → Bool, Real.exp (-β * interactionHamiltonian Φ ω') =
      ∏ x : S, Real.exp (-β * Φ {x} (fun _ ↦ ω' x)) := fun ω' ↦ by
    rw [interactionHamiltonian_eq_sum_singletons hΦ ω', Finset.mul_sum, Real.exp_sum]
  simp_rw [hnum, ← Fintype.prod_sum (fun (x : S) (b : Bool) ↦ Real.exp (-β * Φ {x} (fun _ ↦ b))),
    Fintype.sum_bool, ← Finset.prod_div_distrib, ← singleSiteBernoulli_def]
theorem boltzmannDist_neg_singleSite_eq_prod [DecidableEq S] {Φ : LocalInteraction S}
    (hΦ : IsSingleSiteInteraction Φ) (β : ℝ) (ω : S → Bool) :
    boltzmannDist (-interactionHamiltonian Φ) β ω =
      ∏ x : S, singleSiteBernoulli (-Φ) β x (ω x) :=
  interactionHamiltonian_neg Φ ▸ boltzmannDist_singleSite_eq_prod hΦ.neg β ω
end Interactions
/-! ### Classical Ising Model on `Fin d → ZMod n` -/
/-- Signed coordinate unit offsets `± e_i` in `Fin d → ZMod n`. -/
def isingUnitOffsets (d n : ℕ) : Finset (Fin d → ZMod n) :=
  (Finset.univ : Finset (Fin d × Bool)).image
    fun p ↦ Pi.single p.1 (if p.2 then (1 : ZMod n) else (-1 : ZMod n))
theorem isingUnitOffsets_def (d n : ℕ) :
    isingUnitOffsets d n = (Finset.univ : Finset (Fin d × Bool)).image
      fun p ↦ Pi.single p.1 (if p.2 then (1 : ZMod n) else (-1 : ZMod n)) := by rfl

section ToricIsing
variable {d n : ℕ}
@[simp] theorem mem_isingUnitOffsets_iff {e : Fin d → ZMod n} : e ∈ isingUnitOffsets d n ↔
    ∃ (i : Fin d) (b : Bool), Pi.single i (if b then (1 : ZMod n) else (-1 : ZMod n)) = e := by
  simp [isingUnitOffsets, Prod.exists]
private lemma neg_mem_isingUnitOffsets_iff {e : Fin d → ZMod n} :
    -e ∈ isingUnitOffsets d n ↔ e ∈ isingUnitOffsets d n := by
  have hneg : ∀ x : Fin d → ZMod n, x ∈ isingUnitOffsets d n → -x ∈ isingUnitOffsets d n := by
    intro x hx; obtain ⟨i, b, rfl⟩ := mem_isingUnitOffsets_iff.mp hx
    refine mem_isingUnitOffsets_iff.mpr ⟨i, !b, ?_⟩
    ext j; by_cases hj : j = i <;> [({ subst hj; cases b <;> simp }); simp [hj]]
  exact ⟨fun h ↦ neg_neg e ▸ hneg (-e) h, hneg e⟩
private lemma natCast_zmod_ne_zero {k : ℕ} (hk0 : 0 < k) (hkn : k < n) : (k : ZMod n) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  intro h; have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkn, ZMod.val_zero] at hv; omega
/-- Nearest-neighbor set `N(x) = {x + e : e ∈ N(0)}` in `Fin d → ZMod n`. -/
def isingNeighbors (x : Fin d → ZMod n) : Finset (Fin d → ZMod n) :=
  (isingUnitOffsets d n).image (x + ·)
theorem isingNeighbors_def (x : Fin d → ZMod n) :
    isingNeighbors x = (isingUnitOffsets d n).image (x + ·) := by rfl
@[simp] theorem mem_isingNeighbors_iff {x y : Fin d → ZMod n} :
    y ∈ isingNeighbors x ↔ y - x ∈ isingUnitOffsets d n := by
  simp only [isingNeighbors, Finset.mem_image]
  exact ⟨fun ⟨e, he, hxe⟩ ↦ by simpa [← hxe] using he, fun h ↦ ⟨y - x, h, add_sub_cancel x y⟩⟩
theorem mem_isingNeighbors_comm {x y : Fin d → ZMod n} :
    y ∈ isingNeighbors x ↔ x ∈ isingNeighbors y := by
  rw [mem_isingNeighbors_iff, mem_isingNeighbors_iff, ← neg_mem_isingUnitOffsets_iff, neg_sub]
theorem notMem_isingNeighbors_self (hn : 2 ≤ n) (x : Fin d → ZMod n) : x ∉ isingNeighbors x := by
  rw [mem_isingNeighbors_iff, sub_self, mem_isingUnitOffsets_iff]; rintro ⟨i, b, h⟩
  have hi := congrFun h i; simp only [Pi.single_eq_same, Pi.zero_apply] at hi
  have h1 : (1 : ZMod n) ≠ 0 := by simpa using natCast_zmod_ne_zero (n := n) (k := 1) (by omega) hn
  cases b <;> simp [h1] at hi
/-- Sum `σ_x(ω) = ∑_{y ∈ N(x)} ω_y` of neighboring Ising spins. -/
def isingNeighborSpinSum (x : Fin d → ZMod n) (ω : (Fin d → ZMod n) → Bool) : ℝ :=
  ∑ y ∈ isingNeighbors x, isingSpin (ω y)
theorem isingNeighborSpinSum_def (x : Fin d → ZMod n) (ω : (Fin d → ZMod n) → Bool) :
    isingNeighborSpinSum x ω = ∑ y ∈ isingNeighbors x, isingSpin (ω y) := by rfl
/-- Classical toric Ising Hamiltonian on `Fin d → ZMod n` with coupling `J` and field `h`. -/
def isingGridHamiltonian [NeZero n] (J h : ℝ) (ω : (Fin d → ZMod n) → Bool) : ℝ :=
  -(∑ x : Fin d → ZMod n, ∑ y ∈ isingNeighbors x, J * isingSpin (ω x) * isingSpin (ω y)) -
    h * ∑ x : Fin d → ZMod n, isingSpin (ω x)
theorem isingGridHamiltonian_def [NeZero n] (J h : ℝ) (ω : (Fin d → ZMod n) → Bool) :
    isingGridHamiltonian J h ω =
      -(∑ x : Fin d → ZMod n, ∑ y ∈ isingNeighbors x, J * isingSpin (ω x) * isingSpin (ω y)) -
        h * ∑ x : Fin d → ZMod n, isingSpin (ω x) := by rfl
/-- Closed star region `{x} ∪ N(x)` around a site `x` in `Fin d → ZMod n`. -/
def isingStarRegion (x : Fin d → ZMod n) : Finset (Fin d → ZMod n) := insert x (isingNeighbors x)
theorem isingStarRegion_def (x : Fin d → ZMod n) :
    isingStarRegion x = insert x (isingNeighbors x) := by rfl
@[simp] theorem mem_isingStarRegion_iff {x y : Fin d → ZMod n} :
    y ∈ isingStarRegion x ↔ y = x ∨ y ∈ isingNeighbors x := by simp [isingStarRegion]
theorem mem_isingStarRegion_comm {x y : Fin d → ZMod n} :
    y ∈ isingStarRegion x ↔ x ∈ isingStarRegion y := by
  rw [mem_isingStarRegion_iff, mem_isingStarRegion_iff, eq_comm, mem_isingNeighbors_comm]
private lemma add_single_mem_isingStarRegion (x : Fin d → ZMod n) (i : Fin d) (b : Bool) :
    x + Pi.single i (if b then (1 : ZMod n) else -1) ∈ isingStarRegion x :=
  mem_isingStarRegion_iff.mpr <| .inr <| mem_isingNeighbors_iff.mpr <|
    (add_sub_cancel_left x _).symm ▸ mem_isingUnitOffsets_iff.mpr ⟨i, b, rfl⟩
theorem one_lt_card_isingStarRegion (hd : 1 ≤ d) (hn : 2 ≤ n) (x : Fin d → ZMod n) :
    1 < (isingStarRegion x).card := by
  let i₀ : Fin d := ⟨0, by omega⟩
  have hne : x ≠ x + Pi.single i₀ 1 := fun h ↦ by
    have hi := congrFun h i₀; simp only [Pi.add_apply, Pi.single_eq_same, left_eq_add] at hi
    exact natCast_zmod_ne_zero (n := n) (k := 1) (by omega) hn (by simpa using hi)
  exact Finset.one_lt_card_iff.mpr ⟨x, _, by simp,
    by simpa using add_single_mem_isingStarRegion x i₀ true, hne⟩

theorem isingStarRegion_injective (hdn : (2 ≤ d ∧ 2 ≤ n) ∨ (1 ≤ d ∧ 4 ≤ n)) :
    Function.Injective (isingStarRegion (d := d) (n := n)) := by
  intro x y hxy; by_contra hne
  obtain ⟨i, b, hi⟩ := mem_isingUnitOffsets_iff.mp (mem_isingNeighbors_iff.mp
    ((mem_isingStarRegion_iff.mp (hxy ▸ mem_isingStarRegion_iff.mpr (.inl rfl))).resolve_left hne))
  set s : ZMod n := if b then 1 else -1
  have h1 : (1 : ZMod n) ≠ 0 := by
    simpa using natCast_zmod_ne_zero (n := n) (k := 1) (by omega) (by omega)
  have hs_ne : s ≠ 0 := by cases b <;> simp [s, h1]
  rcases hdn with ⟨hd, _⟩ | ⟨_, hn⟩
  · let j : Fin d := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hji : j ≠ i := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [j] at hv; split_ifs at hv <;> simp_all
    let z : Fin d → ZMod n := x + Pi.single j 1
    have hzin : z ∈ isingStarRegion y :=
      hxy ▸ by simpa [z] using add_single_mem_isingStarRegion x j true
    have hzy : z - y = Pi.single i s + Pi.single j 1 := by rw [← hi.symm]; dsimp [z]; abel
    have hzi : (z - y) i = s := by rw [hzy]; simp [Pi.single_eq_of_ne hji.symm]
    have hzj : (z - y) j = 1 := by rw [hzy]; simp [Pi.single_eq_of_ne hji]
    rcases mem_isingStarRegion_iff.mp hzin with hzy0 | hz_nb
    · rw [hzy0, sub_self, Pi.zero_apply] at hzj; exact h1 hzj.symm
    · obtain ⟨k, _, hk⟩ := mem_isingUnitOffsets_iff.mp (mem_isingNeighbors_iff.mp hz_nb)
      by_cases hki : k = i
      · subst hki; exact h1 (by simpa [Pi.single_eq_of_ne hji, hzj] using (congrFun hk j).symm)
      · exact hs_ne (by simpa [Pi.single_eq_of_ne (Ne.symm hki), hzi] using (congrFun hk i).symm)
  · let z : Fin d → ZMod n := x + Pi.single i s
    have hzin : z ∈ isingStarRegion y := hxy ▸ add_single_mem_isingStarRegion x i b
    have hzi : (z - y) i = s + s := by
      have hzy : z - y = (x - y) + Pi.single i s := by dsimp [z]; abel
      rw [hzy, hi.symm, Pi.add_apply, Pi.single_eq_same]
    have h2 : (2 : ZMod n) ≠ 0 := natCast_zmod_ne_zero (k := 2) (by omega) (by omega)
    have h3 : (3 : ZMod n) ≠ 0 := natCast_zmod_ne_zero (k := 3) (by omega) (by omega)
    have hss : s + s ≠ 0 := by
      cases b <;> simp only [s, ↓reduceIte, Bool.false_eq_true] <;> intro h <;>
        [exact h2 (by linear_combination -h); exact h2 (by linear_combination h)]
    rcases mem_isingStarRegion_iff.mp hzin with hzy0 | hz_nb
    · rw [hzy0, sub_self, Pi.zero_apply] at hzi; exact hss hzi.symm
    · obtain ⟨k, b', hk⟩ := mem_isingUnitOffsets_iff.mp (mem_isingNeighbors_iff.mp hz_nb)
      have hki_eq := (congrFun hk i).trans hzi
      by_cases hki : k = i
      · subst hki; rw [Pi.single_eq_same] at hki_eq
        cases b <;> cases b' <;> simp only [s, ↓reduceIte, Bool.false_eq_true] at hki_eq
        · exact h1 (by linear_combination hki_eq)
        · exact h3 (by linear_combination hki_eq)
        · exact h3 (by linear_combination -hki_eq)
        · exact h1 (by linear_combination -hki_eq)
      · rw [Pi.single_eq_of_ne (Ne.symm hki)] at hki_eq; exact hss hki_eq.symm
end ToricIsing

/-- Single-site external-field interaction `Φ^(I)` of the toric Ising model. -/
noncomputable def isingFieldInteraction (d n : ℕ) [NeZero n] (h : ℝ) :
    LocalInteraction (Fin d → ZMod n) where
  potential A ω := if hx : ∃ x, A = {x} then -h * isingSpin (ω hx.choose) else 0
  isLocal A ω ω' hω := by
    split_ifs with hx
    · let c := hx.choose; rw [hω c (hx.choose_spec ▸ Finset.mem_singleton_self c)]
    · rfl
/-- Star-neighborhood coupling interaction `Φ^(II)` of the toric Ising model. -/
noncomputable def isingStarInteraction (d n : ℕ) [NeZero n] (J : ℝ) :
    LocalInteraction (Fin d → ZMod n) where
  potential A ω := if hx : ∃ x, A = isingStarRegion x then
      -J * isingSpin (ω hx.choose) * isingNeighborSpinSum hx.choose ω else 0
  isLocal A ω ω' hω := by
    split_ifs with hx
    · let c := hx.choose; have hc : A = isingStarRegion c := hx.choose_spec
      rw [hω c (hc ▸ mem_isingStarRegion_iff.mpr (.inl rfl)),
        show isingNeighborSpinSum c ω = isingNeighborSpinSum c ω' from Finset.sum_congr rfl
          fun y hy ↦ congrArg isingSpin (hω y (hc ▸ mem_isingStarRegion_iff.mpr (.inr hy)))]
    · rfl

section IsingPotentials
variable {d n : ℕ} [NeZero n]
@[simp] theorem isingFieldInteraction_singleton (h : ℝ) (x : Fin d → ZMod n)
    (ω : (Fin d → ZMod n) → Bool) : isingFieldInteraction d n h {x} ω = -h * isingSpin (ω x) := by
  change (if hx : ∃ y, ({x} : Finset _) = {y} then -h * isingSpin (ω hx.choose) else 0) = _
  split_ifs with hx <;>
    [rw [Finset.singleton_injective hx.choose_spec.symm]; exact False.elim (hx ⟨x, rfl⟩)]
theorem isingFieldInteraction_of_ne_singleton (h : ℝ) {A : Finset (Fin d → ZMod n)}
    (hA : ∀ x, A ≠ {x}) (ω : (Fin d → ZMod n) → Bool) : isingFieldInteraction d n h A ω = 0 := by
  change (if hx : ∃ y, A = {y} then -h * isingSpin (ω hx.choose) else 0) = 0
  split_ifs with hx <;> [exact False.elim (hA hx.choose hx.choose_spec); rfl]
theorem isSingleSiteInteraction_isingFieldInteraction (h : ℝ) :
    IsSingleSiteInteraction (isingFieldInteraction d n h) :=
  fun _ hA ω ↦ isingFieldInteraction_of_ne_singleton h (fun x hx ↦ hA ⟨x, hx⟩) ω
theorem isingStarInteraction_starRegion (hdn : (2 ≤ d ∧ 2 ≤ n) ∨ (1 ≤ d ∧ 4 ≤ n)) (J : ℝ)
    (x : Fin d → ZMod n) (ω : (Fin d → ZMod n) → Bool) :
    isingStarInteraction d n J (isingStarRegion x) ω =
      -J * isingSpin (ω x) * isingNeighborSpinSum x ω := by
  change (if hx : ∃ y, isingStarRegion x = isingStarRegion y then
    -J * isingSpin (ω hx.choose) * isingNeighborSpinSum hx.choose ω else 0) = _
  split_ifs with hx <;>
    [rw [isingStarRegion_injective hdn hx.choose_spec.symm]; exact False.elim (hx ⟨x, rfl⟩)]
theorem isingStarInteraction_of_ne_starRegion (J : ℝ) {A : Finset (Fin d → ZMod n)}
    (hA : ∀ x, A ≠ isingStarRegion x) (ω : (Fin d → ZMod n) → Bool) :
    isingStarInteraction d n J A ω = 0 := by
  change (if hx : ∃ y, A = isingStarRegion y then
    -J * isingSpin (ω hx.choose) * isingNeighborSpinSum hx.choose ω else 0) = 0
  split_ifs with hx <;> [exact False.elim (hA hx.choose hx.choose_spec); rfl]
theorem areDisjointInteractions_isingField_isingStar (hdn : (2 ≤ d ∧ 2 ≤ n) ∨ (1 ≤ d ∧ 4 ≤ n))
    (h J : ℝ) :
    AreDisjointInteractions (isingFieldInteraction d n h) (isingStarInteraction d n J) :=
  fun A ↦ if hA : ∃ x, A = {x} then .inr fun ω ↦ by
    obtain ⟨x, rfl⟩ := hA; refine isingStarInteraction_of_ne_starRegion J (fun y hy ↦ ?_) ω
    have hc := one_lt_card_isingStarRegion (by omega) (by omega) y
    rw [← hy, Finset.card_singleton] at hc; omega
  else .inl fun ω ↦ isingFieldInteraction_of_ne_singleton h (fun x hx ↦ hA ⟨x, hx⟩) ω
theorem interactionHamiltonian_isingStarInteraction (hdn : (2 ≤ d ∧ 2 ≤ n) ∨ (1 ≤ d ∧ 4 ≤ n))
    (J : ℝ) (ω : (Fin d → ZMod n) → Bool) : interactionHamiltonian (isingStarInteraction d n J) ω =
      -(∑ x : Fin d → ZMod n, ∑ y ∈ isingNeighbors x, J * isingSpin (ω x) * isingSpin (ω y)) := by
  rw [interactionHamiltonian_def, (Finset.sum_subset (Finset.subset_univ _) fun A _ hnotmem ↦
    isingStarInteraction_of_ne_starRegion J
      (fun x hx ↦ hnotmem (hx ▸ Finset.mem_image_of_mem isingStarRegion (Finset.mem_univ x)))
      ω).symm, Finset.sum_image fun _ _ _ _ hxy ↦ isingStarRegion_injective hdn hxy]
  simp_rw [isingStarInteraction_starRegion hdn, isingNeighborSpinSum_def, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem interactionHamiltonian_isingField_add_isingStar (hdn : (2 ≤ d ∧ 2 ≤ n) ∨ (1 ≤ d ∧ 4 ≤ n))
    (J h : ℝ) : interactionHamiltonian (isingFieldInteraction d n h + isingStarInteraction d n J) =
      isingGridHamiltonian J h := by
  ext ω; rw [interactionHamiltonian_add, Pi.add_apply,
    interactionHamiltonian_eq_sum_singletons (isSingleSiteInteraction_isingFieldInteraction h),
    interactionHamiltonian_isingStarInteraction hdn, isingGridHamiltonian_def]
  simp only [isingFieldInteraction_singleton, ← Finset.mul_sum]; ring
end IsingPotentials

theorem isingStarRegion_fin1_zmod2_eq_univ :
    ∀ x : Fin 1 → ZMod 2, isingStarRegion x = Finset.univ := by decide
theorem isingStarRegion_zero_eq_one_fin1_zmod2 :
    isingStarRegion (0 : Fin 1 → ZMod 2) = isingStarRegion (fun _ ↦ (1 : ZMod 2)) := by decide
theorem not_exists_isingStarDecomposition_fin1_zmod2 {J : ℝ} (hJ : J ≠ 0) (h : ℝ) :
    ¬ ∃ Φ : LocalInteraction (Fin 1 → ZMod 2),
      (∀ x ω, Φ (isingStarRegion x) ω = -J * isingSpin (ω x) * isingNeighborSpinSum x ω) ∧
      (∀ x ω, Φ {x} ω = -h * isingSpin (ω x)) ∧
      (∀ A, (∀ x, A ≠ {x}) → (∀ x, A ≠ isingStarRegion x) → ∀ ω, Φ A ω = 0) ∧
      interactionHamiltonian Φ = isingGridHamiltonian J h := by
  rintro ⟨Φ, hstar, hsingle, hzero, heq⟩
  let x₀ : Fin 1 → ZMod 2 := 0; let x₁ : Fin 1 → ZMod 2 := fun _ ↦ 1
  let ω₀ : (Fin 1 → ZMod 2) → Bool := fun _ ↦ true
  have huniv : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {x₀, x₁} := by decide
  have hnb0 : isingNeighbors x₀ = {x₁} := by decide
  have hstar0 : Φ {x₀, x₁} ω₀ = -J := by
    have hs := hstar x₀ ω₀; rw [isingStarRegion_fin1_zmod2_eq_univ, huniv] at hs
    simpa [ω₀, isingNeighborSpinSum_def, hnb0, isingSpin_true] using hs
  have hval := congrFun heq ω₀
  rw [interactionHamiltonian_def,
    show (Finset.univ : Finset (Finset (Fin 1 → ZMod 2))) = {∅, {x₀}, {x₁}, {x₀, x₁}} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, hzero ∅ (by decide) (by decide) ω₀, hsingle x₀ ω₀, hsingle x₁ ω₀, hstar0,
    isingGridHamiltonian_def, huniv, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    hnb0, show isingNeighbors x₁ = {x₀} by decide] at hval
  simp only [ω₀, Finset.sum_singleton, isingSpin_true] at hval; exact hJ (by linarith)

/-! ### Glauber Dynamics and Detailed Balance -/

section Glauber
variable {S : Type*} [DecidableEq S]
/-- Flip the Boolean spin of configuration `ω` at site `x`. -/
def flipSite (ω : S → Bool) (x : S) : S → Bool := Function.update ω x (!ω x)
theorem flipSite_def (ω : S → Bool) (x : S) : flipSite ω x = Function.update ω x (!ω x) := by rfl
@[simp] theorem flipSite_same (ω : S → Bool) (x : S) : flipSite ω x x = !ω x := by
  rw [flipSite_def]; exact Function.update_self x (!ω x) ω
@[simp] theorem flipSite_ne (ω : S → Bool) {x y : S} (h : y ≠ x) : flipSite ω x y = ω y := by
  rw [flipSite_def]; exact Function.update_of_ne h (!ω x) ω
@[simp] theorem flipSite_flipSite (ω : S → Bool) (x : S) : flipSite (flipSite ω x) x = ω := by
  ext y; by_cases hy : y = x <;> [({ subst hy; simp }); simp [hy]]
/-- Local energy `E_x(ω) = ∑_{A ∋ x} Φ_A(ω)` of `ω` at site `x`. -/
def localEnergy [Fintype S] (Φ : LocalInteraction S) (x : S) (ω : S → Bool) : ℝ :=
  ∑ A : Finset S with x ∈ A, Φ A ω
theorem localEnergy_def [Fintype S] (Φ : LocalInteraction S) (x : S) (ω : S → Bool) :
    localEnergy Φ x ω = ∑ A : Finset S with x ∈ A, Φ A ω := by rfl
@[simp] theorem localEnergy_add [Fintype S] (Φ Ψ : LocalInteraction S) (x : S) (ω : S → Bool) :
    localEnergy (Φ + Ψ) x ω = localEnergy Φ x ω + localEnergy Ψ x ω := by
  simp [localEnergy_def, Finset.sum_add_distrib]
/-- Energy difference `ΔE_x(ω) = E(flipSite ω x) - E(ω)` caused by flipping site `x`. -/
def deltaEnergy (E : (S → Bool) → ℝ) (x : S) (ω : S → Bool) : ℝ := E (flipSite ω x) - E ω
theorem deltaEnergy_def (E : (S → Bool) → ℝ) (x : S) (ω : S → Bool) :
    deltaEnergy E x ω = E (flipSite ω x) - E ω := by rfl
@[simp] theorem deltaEnergy_flipSite (E : (S → Bool) → ℝ) (x : S) (ω : S → Bool) :
    deltaEnergy E x (flipSite ω x) = -deltaEnergy E x ω := by
  rw [deltaEnergy_def, deltaEnergy_def, flipSite_flipSite]; ring
theorem deltaEnergy_interactionHamiltonian [Fintype S] (Φ : LocalInteraction S) (x : S)
    (ω : S → Bool) : deltaEnergy (interactionHamiltonian Φ) x ω =
      localEnergy Φ x (flipSite ω x) - localEnergy Φ x ω := by
  rw [deltaEnergy_def, interactionHamiltonian_def, interactionHamiltonian_def,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset S)) (fun A ↦ x ∈ A)
      (fun A ↦ Φ A (flipSite ω x)),
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset S)) (fun A ↦ x ∈ A)
      (fun A ↦ Φ A ω)]
  have hrest : (∑ A ∈ Finset.univ.filter (fun A : Finset S ↦ x ∉ A), Φ A (flipSite ω x)) =
      ∑ A ∈ Finset.univ.filter (fun A : Finset S ↦ x ∉ A), Φ A ω :=
    Finset.sum_congr rfl fun A hA ↦ Φ.isLocal A (flipSite ω x) ω fun y hy ↦
      flipSite_ne ω fun hyx ↦ (Finset.mem_filter.mp hA).2 (hyx ▸ hy)
  rw [hrest, localEnergy_def, localEnergy_def]; ring
end Glauber

section IsingGlauber
variable {d n : ℕ} [NeZero n]
theorem localEnergy_isingField_add_isingStar (hdn : (2 ≤ d ∧ 2 ≤ n) ∨ (1 ≤ d ∧ 4 ≤ n)) (J h : ℝ)
    (x : Fin d → ZMod n) (ω : (Fin d → ZMod n) → Bool) :
    localEnergy (isingFieldInteraction d n h + isingStarInteraction d n J) x ω =
      -h * isingSpin (ω x) - 2 * J * isingSpin (ω x) * isingNeighborSpinSum x ω -
        J * ∑ y ∈ isingNeighbors x, ∑ z ∈ (isingNeighbors y).erase x,
          isingSpin (ω y) * isingSpin (ω z) := by
  rw [localEnergy_add]
  have hfield : localEnergy (isingFieldInteraction d n h) x ω = -h * isingSpin (ω x) := by
    rw [localEnergy_def, Finset.sum_eq_single {x}]
    · exact isingFieldInteraction_singleton h x ω
    · intro A hA hAx; refine isingFieldInteraction_of_ne_singleton h (fun y hy ↦ hAx ?_) ω
      have hxA := (Finset.mem_filter.mp hA).2; rw [hy, Finset.mem_singleton] at hxA
      exact hy.trans (congrArg singleton hxA.symm)
    · exact fun hx ↦ False.elim (hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩))
  have hstar : localEnergy (isingStarInteraction d n J) x ω =
      -2 * J * isingSpin (ω x) * isingNeighborSpinSum x ω -
        J * ∑ y ∈ isingNeighbors x, ∑ z ∈ (isingNeighbors y).erase x,
          isingSpin (ω y) * isingSpin (ω z) := by
    rw [localEnergy_def, (Finset.sum_subset (fun A hA ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_isingStarRegion_comm.mp hy⟩)
      (fun A hA hnotmem ↦ isingStarInteraction_of_ne_starRegion J (fun y hy ↦ hnotmem
        (hy ▸ Finset.mem_image_of_mem isingStarRegion
          (mem_isingStarRegion_comm.mp (hy ▸ (Finset.mem_filter.mp hA).2)))) ω)).symm,
      Finset.sum_image fun _ _ _ _ huv ↦ isingStarRegion_injective hdn huv]
    simp_rw [isingStarInteraction_starRegion hdn]
    rw [isingStarRegion_def, Finset.sum_insert (notMem_isingNeighbors_self (by omega) x)]
    have hterm : ∀ y ∈ isingNeighbors x, -J * isingSpin (ω y) * isingNeighborSpinSum y ω =
        -J * isingSpin (ω x) * isingSpin (ω y) -
          J * ∑ z ∈ (isingNeighbors y).erase x, isingSpin (ω y) * isingSpin (ω z) := fun y hy ↦ by
      rw [isingNeighborSpinSum_def, ← Finset.add_sum_erase _ _ (mem_isingNeighbors_comm.mp hy),
        ← Finset.mul_sum]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← isingNeighborSpinSum_def]; ring
  rw [hfield, hstar]; ring

theorem deltaEnergy_isingGridHamiltonian (hn : 2 ≤ n) (J h : ℝ) (x : Fin d → ZMod n)
    (ω : (Fin d → ZMod n) → Bool) :
    deltaEnergy (isingGridHamiltonian (d := d) (n := n) J h) x ω =
      2 * h * isingSpin (ω x) + 4 * J * isingSpin (ω x) * isingNeighborSpinSum x ω := by
  rw [deltaEnergy_def, isingGridHamiltonian_def, isingGridHamiltonian_def]
  have hsf : isingSpin (flipSite ω x x) = -isingSpin (ω x) := by rw [flipSite_same, isingSpin_not]
  have hfield : (∑ u : Fin d → ZMod n, isingSpin (flipSite ω x u)) -
      ∑ u : Fin d → ZMod n, isingSpin (ω u) = -2 * isingSpin (ω x) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x]
    · rw [hsf]; ring
    · intro u _ hux; simp [flipSite_ne ω hux]
    · exact fun hx ↦ False.elim (hx (Finset.mem_univ x))
  let f := fun (ω' : (Fin d → ZMod n) → Bool) u ↦
    ∑ v ∈ isingNeighbors u, J * isingSpin (ω' u) * isingSpin (ω' v)
  have hself : f ω x - f (flipSite ω x) x = 2 * J * isingSpin (ω x) * isingNeighborSpinSum x ω := by
    dsimp [f]; rw [← Finset.sum_sub_distrib, isingNeighborSpinSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvx : v ≠ x := by rintro rfl; exact notMem_isingNeighbors_self hn v hv
    rw [hsf, flipSite_ne ω hvx]; ring
  have hother : ∑ u ∈ (Finset.univ : Finset (Fin d → ZMod n)).erase x, (f ω u - f (flipSite ω x) u)
      = 2 * J * isingSpin (ω x) * isingNeighborSpinSum x ω := by
    rw [(Finset.sum_subset (fun u hu ↦ Finset.mem_erase.mpr
        ⟨by rintro rfl; exact notMem_isingNeighbors_self hn u hu, Finset.mem_univ u⟩)
      (fun u hu hnotnb ↦ by
        dsimp [f]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hvx : v ≠ x := by rintro rfl; exact hnotnb (mem_isingNeighbors_comm.mp hv)
        rw [flipSite_ne ω (Finset.mem_erase.mp hu).1, flipSite_ne ω hvx, sub_self])).symm,
      isingNeighborSpinSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hux : u ≠ x := by rintro rfl; exact notMem_isingNeighbors_self hn u hu
    dsimp [f]; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x]
    · rw [flipSite_ne ω hux, hsf]; ring
    · intro v _ hvx; rw [flipSite_ne ω hux, flipSite_ne ω hvx, sub_self]
    · exact fun hx ↦ False.elim (hx (mem_isingNeighbors_comm.mp hu))
  have hpair : (∑ u : Fin d → ZMod n, f ω u) - ∑ u : Fin d → ZMod n, f (flipSite ω x) u =
      4 * J * isingSpin (ω x) * isingNeighborSpinSum x ω := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hself, hother]
    ring
  dsimp [f] at hpair; linear_combination hpair - h * hfield
end IsingGlauber

/-- Glauber acceptance probability `1 / (1 + exp(-β ΔE))` as printed in the source paper. -/
noncomputable def glauberAcceptPrinted (β ΔE : ℝ) : ℝ := 1 / (1 + Real.exp (-β * ΔE))
theorem glauberAcceptPrinted_def (β ΔE : ℝ) :
    glauberAcceptPrinted β ΔE = 1 / (1 + Real.exp (-β * ΔE)) := by rfl
/-- Reversible Glauber acceptance probability `1 / (1 + exp(β ΔE))` for `boltzmannDist E β`. -/
noncomputable def glauberAcceptReversible (β ΔE : ℝ) : ℝ := 1 / (1 + Real.exp (β * ΔE))
theorem glauberAcceptReversible_def (β ΔE : ℝ) :
    glauberAcceptReversible β ΔE = 1 / (1 + Real.exp (β * ΔE)) := by rfl
theorem detailedBalance_glauberAcceptReversible {S : Type*} [Fintype S] [DecidableEq S]
    (E : (S → Bool) → ℝ) (β : ℝ) (x : S) (ω : S → Bool) :
    boltzmannDist E β ω * glauberAcceptReversible β (deltaEnergy E x ω) =
      boltzmannDist E β (flipSite ω x) *
        glauberAcceptReversible β (deltaEnergy E x (flipSite ω x)) := by
  rw [boltzmannDist_apply, boltzmannDist_apply, glauberAcceptReversible_def,
    glauberAcceptReversible_def, deltaEnergy_flipSite, deltaEnergy_def]
  set a : ℝ := -β * E ω; set b : ℝ := -β * E (flipSite ω x)
  rw [show β * (E (flipSite ω x) - E ω) = a - b by simp [a, b]; ring,
    show β * -(E (flipSite ω x) - E ω) = b - a by simp [a, b]; ring,
    div_mul_eq_mul_div, div_mul_eq_mul_div]; congr 1
  rw [mul_one_div, mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
  have ha : Real.exp a * Real.exp (b - a) = Real.exp b := by rw [← Real.exp_add]; ring_nf
  have hb : Real.exp b * Real.exp (a - b) = Real.exp a := by rw [← Real.exp_add]; ring_nf
  linear_combination ha - hb
theorem detailedBalance_glauberAcceptPrinted_neg {S : Type*} [Fintype S] [DecidableEq S]
    (E : (S → Bool) → ℝ) (β : ℝ) (x : S) (ω : S → Bool) :
    boltzmannDist (-E) β ω * glauberAcceptPrinted β (deltaEnergy E x ω) =
      boltzmannDist (-E) β (flipSite ω x) *
        glauberAcceptPrinted β (deltaEnergy E x (flipSite ω x)) := by
  have hEq : ∀ ω', glauberAcceptPrinted β (deltaEnergy E x ω') =
      glauberAcceptReversible β (deltaEnergy (-E) x ω') := fun _ ↦ by
    simp only [glauberAcceptPrinted_def, glauberAcceptReversible_def, deltaEnergy_def,
      Pi.neg_apply]; ring_nf
  rw [hEq ω, hEq (flipSite ω x)]; exact detailedBalance_glauberAcceptReversible (-E) β x ω
theorem not_detailedBalance_glauberAcceptPrinted_unit :
    let E : (Unit → Bool) → ℝ := fun ω ↦ if ω () then -1 else 1
    let ω : Unit → Bool := fun _ ↦ true
    boltzmannDist E 1 ω * glauberAcceptPrinted 1 (deltaEnergy E () ω) ≠
      boltzmannDist E 1 (flipSite ω ()) *
        glauberAcceptPrinted 1 (deltaEnergy E () (flipSite ω ())) := by
  intro E ω h
  have hZ : partitionFunction E 1 ≠ 0 := (partitionFunction_pos E 1).ne'
  have hdE : deltaEnergy E () ω = 2 := by simp [deltaEnergy_def, E, ω]; norm_num
  rw [boltzmannDist_apply, boltzmannDist_apply, deltaEnergy_flipSite, hdE,
    show E ω = -1 by simp [E, ω], show E (flipSite ω ()) = 1 by simp [E, ω],
    glauberAcceptPrinted_def, glauberAcceptPrinted_def] at h
  have hd1 : 1 + Real.exp (-1 * 2) ≠ 0 := by positivity
  have hd2 : 1 + Real.exp (-1 * -2) ≠ 0 := by positivity
  field_simp [hZ, hd1, hd2] at h
  have hl : Real.exp 1 * (1 + Real.exp 2) = Real.exp 1 + Real.exp 3 := by
    rw [mul_add, mul_one, ← Real.exp_add]; norm_num
  have hr : (1 + Real.exp (-2)) * Real.exp (-1) = Real.exp (-1) + Real.exp (-3) := by
    rw [add_mul, one_mul, ← Real.exp_add]; norm_num
  linarith [Real.exp_lt_exp.mpr (show (-1 : ℝ) < 1 by norm_num),
    Real.exp_lt_exp.mpr (show (-3 : ℝ) < 3 by norm_num)]
theorem exists_not_detailedBalance_glauberAcceptPrinted :
    ∃ (E : (Unit → Bool) → ℝ) (ω : Unit → Bool),
      boltzmannDist E 1 ω * glauberAcceptPrinted 1 (deltaEnergy E () ω) ≠
        boltzmannDist E 1 (flipSite ω ()) *
          glauberAcceptPrinted 1 (deltaEnergy E () (flipSite ω ())) :=
  ⟨fun ω ↦ if ω () then -1 else 1, fun _ ↦ true, not_detailedBalance_glauberAcceptPrinted_unit⟩

/-- For `d = 1, n = 3`, every star region `{x} ∪ N(x)` collapses to `Finset.univ`. -/
theorem isingStarRegion_fin1_zmod3_eq_univ :
    ∀ x : Fin 1 → ZMod 3, isingStarRegion x = Finset.univ := by decide

/-- Consequently, for `d = 1, n = 3` and `J ≠ 0`, no local interaction assigning `-J ω_x σ_x` to
every star region and `-h ω_x` to every singleton sums to `isingGridHamiltonian J h`. -/
theorem not_exists_isingStarDecomposition_fin1_zmod3 {J : ℝ} (hJ : J ≠ 0) (h : ℝ) :
    ¬ ∃ Φ : LocalInteraction (Fin 1 → ZMod 3),
      (∀ x ω, Φ (isingStarRegion x) ω = -J * isingSpin (ω x) * isingNeighborSpinSum x ω) ∧
      (∀ x ω, Φ {x} ω = -h * isingSpin (ω x)) ∧
      (∀ A, (∀ x, A ≠ {x}) → (∀ x, A ≠ isingStarRegion x) → ∀ ω, Φ A ω = 0) ∧
      interactionHamiltonian Φ = isingGridHamiltonian J h := by
  rintro ⟨Φ, hstar, hsingle, hzero, heq⟩
  let x₀ : Fin 1 → ZMod 3 := 0
  let x₁ : Fin 1 → ZMod 3 := fun _ ↦ 1
  let x₂ : Fin 1 → ZMod 3 := fun _ ↦ 2
  let ω₀ : (Fin 1 → ZMod 3) → Bool := fun _ ↦ true
  have huniv : (Finset.univ : Finset (Fin 1 → ZMod 3)) = {x₀, x₁, x₂} := by decide
  have hnb0 : isingNeighbors x₀ = {x₁, x₂} := by decide
  have hnb1 : isingNeighbors x₁ = {x₀, x₂} := by decide
  have hnb2 : isingNeighbors x₂ = {x₀, x₁} := by decide
  have hstar0 : Φ Finset.univ ω₀ = -2 * J := by
    have hs := hstar x₀ ω₀; rw [isingStarRegion_fin1_zmod3_eq_univ] at hs
    rw [hs, isingNeighborSpinSum_def, hnb0, Finset.sum_pair (by decide)]
    simp only [ω₀, isingSpin_true]; ring
  have hnot_sing : ∀ x, (Finset.univ : Finset (Fin 1 → ZMod 3)) ≠ {x} := fun x hux ↦ by
    have h3 : (Finset.univ : Finset (Fin 1 → ZMod 3)).card = 3 := by decide
    have hc := congrArg Finset.card hux
    rw [h3, Finset.card_singleton] at hc
    contradiction
  have hval := congrFun heq ω₀
  have hrest : (∑ A ∈ (Finset.univ : Finset (Finset (Fin 1 → ZMod 3))) \
      {Finset.univ, {x₀}, {x₁}, {x₂}}, Φ A ω₀) = 0 :=
    Finset.sum_eq_zero fun A hA ↦ by
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
        Finset.mem_singleton, not_or, not_or, not_or] at hA
      exact hzero A (fun x hx ↦ by
        have hfx : x ∈ ({x₀, x₁, x₂} : Finset _) := by rw [← huniv]; exact Finset.mem_univ x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hfx
        rcases hfx with rfl | rfl | rfl <;> simp_all)
        (fun x hx ↦ hA.2.1 (hx.trans (isingStarRegion_fin1_zmod3_eq_univ x))) ω₀
  have hsub : ({Finset.univ, {x₀}, {x₁}, {x₂}} :
      Finset (Finset (Fin 1 → ZMod 3))) ⊆ Finset.univ := Finset.subset_univ _
  have hsum_parts : interactionHamiltonian Φ ω₀ =
      Φ Finset.univ ω₀ + Φ {x₀} ω₀ + Φ {x₁} ω₀ + Φ {x₂} ω₀ := by
    rw [interactionHamiltonian_def, ← Finset.sum_sdiff hsub, hrest, zero_add,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hsum_parts, hstar0, hsingle x₀ ω₀, hsingle x₁ ω₀, hsingle x₂ ω₀, isingGridHamiltonian_def,
    huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    hnb0, hnb1, hnb2, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide)] at hval
  simp only [ω₀, isingSpin_true] at hval
  exact hJ (by linarith)

/-- Exact sign checks for `FigIsingInteraction` (`L479-487`, `J = 1`) and `FigIsingGlauber`
(`L503-519`, `h = 0, J = 1`): under `eq:IsingInter1` (`-J ω_x σ_x`), the all-`+` star has
`Φ_A = -4` (opposite to `+4` in `FigIsingInteraction`), and flipping a `+1` center with
`σ_x(ω) = -2` gives `ΔE_x(ω) = -8` (matching `eq:gd23`, opposite to `+8` in `FigIsingGlauber`).
-/
theorem figIsing_signs_eq :
    isingStarInteraction 2 4 1 (isingStarRegion (0 : Fin 2 → ZMod 4)) (fun _ ↦ true) = -4 ∧
    ∃ ω : (Fin 2 → ZMod 4) → Bool, ω 0 = true ∧ isingNeighborSpinSum 0 ω = -2 ∧
      deltaEnergy (isingGridHamiltonian (d := 2) (n := 4) 1 0) 0 ω = -8 := by
  have hcard : (isingNeighbors (0 : Fin 2 → ZMod 4)).card = 4 := by decide
  have hsum_all : isingNeighborSpinSum (0 : Fin 2 → ZMod 4) (fun _ ↦ true) = 4 := by
    rw [isingNeighborSpinSum_def]
    simp [isingSpin_true, hcard]
  have hstar_all : isingStarInteraction 2 4 1
      (isingStarRegion (0 : Fin 2 → ZMod 4)) (fun _ ↦ true) = -4 := by
    rw [isingStarInteraction_starRegion (by omega), hsum_all, isingSpin_true]; ring
  let e₀ : Fin 2 → ZMod 4 := fun i ↦ if i.1 = 0 then 1 else 0
  let ω : (Fin 2 → ZMod 4) → Bool := fun y ↦ decide (y = 0 ∨ y = e₀)
  have h0 : ω 0 = true := by decide
  have hnb0 : isingNeighbors (0 : Fin 2 → ZMod 4) =
      {e₀, -e₀, fun i ↦ if i.1 = 1 then 1 else 0, fun i ↦ if i.1 = 1 then -1 else 0} := by decide
  have hsum : isingNeighborSpinSum (0 : Fin 2 → ZMod 4) ω = -2 := by
    rw [isingNeighborSpinSum_def, hnb0,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have h1 : ω e₀ = true := by decide
    have h2 : ω (-e₀) = false := by decide
    have h3 : ω (fun i : Fin 2 ↦ if i.1 = 1 then 1 else 0) = false := by decide
    have h4 : ω (fun i : Fin 2 ↦ if i.1 = 1 then -1 else 0) = false := by decide
    rw [h1, h2, h3, h4, isingSpin_true, isingSpin_false]; ring
  have hdE : deltaEnergy (isingGridHamiltonian (d := 2) (n := 4) 1 0) 0 ω = -8 := by
    rw [deltaEnergy_isingGridHamiltonian (by omega), h0, hsum, isingSpin_true]; ring
  exact ⟨hstar_all, ω, h0, hsum, hdE⟩

end Papers.arxiv_2507_00071
end
