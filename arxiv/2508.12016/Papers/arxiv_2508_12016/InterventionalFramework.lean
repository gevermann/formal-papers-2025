module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Chen, "A Law of Emergence: Maximum
   Causal Power at the Mesoscale", arXiv:2508.12016 (v1), https://arxiv.org/abs/2508.12016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Kernel.Composition.Comp
public import TauCeti.Probability.Kernel.Composition.Power

/-!
# Interventional Framework for Scale-Dependent Causal Power

This module formalizes the variational emergence action and the interventional framework for
scale-dependent causal power from `arXiv:2508.12016v1`:

1. **Variational Principle for Emergence**: The Lagrangian density
   $\mathcal{I}_{\mathrm{cause}}(m) - \lambda\,\mathcal{C}(m)$ and integrated action functional
   $\mathcal{S}[m] = \int (\mathcal{I}_{\mathrm{cause}}(m(t)) - \lambda\,\mathcal{C}(m(t)))\,d\mu$,
   together with its decomposition into integrated causal efficacy and descriptive complexity and
   its reduction to pure causal-efficacy maximization across equal-complexity macro-trajectories.
2. **Systems, Scales, and Coarse-Graining**: Discrete-time Markov transition dynamics via iterated
   composition of a Markov kernel $K : \mathrm{Kernel}\,X\,X$, hierarchies of coarse-graining maps
   $T_\ell : X \to M_\ell$, the $d$-dimensional finite lattice block carrier
   $\mathrm{LatticeBlock}\,d\,\ell = (\mathrm{Fin}\,d \to \mathrm{Fin}\,\ell)$ of size $\ell^d$,
   and the block-averaging coarse-graining map $\mathrm{blockMean}$.
3. **Maximum-Entropy Interventions**: Macro-consistent microstate distributions
   $p \in \mathrm{PMF}\,X$ satisfying $p.\mathrm{map}\,T = q$, the maximum-entropy intervention
   predicate `IsMaxEntIntervention`, the explicit fiber-uniform intervention `maxEntPMF` and
   uniform macrostate intervention `uniformMaxEntPMF`, closed-form Shannon entropy evaluation, and
   global existence and uniqueness of the maximum-entropy intervention distribution.
4. **Effective Information at Scale**: The macroscopic joint transition law `macroJointLaw` after
   $\Delta t$ steps under an intervention distribution $\mu_{\mathrm{do}}$, the effective
   information at scale $\mathrm{EI}_\ell = I_{\mathrm{do}_\ell}(M_t; M_{t+\Delta t})$ in nats and
   bits (`effectiveInfoENNReal`, `effectiveInfoNats`, `effectiveInfoBits`) and per-block effective
   information $\bar{\mathrm{EI}}_\ell$ (`perBlockEffectiveInfoBits`), nonnegativity, the
   data-processing upper bound by microscopic channel mutual information, and the intervention
   entropy upper bound $\mathrm{EI}_\ell \le H_2(M_t) \le \log_2 |M_\ell|$.

## Main declarations

- `Papers.«arxiv-2508.12016».emergenceLagrangian`, `Papers.«arxiv-2508.12016».emergenceAction`,
  `Papers.«arxiv-2508.12016».emergenceAction_eq_sub`,
  `Papers.«arxiv-2508.12016».emergenceAction_le_iff_of_complexity_eq`
- `Papers.«arxiv-2508.12016».iteratedKernel`, `Papers.«arxiv-2508.12016».LatticeBlock`,
  `Papers.«arxiv-2508.12016».card_latticeBlock`, `Papers.«arxiv-2508.12016».blockMean`
- `Papers.«arxiv-2508.12016».fiberFinset`, `Papers.«arxiv-2508.12016».fiberCard`,
  `Papers.«arxiv-2508.12016».IsMacroConsistent`, `Papers.«arxiv-2508.12016».IsMaxEntIntervention`,
  `Papers.«arxiv-2508.12016».maxEntPMF`, `Papers.«arxiv-2508.12016».map_maxEntPMF`,
  `Papers.«arxiv-2508.12016».pmfShannonEntropyReal_maxEntPMF`,
  `Papers.«arxiv-2508.12016».isMaxEntIntervention_maxEntPMF`,
  `Papers.«arxiv-2508.12016».isMaxEntIntervention_iff_eq_maxEntPMF`,
  `Papers.«arxiv-2508.12016».uniformMaxEntPMF`
- `Papers.«arxiv-2508.12016».macroJointLaw`, `Papers.«arxiv-2508.12016».effectiveInfoENNReal`,
  `Papers.«arxiv-2508.12016».effectiveInfoNats`, `Papers.«arxiv-2508.12016».effectiveInfoBits`,
  `Papers.«arxiv-2508.12016».perBlockEffectiveInfoBits`,
  `Papers.«arxiv-2508.12016».effectiveInfoENNReal_le_channelMutualInfo`,
  `Papers.«arxiv-2508.12016».effectiveInfoNats_le_shannonEntropyReal_map`,
  `Papers.«arxiv-2508.12016».effectiveInfoBits_le_logb_two_card`,
  `Papers.«arxiv-2508.12016».fst_macroJointLaw_uniformMaxEntPMF`,
  `Papers.«arxiv-2508.12016».effectiveInfoNats_uniformMaxEntPMF_eq`,
  `Papers.«arxiv-2508.12016».effectiveInfoBits_uniformMaxEntPMF_le`,
  `Papers.«arxiv-2508.12016».exists_uniformMaxEntPMF_effectiveInfo_pos`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.12016v1`):
- Section 1.3, Eq. (1) (lines 82–86): `emergenceLagrangian`, `emergenceAction`,
  `emergenceAction_eq_sub`, `emergenceAction_le_iff_of_complexity_eq`.
- Section 2.1, Def. 1 (lines 100–102): `iteratedKernel`, `LatticeBlock`, `card_latticeBlock`,
  `blockMean`.
- Section 2.2, Def. 2 (lines 107–111): `fiberFinset`, `fiberCard`, `IsMacroConsistent`,
  `IsMaxEntIntervention`, `maxEntPMF`, `map_maxEntPMF`, `pmfShannonEntropyReal_maxEntPMF`,
  `isMaxEntIntervention_maxEntPMF`, `isMaxEntIntervention_iff_eq_maxEntPMF`, `uniformMaxEntPMF`.
- Section 2.3, Def. 3 & Eq. (2) (lines 115–121) and Section 3.3 (line 152): `macroJointLaw`,
  `effectiveInfoENNReal`, `effectiveInfoNats`, `effectiveInfoBits`, `perBlockEffectiveInfoBits`,
  `effectiveInfoENNReal_le_channelMutualInfo`, `effectiveInfoNats_le_shannonEntropyReal_map`,
  `effectiveInfoBits_le_logb_two_card`, `fst_macroJointLaw_uniformMaxEntPMF`,
  `effectiveInfoNats_uniformMaxEntPMF_eq`, `effectiveInfoBits_uniformMaxEntPMF_le`.

## Formalization Notes

None in Section 1.3 or Section 2.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2508_12016

/-! ### Section 1.3: Variational Principle for Emergence -/

section VariationalPrinciple

variable {M : Type*}

/-- The emergence Lagrangian density $\mathcal{I}_{\mathrm{cause}}(m) - \lambda\,\mathcal{C}(m)$
balancing causal efficacy $\mathcal{I}_{\mathrm{cause}}(m)$ against descriptive complexity
$\mathcal{C}(m)$ with trade-off weight $\lambda \in \mathbb{R}$. -/
def emergenceLagrangian (I_cause C : M → ℝ) (lam : ℝ) (m : M) : ℝ :=
  I_cause m - lam * C m

/-- Definitional unfolding of `emergenceLagrangian`. -/
theorem emergenceLagrangian_def (I_cause C : M → ℝ) (lam : ℝ) (m : M) :
    emergenceLagrangian I_cause C lam m = I_cause m - lam * C m := by
  rfl

@[simp, grind =]
theorem emergenceLagrangian_apply (I_cause C : M → ℝ) (lam : ℝ) (m : M) :
    emergenceLagrangian I_cause C lam m = I_cause m - lam * C m := by
  rfl

theorem emergenceLagrangian_zero_weight (I_cause C : M → ℝ) (m : M) :
    emergenceLagrangian I_cause C 0 m = I_cause m := by
  simp

/-- The emergence action functional
$\mathcal{S}[m] = \int (\mathcal{I}_{\mathrm{cause}}(m(t)) - \lambda\,\mathcal{C}(m(t)))\,d\mu(t)$
of a macroscopic trajectory $m : \mathbb{R} \to M$ with respect to a time measure $\mu$. -/
def emergenceAction (I_cause C : M → ℝ) (lam : ℝ) (μ : Measure ℝ) (m : ℝ → M) : ℝ :=
  ∫ t, emergenceLagrangian I_cause C lam (m t) ∂μ

/-- Definitional unfolding of `emergenceAction`. -/
theorem emergenceAction_def (I_cause C : M → ℝ) (lam : ℝ) (μ : Measure ℝ) (m : ℝ → M) :
    emergenceAction I_cause C lam μ m = ∫ t, emergenceLagrangian I_cause C lam (m t) ∂μ := by
  rfl

@[simp, grind =]
theorem emergenceAction_zero_weight (I_cause C : M → ℝ) (μ : Measure ℝ) (m : ℝ → M) :
    emergenceAction I_cause C 0 μ m = ∫ t, I_cause (m t) ∂μ := by
  simp [emergenceAction_def]

/-- When the causal efficacy and descriptive complexity terms are integrable along $m(t)$, the
emergence action decomposes into integrated causal efficacy minus $\lambda$ times integrated
descriptive complexity. -/
theorem emergenceAction_eq_sub {I_cause C : M → ℝ} (lam : ℝ) {μ : Measure ℝ} {m : ℝ → M}
    (hI : Integrable (fun t ↦ I_cause (m t)) μ) (hC : Integrable (fun t ↦ C (m t)) μ) :
    emergenceAction I_cause C lam μ m =
      (∫ t, I_cause (m t) ∂μ) - lam * ∫ t, C (m t) ∂μ := by
  rw [emergenceAction_def]
  simp only [emergenceLagrangian_apply]
  rw [integral_sub hI (hC.const_mul lam), integral_const_mul]

/-- Across two macro-trajectories $m_1, m_2$ with equal integrated descriptive complexity, ordering
by the emergence action $\mathcal{S}[m]$ is equivalent to ordering by integrated causal efficacy
$\int \mathcal{I}_{\mathrm{cause}}(m(t))\,d\mu(t)$. -/
theorem emergenceAction_le_iff_of_complexity_eq {I_cause C : M → ℝ} (lam : ℝ) {μ : Measure ℝ}
    {m₁ m₂ : ℝ → M} (hI₁ : Integrable (fun t ↦ I_cause (m₁ t)) μ)
    (hC₁ : Integrable (fun t ↦ C (m₁ t)) μ) (hI₂ : Integrable (fun t ↦ I_cause (m₂ t)) μ)
    (hC₂ : Integrable (fun t ↦ C (m₂ t)) μ)
    (hC_eq : (∫ t, C (m₁ t) ∂μ) = ∫ t, C (m₂ t) ∂μ) :
    emergenceAction I_cause C lam μ m₁ ≤ emergenceAction I_cause C lam μ m₂ ↔
      (∫ t, I_cause (m₁ t) ∂μ) ≤ ∫ t, I_cause (m₂ t) ∂μ := by
  rw [emergenceAction_eq_sub lam hI₁ hC₁, emergenceAction_eq_sub lam hI₂ hC₂, hC_eq,
    sub_le_sub_iff_right]

end VariationalPrinciple

/-! ### Section 2.1: Systems, Scales, and Block-Averaging Coarse-Graining -/

section SystemsAndScales

variable {X : Type*} [MeasurableSpace X]

/-- The $n$-step iterated Markov transition kernel $K^n : \mathrm{Kernel}\,X\,X$ of a discrete-time
Markov process with one-step transition kernel $K$. -/
abbrev iteratedKernel (K : Kernel X X) (dt : ℕ) : Kernel X X :=
  K ^ dt

/-- Definitional unfolding of `iteratedKernel` at $0$ steps. -/
theorem iteratedKernel_zero (K : Kernel X X) :
    iteratedKernel K 0 = Kernel.id := by
  rw [iteratedKernel, pow_zero, Kernel.one_def]

/-- Definitional unfolding of `iteratedKernel` at $n + 1$ steps. -/
theorem iteratedKernel_succ (K : Kernel X X) (n : ℕ) :
    iteratedKernel K (n + 1) = (iteratedKernel K n).comp K := by
  rw [iteratedKernel, iteratedKernel, pow_succ]; rfl

/-- The one-step iterated kernel coincides with $K$. -/
theorem iteratedKernel_one (K : Kernel X X) : iteratedKernel K 1 = K := by
  rw [iteratedKernel, pow_one]

/-- Every iterate $K^n$ of a Markov transition kernel $K$ is a Markov kernel. -/
theorem isMarkovKernel_iteratedKernel (K : Kernel X X) [IsMarkovKernel K] (n : ℕ) :
    IsMarkovKernel (iteratedKernel K n) := inferInstance

/-- Semigroup law $K^{m + n} = K^m \circ_k K^n$ for iterated transition kernels. -/
theorem iteratedKernel_add (K : Kernel X X) (m n : ℕ) :
    iteratedKernel K (m + n) = (iteratedKernel K m).comp (iteratedKernel K n) := by
  rw [iteratedKernel, iteratedKernel, iteratedKernel, pow_add]; rfl

/-- The index set $\mathrm{Fin}\,d \to \mathrm{Fin}\,\ell$ of sites in a $d$-dimensional hypercubic
lattice block of linear size $\ell$. -/
abbrev LatticeBlock (d l : ℕ) : Type := Fin d → Fin l

/-- A $d$-dimensional lattice block of linear size $\ell$ contains exactly $\ell^d$ sites. -/
theorem card_latticeBlock (d l : ℕ) : Fintype.card (LatticeBlock d l) = l ^ d := by
  simp [LatticeBlock]

/-- When $\ell \ge 1$, the $d$-dimensional lattice block `LatticeBlock d l` is nonempty. -/
theorem latticeBlock_nonempty (d : ℕ) {l : ℕ} (hl : 0 < l) : Nonempty (LatticeBlock d l) := by
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩; infer_instance

/-- The block-averaging coarse-graining map
$T_\ell : (\mathrm{LatticeBlock}\,d\,\ell \to \mathbb{R}) \to \mathbb{R}$ mapping a block
microstate configuration $x$ to its spatial arithmetic mean
$\ell^{-d} \sum_{i \in \mathrm{LatticeBlock}\,d\,\ell} x_i$. -/
def blockMean {d l : ℕ} (x : LatticeBlock d l → ℝ) : ℝ :=
  ((l : ℝ) ^ d)⁻¹ * ∑ i : LatticeBlock d l, x i

/-- Definitional unfolding of `blockMean`. -/
theorem blockMean_def {d l : ℕ} (x : LatticeBlock d l → ℝ) :
    blockMean x = ((l : ℝ) ^ d)⁻¹ * ∑ i : LatticeBlock d l, x i := by rfl

@[simp, grind =]
theorem blockMean_zero (d l : ℕ) : blockMean (0 : LatticeBlock d l → ℝ) = 0 := by
  simp [blockMean_def]

/-- The block mean of a constant configuration equal to $c$ on a block of linear size $\ell > 0$
is $c$. -/
theorem blockMean_const (d : ℕ) {l : ℕ} (hl : 0 < l) (c : ℝ) :
    blockMean (fun _ : LatticeBlock d l ↦ c) = c := by
  have hl_ne : (l : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hl.ne')
  rw [blockMean_def, Finset.sum_const, Finset.card_univ, card_latticeBlock, nsmul_eq_mul,
    Nat.cast_pow, inv_mul_cancel_left₀ hl_ne]

/-- Block averaging is additive on microstate configurations. -/
theorem blockMean_add {d l : ℕ} (x y : LatticeBlock d l → ℝ) :
    blockMean (x + y) = blockMean x + blockMean y := by
  simp only [blockMean_def, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- Block averaging is homogeneous under scalar multiplication. -/
theorem blockMean_smul {d l : ℕ} (c : ℝ) (x : LatticeBlock d l → ℝ) :
    blockMean (c • x) = c * blockMean x := by
  simp only [blockMean_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- The block-averaging coarse-graining map `blockMean` is measurable. -/
theorem measurable_blockMean (d l : ℕ) :
    Measurable (blockMean : (LatticeBlock d l → ℝ) → ℝ) := by
  unfold blockMean
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)

end SystemsAndScales

/-! ### Section 2.2: Maximum-Entropy Interventions -/

section MaxEntInterventions

variable {X M : Type*}

/-- A microstate probability mass function $p \in \mathrm{PMF}\,X$ is macro-consistent with a
target macrostate distribution $q \in \mathrm{PMF}\,M$ under $T : X \to M$ if $T_\# p = q$. -/
def IsMacroConsistent (T : X → M) (q : PMF M) (p : PMF X) : Prop :=
  p.map T = q

/-- Definitional unfolding of `IsMacroConsistent`. -/
theorem isMacroConsistent_def (T : X → M) (q : PMF M) (p : PMF X) :
    IsMacroConsistent T q p ↔ p.map T = q := by
  rfl

@[simp, grind =]
theorem isMacroConsistent_iff {T : X → M} {q : PMF M} {p : PMF X} :
    IsMacroConsistent T q p ↔ p.map T = q := by
  rfl

variable [Fintype X]

/-- The finite fiber $T^{-1}(\{m\}) = \{x \in X \mid T(x) = m\}$ of a coarse-graining map
$T : X \to M$ over a macrostate $m \in M$. -/
def fiberFinset [DecidableEq M] (T : X → M) (m : M) : Finset X :=
  Finset.univ.filter fun x ↦ T x = m

/-- Definitional unfolding of `fiberFinset`. -/
theorem fiberFinset_def [DecidableEq M] (T : X → M) (m : M) :
    fiberFinset T m = Finset.univ.filter fun x ↦ T x = m := by
  rfl

@[simp, grind =]
theorem mem_fiberFinset [DecidableEq M] {T : X → M} {m : M} {x : X} :
    x ∈ fiberFinset T m ↔ T x = m := by
  simp [fiberFinset_def]

/-- The cardinality $|T^{-1}(\{m\})|$ of the microstate fiber mapping to macrostate $m \in M$. -/
def fiberCard [DecidableEq M] (T : X → M) (m : M) : ℕ :=
  (fiberFinset T m).card

/-- Definitional unfolding of `fiberCard`. -/
theorem fiberCard_def [DecidableEq M] (T : X → M) (m : M) :
    fiberCard T m = (fiberFinset T m).card := by
  rfl

/-- Every microstate $x \in X$ lies in the fiber over $T(x)$, so `0 < fiberCard T (T x)`. -/
theorem fiberCard_apply_pos [DecidableEq M] (T : X → M) (x : X) :
    0 < fiberCard T (T x) :=
  Finset.card_pos.mpr ⟨x, mem_fiberFinset.mpr rfl⟩

/-- When $T : X \to M$ is surjective, every macrostate fiber has positive cardinality. -/
theorem fiberCard_pos_of_surjective [DecidableEq M] {T : X → M} (hT : Function.Surjective T)
    (m : M) : 0 < fiberCard T m := by
  obtain ⟨x, rfl⟩ := hT m
  exact fiberCard_apply_pos T x

/-- A microstate distribution $p \in \mathrm{PMF}\,X$ is a **Maximum-Entropy (MaxEnt)
intervention** for a coarse-graining map $T : X \to M$ and target macrostate distribution
$q \in \mathrm{PMF}\,M$ if $T_\# p = q$ and $p$ maximizes discrete Shannon entropy $H(p)$ among all
microstate distributions $p'$ satisfying $T_\# p' = q$. -/
def IsMaxEntIntervention (T : X → M) (q : PMF M) (p : PMF X) : Prop :=
  p.map T = q ∧ ∀ p' : PMF X, p'.map T = q → pmfShannonEntropyReal p' ≤ pmfShannonEntropyReal p

/-- Definitional unfolding of `IsMaxEntIntervention`. -/
theorem isMaxEntIntervention_def (T : X → M) (q : PMF M) (p : PMF X) :
    IsMaxEntIntervention T q p ↔
      p.map T = q ∧
        ∀ p' : PMF X, p'.map T = q → pmfShannonEntropyReal p' ≤ pmfShannonEntropyReal p := by
  rfl

@[simp, grind =]
theorem isMaxEntIntervention_iff {T : X → M} {q : PMF M} {p : PMF X} :
    IsMaxEntIntervention T q p ↔
      p.map T = q ∧
        ∀ p' : PMF X, p'.map T = q → pmfShannonEntropyReal p' ≤ pmfShannonEntropyReal p := by
  rfl

private lemma sum_fiberwise_pmf [DecidableEq M] (T : X → M) (p : PMF X) (m : M) :
    ∑ x ∈ fiberFinset T m, p x = p.map T m := by
  rw [PMF.map_apply, tsum_fintype, fiberFinset_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by
    by_cases hTx : T x = m <;> [simp [hTx]; simp [hTx, Ne.symm hTx]]

private lemma sum_maxEnt_weights [DecidableEq M] (T : X → M) (q : PMF M)
    (hq : ∀ m ∈ q.support, 0 < fiberCard T m) :
    ∑ x : X, q (T x) * (fiberCard T (T x) : ℝ≥0∞)⁻¹ = 1 := by
  set S : Finset M := Finset.univ.image T
  rw [← Finset.sum_fiberwise_of_maps_to (g := T) (t := S)
    (fun x _ ↦ Finset.mem_image_of_mem T (Finset.mem_univ x))]
  have hfiber : ∀ m ∈ S,
      (∑ x ∈ Finset.univ.filter (fun x ↦ T x = m),
        q (T x) * (fiberCard T (T x) : ℝ≥0∞)⁻¹) = q m := fun m _ ↦ by
    have hcongr : (∑ x ∈ Finset.univ.filter (fun x ↦ T x = m),
        q (T x) * (fiberCard T (T x) : ℝ≥0∞)⁻¹) =
        ∑ _x ∈ fiberFinset T m, q m * (fiberCard T m : ℝ≥0∞)⁻¹ := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, ← fiberCard_def, nsmul_eq_mul]
    by_cases hqm : q m = 0
    · simp [hqm]
    · have hpos : 0 < fiberCard T m := hq m ((q.mem_support_iff m).mpr hqm)
      rw [mul_comm (fiberCard T m : ℝ≥0∞), mul_assoc,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _),
        mul_one]
  rw [Finset.sum_congr rfl hfiber]
  have htsum : ∑' m : M, q m = ∑ m ∈ S, q m :=
    tsum_eq_sum fun m hm ↦ by
      by_contra hqm
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (hq m ((q.mem_support_iff m).mpr hqm))
      exact hm (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, mem_fiberFinset.mp hx⟩)
  rw [← htsum, q.tsum_coe]

/-- The canonical **Maximum-Entropy (MaxEnt) intervention distribution** $\mathrm{do}_\ell[X_t]$
associated to a coarse-graining map $T : X \to M$ and a target macrostate distribution
$q \in \mathrm{PMF}\,M$ supported on nonempty fibers of $T$, assigning probability
$q(T(x)) / |T^{-1}(\{T(x)\})|$ to each microstate $x \in X$. -/
def maxEntPMF [DecidableEq M] (T : X → M) (q : PMF M)
    (hq : ∀ m ∈ q.support, 0 < fiberCard T m) : PMF X :=
  PMF.ofFintype (fun x ↦ q (T x) * (fiberCard T (T x) : ℝ≥0∞)⁻¹) (sum_maxEnt_weights T q hq)

/-- Definitional unfolding of `maxEntPMF`. -/
theorem maxEntPMF_def [DecidableEq M] (T : X → M) (q : PMF M)
    (hq : ∀ m ∈ q.support, 0 < fiberCard T m) :
    (maxEntPMF T q hq : X → ℝ≥0∞) =
      fun x ↦ q (T x) * (fiberCard T (T x) : ℝ≥0∞)⁻¹ := by
  rfl

/-- Pointwise evaluation of `maxEntPMF T q hq` at a microstate $x \in X$. -/
@[simp, grind =]
theorem maxEntPMF_apply [DecidableEq M] (T : X → M) (q : PMF M)
    (hq : ∀ m ∈ q.support, 0 < fiberCard T m) (x : X) :
    maxEntPMF T q hq x = q (T x) * (fiberCard T (T x) : ℝ≥0∞)⁻¹ := by
  rfl

/-- The support of `maxEntPMF T q hq` is the preimage $T^{-1}(\mathrm{supp}(q))$. -/
@[simp, grind =]
theorem support_maxEntPMF [DecidableEq M] (T : X → M) (q : PMF M)
    (hq : ∀ m ∈ q.support, 0 < fiberCard T m) :
    (maxEntPMF T q hq).support = T ⁻¹' q.support := by
  ext x
  have hcard_ne : (fiberCard T (T x) : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  simp [PMF.mem_support_iff, maxEntPMF_apply, hcard_ne]

/-- Pushing `maxEntPMF T q hq` forward along $T$ recovers the target macrostate distribution $q$. -/
@[simp, grind =]
theorem map_maxEntPMF [DecidableEq M] (T : X → M) (q : PMF M)
    (hq : ∀ m ∈ q.support, 0 < fiberCard T m) :
    (maxEntPMF T q hq).map T = q := by
  ext m
  rw [← sum_fiberwise_pmf T (maxEntPMF T q hq) m]
  have hcongr : (∑ x ∈ fiberFinset T m, maxEntPMF T q hq x) =
      ∑ _x ∈ fiberFinset T m, q m * (fiberCard T m : ℝ≥0∞)⁻¹ := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [maxEntPMF_apply, mem_fiberFinset.mp hx]
  rw [hcongr, Finset.sum_const, ← fiberCard_def, nsmul_eq_mul]
  by_cases hqm : q m = 0
  · simp [hqm]
  · have hpos : 0 < fiberCard T m := hq m ((q.mem_support_iff m).mpr hqm)
    rw [mul_comm (fiberCard T m : ℝ≥0∞), mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _),
      mul_one]

private lemma crossEntropy_maxEntPMF_eq_of_map_eq [DecidableEq M] (T : X → M) (q : PMF M)
    (hq : ∀ m ∈ q.support, 0 < fiberCard T m) {p : PMF X} (hp : p.map T = q) :
    pmfCrossEntropy p (maxEntPMF T q hq) = pmfShannonEntropy (maxEntPMF T q hq) := by
  set pStar := maxEntPMF T q hq
  set S : Finset M := Finset.univ.image T
  have hcross : ∀ r : PMF X, r.map T = q →
      pmfCrossEntropy r pStar =
        ∑ m ∈ S, q m *
          (-ENNReal.log (q m * (fiberCard T m : ℝ≥0∞)⁻¹)).toENNReal := fun r hr ↦ by
    rw [pmfCrossEntropy_def, tsum_fintype,
      ← Finset.sum_fiberwise_of_maps_to (g := T) (t := S)
        (fun x _ ↦ Finset.mem_image_of_mem T (Finset.mem_univ x))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcongr : (∑ x ∈ Finset.univ.filter (fun x ↦ T x = m),
        r x * (-ENNReal.log (pStar x)).toENNReal) =
        ∑ x ∈ fiberFinset T m,
          r x * (-ENNReal.log (q m * (fiberCard T m : ℝ≥0∞)⁻¹)).toENNReal := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [maxEntPMF_apply, (Finset.mem_filter.mp hx).2]
    rw [hcongr, ← Finset.sum_mul, sum_fiberwise_pmf, hr]
  rw [hcross p hp, ← hcross pStar (map_maxEntPMF T q hq), pmfCrossEntropy_self]

/-- Any microstate distribution $p \in \mathrm{PMF}\,X$ with $T_\# p = q$ has Shannon entropy
at most that of `maxEntPMF T q hq`. -/
theorem pmfShannonEntropyReal_le_maxEntPMF [DecidableEq M] (T : X → M) (q : PMF M)
    (hq : ∀ m ∈ q.support, 0 < fiberCard T m) {p : PMF X} (hp : p.map T = q) :
    pmfShannonEntropyReal p ≤ pmfShannonEntropyReal (maxEntPMF T q hq) := by
  have hle : pmfShannonEntropy p ≤ pmfShannonEntropy (maxEntPMF T q hq) := by
    rw [← crossEntropy_maxEntPMF_eq_of_map_eq T q hq hp]
    exact pmfShannonEntropy_le_pmfCrossEntropy p (maxEntPMF T q hq)
  rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
    pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (pmfShannonEntropyReal_nonneg _)).mp hle

/-- The canonical fiber-uniform distribution `maxEntPMF T q hq` is a Maximum-Entropy intervention
for $T$ and $q$. -/
theorem isMaxEntIntervention_maxEntPMF [DecidableEq M] (T : X → M) (q : PMF M)
    (hq : ∀ m ∈ q.support, 0 < fiberCard T m) :
    IsMaxEntIntervention T q (maxEntPMF T q hq) :=
  ⟨map_maxEntPMF T q hq, fun _ hp' ↦ pmfShannonEntropyReal_le_maxEntPMF T q hq hp'⟩

/-- **Uniqueness of the Maximum-Entropy intervention**: a microstate distribution
$p \in \mathrm{PMF}\,X$ is a Maximum-Entropy intervention for $T : X \to M$ and
$q \in \mathrm{PMF}\,M$ if and only if $p = \mathrm{maxEntPMF}\,T\,q\,hq$. -/
theorem isMaxEntIntervention_iff_eq_maxEntPMF [DecidableEq M] (T : X → M) (q : PMF M)
    (hq : ∀ m ∈ q.support, 0 < fiberCard T m) (p : PMF X) :
    IsMaxEntIntervention T q p ↔ p = maxEntPMF T q hq := by
  refine ⟨fun ⟨hp_map, hp_max⟩ ↦ ?_, fun h ↦ h ▸ isMaxEntIntervention_maxEntPMF T q hq⟩
  have h_eq_real : pmfShannonEntropyReal p = pmfShannonEntropyReal (maxEntPMF T q hq) :=
    le_antisymm (pmfShannonEntropyReal_le_maxEntPMF T q hq hp_map)
      (hp_max (maxEntPMF T q hq) (map_maxEntPMF T q hq))
  have h_eq_enn : pmfShannonEntropy p = pmfShannonEntropy (maxEntPMF T q hq) := by
    rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
      pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, h_eq_real]
  have hcross : pmfCrossEntropy p (maxEntPMF T q hq) = pmfShannonEntropy p := by
    rw [crossEntropy_maxEntPMF_eq_of_map_eq T q hq hp_map, h_eq_enn]
  have hp_fin : pmfShannonEntropy p ≠ ∞ :=
    pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal p ▸ ENNReal.ofReal_ne_top
  exact (pmfCrossEntropy_eq_pmfShannonEntropy_iff hp_fin).mp hcross

variable [Fintype M]

/-- Closed-form Shannon entropy of the Maximum-Entropy intervention distribution:
$H(\mathrm{maxEntPMF}\,T\,q) = H(q) + \sum_{m \in M} q(m) \log |T^{-1}(\{m\})|$. -/
theorem pmfShannonEntropyReal_maxEntPMF [DecidableEq M] (T : X → M) (q : PMF M)
    (hq : ∀ m ∈ q.support, 0 < fiberCard T m) :
    pmfShannonEntropyReal (maxEntPMF T q hq) =
      pmfShannonEntropyReal q +
        ∑ m : M, (q m).toReal * Real.log (fiberCard T m) := by
  rw [pmfShannonEntropyReal_def,
    ← Finset.sum_fiberwise_of_maps_to (g := T) (fun x _ ↦ Finset.mem_univ (T x)),
    pmfShannonEntropyReal_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcongr : (∑ x ∈ Finset.univ.filter (fun x ↦ T x = m),
      Real.negMulLog (maxEntPMF T q hq x).toReal) =
      ∑ _x ∈ fiberFinset T m,
        Real.negMulLog ((q m).toReal * ((fiberCard T m : ℝ))⁻¹) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [maxEntPMF_apply, (Finset.mem_filter.mp hx).2, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  rw [hcongr, Finset.sum_const, ← fiberCard_def, nsmul_eq_mul]
  by_cases hqm : q m = 0
  · simp [hqm]
  · have hpos : 0 < fiberCard T m := hq m ((q.mem_support_iff m).mpr hqm)
    have hcard_pos : (0 : ℝ) < fiberCard T m := Nat.cast_pos.mpr hpos
    have hq_pos : 0 < (q m).toReal := ENNReal.toReal_pos hqm (q.apply_ne_top m)
    rw [Real.negMulLog_mul, Real.negMulLog, Real.negMulLog, Real.log_inv]
    have hne : (fiberCard T m : ℝ) ≠ 0 := hcard_pos.ne'
    field_simp [hne]

/-- The **uniform Maximum-Entropy intervention** $\mathrm{do}_\ell[X_t]$ for a surjective
coarse-graining map $T : X \to M$, which constrains the macrostate $M_t = T(X_t)$ to follow the
uniform distribution `PMF.uniformFintype M` while maximizing microstate Shannon entropy. -/
def uniformMaxEntPMF [DecidableEq M] [Nonempty M] (T : X → M) (hT : Function.Surjective T) :
    PMF X :=
  maxEntPMF T (PMF.uniformFintype M) fun m _ ↦ fiberCard_pos_of_surjective hT m

/-- Definitional unfolding of `uniformMaxEntPMF`. -/
theorem uniformMaxEntPMF_def [DecidableEq M] [Nonempty M] (T : X → M)
    (hT : Function.Surjective T) :
    uniformMaxEntPMF T hT =
      maxEntPMF T (PMF.uniformFintype M) fun m _ ↦ fiberCard_pos_of_surjective hT m := by
  rfl

/-- Pointwise evaluation of `uniformMaxEntPMF T hT`: each microstate $x$ receives mass
$(|M| \cdot |T^{-1}(\{T(x)\})|)^{-1}$. -/
@[simp, grind =]
theorem uniformMaxEntPMF_apply [DecidableEq M] [Nonempty M] (T : X → M)
    (hT : Function.Surjective T) (x : X) :
    uniformMaxEntPMF T hT x =
      (Fintype.card M : ℝ≥0∞)⁻¹ * (fiberCard T (T x) : ℝ≥0∞)⁻¹ := by
  simp [uniformMaxEntPMF_def]

/-- Pushing `uniformMaxEntPMF T hT` forward along $T$ yields the uniform distribution on $M$. -/
@[simp, grind =]
theorem map_uniformMaxEntPMF [DecidableEq M] [Nonempty M] (T : X → M)
    (hT : Function.Surjective T) :
    (uniformMaxEntPMF T hT).map T = PMF.uniformFintype M :=
  map_maxEntPMF T (PMF.uniformFintype M) _

/-- `uniformMaxEntPMF T hT` is the unique Maximum-Entropy intervention for the uniform macrostate
distribution on $M$. -/
theorem isMaxEntIntervention_uniformMaxEntPMF [DecidableEq M] [Nonempty M] (T : X → M)
    (hT : Function.Surjective T) :
    IsMaxEntIntervention T (PMF.uniformFintype M) (uniformMaxEntPMF T hT) :=
  isMaxEntIntervention_maxEntPMF T (PMF.uniformFintype M) _

end MaxEntInterventions

/-! ### Section 2.3: Effective Information at Scale -/

section EffectiveInformation

variable {X M : Type*} [MeasurableSpace X] [MeasurableSpace M]

/-- The macroscopic joint distribution of
$(M_t, M_{t+\Delta t}) = (T_\ell(X_t), T_\ell(X_{t+\Delta t}))$ on $M \times M$ induced by an
interventional microstate distribution $\mu_{\mathrm{do}}$ on $X$, $\Delta t$ steps of the Markov
transition kernel $K : \mathrm{Kernel}\,X\,X$, and the coarse-graining map $T : X \to M$. -/
def macroJointLaw (K : Kernel X X) (dt : ℕ) (T : X → M) (μ_do : Measure X) : Measure (M × M) :=
  (μ_do ⊗ₘ (K ^ dt)).map (Prod.map T T)

/-- Definitional unfolding of `macroJointLaw`. -/
theorem macroJointLaw_def (K : Kernel X X) (dt : ℕ) (T : X → M) (μ_do : Measure X) :
    macroJointLaw K dt T μ_do = (μ_do ⊗ₘ (K ^ dt)).map (Prod.map T T) := by
  rfl

/-- When $\mu_{\mathrm{do}}$ is a probability measure, $K$ is a Markov kernel, and $T$ is
measurable, `macroJointLaw K dt T μ_do` is a probability measure on $M \times M$. -/
theorem isProbabilityMeasure_macroJointLaw (K : Kernel X X) [IsMarkovKernel K] (dt : ℕ)
    {T : X → M} (hT : Measurable T) (μ_do : Measure X) [IsProbabilityMeasure μ_do] :
    IsProbabilityMeasure (macroJointLaw K dt T μ_do) := by
  rw [macroJointLaw_def]
  exact ⟨by rw [Measure.map_apply (hT.prodMap hT) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

/-- The first marginal of `macroJointLaw K dt T μ_do` is the pushforward macrostate law
$(\mu_{\mathrm{do}}.\mathrm{map}\,T)$ at time $t$. -/
theorem fst_macroJointLaw (K : Kernel X X) [IsMarkovKernel K] (dt : ℕ)
    {T : X → M} (hT : Measurable T) (μ_do : Measure X) [IsProbabilityMeasure μ_do] :
    (macroJointLaw K dt T μ_do).fst = μ_do.map T := by
  rw [macroJointLaw_def, Measure.fst,
    Measure.map_map measurable_fst (hT.prodMap hT),
    show Prod.fst ∘ Prod.map T T = T ∘ Prod.fst from rfl,
    ← Measure.map_map hT measurable_fst, ← Measure.fst, Measure.fst_compProd]

/-- The second marginal of `macroJointLaw K dt T μ_do` is the pushforward macrostate law
$((K^{\Delta t} \circ_m \mu_{\mathrm{do}}).\mathrm{map}\,T)$ at time $t + \Delta t$. -/
theorem snd_macroJointLaw (K : Kernel X X) [IsMarkovKernel K] (dt : ℕ)
    {T : X → M} (hT : Measurable T) (μ_do : Measure X) [IsProbabilityMeasure μ_do] :
    (macroJointLaw K dt T μ_do).snd = ((K ^ dt) ∘ₘ μ_do).map T := by
  rw [macroJointLaw_def, Measure.snd,
    Measure.map_map measurable_snd (hT.prodMap hT),
    show Prod.snd ∘ Prod.map T T = T ∘ Prod.snd from rfl,
    ← Measure.map_map hT measurable_snd, ← Measure.snd, Measure.snd_compProd]

/-- **Effective Information at scale**
$\mathrm{EI}_\ell = I_{\mathrm{do}_\ell}(M_t; M_{t+\Delta t})$ valued in $[0, \infty]$ (nats),
defined as the mutual information of the macroscopic joint law `macroJointLaw K dt T μ_do`. -/
def effectiveInfoENNReal (K : Kernel X X) (dt : ℕ) (T : X → M) (μ_do : Measure X) : ℝ≥0∞ :=
  mutualInfo (macroJointLaw K dt T μ_do)

/-- Definitional unfolding of `effectiveInfoENNReal`. -/
theorem effectiveInfoENNReal_def (K : Kernel X X) (dt : ℕ) (T : X → M) (μ_do : Measure X) :
    effectiveInfoENNReal K dt T μ_do = mutualInfo (macroJointLaw K dt T μ_do) := by
  rfl

/-- Real-valued **Effective Information at scale** $\mathrm{EI}_\ell$ in nats. -/
def effectiveInfoNats (K : Kernel X X) (dt : ℕ) (T : X → M) (μ_do : Measure X) : ℝ :=
  (effectiveInfoENNReal K dt T μ_do).toReal

/-- Definitional unfolding of `effectiveInfoNats`. -/
theorem effectiveInfoNats_def (K : Kernel X X) (dt : ℕ) (T : X → M) (μ_do : Measure X) :
    effectiveInfoNats K dt T μ_do = (effectiveInfoENNReal K dt T μ_do).toReal := by
  rfl

/-- Real-valued **Effective Information at scale** $\mathrm{EI}_\ell$ in bits
($\mathrm{EI}_\ell / \log 2$). -/
def effectiveInfoBits (K : Kernel X X) (dt : ℕ) (T : X → M) (μ_do : Measure X) : ℝ :=
  effectiveInfoNats K dt T μ_do / Real.log 2

/-- Definitional unfolding of `effectiveInfoBits`. -/
theorem effectiveInfoBits_def (K : Kernel X X) (dt : ℕ) (T : X → M) (μ_do : Measure X) :
    effectiveInfoBits K dt T μ_do = effectiveInfoNats K dt T μ_do / Real.log 2 := by
  rfl

/-- **Per-block Effective Information at scale**
$\bar{\mathrm{EI}}_\ell = \mathrm{EI}_\ell / N_\ell$ in bits, normalized by the number of blocks
$N_\ell$ in the spatially extended system. -/
def perBlockEffectiveInfoBits (numBlocks : ℕ) (K : Kernel X X) (dt : ℕ) (T : X → M)
    (μ_do : Measure X) : ℝ :=
  effectiveInfoBits K dt T μ_do / (numBlocks : ℝ)

/-- Definitional unfolding of `perBlockEffectiveInfoBits`. -/
theorem perBlockEffectiveInfoBits_def (numBlocks : ℕ) (K : Kernel X X) (dt : ℕ) (T : X → M)
    (μ_do : Measure X) :
    perBlockEffectiveInfoBits numBlocks K dt T μ_do =
      effectiveInfoBits K dt T μ_do / (numBlocks : ℝ) := by
  rfl

/-- Effective information in nats is always nonnegative. -/
theorem effectiveInfoNats_nonneg (K : Kernel X X) (dt : ℕ) (T : X → M) (μ_do : Measure X) :
    0 ≤ effectiveInfoNats K dt T μ_do :=
  ENNReal.toReal_nonneg

/-- Effective information in bits is always nonnegative. -/
theorem effectiveInfoBits_nonneg (K : Kernel X X) (dt : ℕ) (T : X → M) (μ_do : Measure X) :
    0 ≤ effectiveInfoBits K dt T μ_do :=
  div_nonneg (effectiveInfoNats_nonneg K dt T μ_do) (Real.log_nonneg (by norm_num))

/-- Per-block effective information $\bar{\mathrm{EI}}_\ell$ in bits is always nonnegative. -/
theorem perBlockEffectiveInfoBits_nonneg (numBlocks : ℕ) (K : Kernel X X) (dt : ℕ) (T : X → M)
    (μ_do : Measure X) :
    0 ≤ perBlockEffectiveInfoBits numBlocks K dt T μ_do :=
  div_nonneg (effectiveInfoBits_nonneg K dt T μ_do) (Nat.cast_nonneg numBlocks)

/-- **Data-processing bound for Effective Information**: at any fixed intervention distribution
$\mu_{\mathrm{do}}$, coarse-graining via $T : X \to M$ cannot exceed the microscopic channel
mutual information $I(\mu_{\mathrm{do}}, K^{\Delta t})$. -/
theorem effectiveInfoENNReal_le_channelMutualInfo (K : Kernel X X) [IsMarkovKernel K] (dt : ℕ)
    {T : X → M} (hT : Measurable T) (μ_do : Measure X) [IsProbabilityMeasure μ_do] :
    effectiveInfoENNReal K dt T μ_do ≤ channelMutualInfo μ_do (iteratedKernel K dt) := by
  rw [effectiveInfoENNReal_def, macroJointLaw_def, channelMutualInfo_def]
  exact mutualInfo_map_prodMap_le (μ_do ⊗ₘ iteratedKernel K dt) hT hT

/-- On a finite macrostate space $M$, the effective information in nats equals the difference
$H(M_t) - H(M_t \mid M_{t+\Delta t})$ between the intervention macrostate entropy and the
conditional entropy given the future macrostate. -/
theorem effectiveInfoNats_eq_shannonEntropyReal_sub_condEntropyReal [Fintype M]
    [MeasurableSingletonClass M] (K : Kernel X X) [IsMarkovKernel K] (dt : ℕ)
    {T : X → M} (hT : Measurable T) (μ_do : Measure X) [IsProbabilityMeasure μ_do] :
    effectiveInfoNats K dt T μ_do =
      shannonEntropyReal (μ_do.map T) -
        condEntropyReal (macroJointLaw K dt T μ_do) := by
  let _ : IsProbabilityMeasure (macroJointLaw K dt T μ_do) :=
    isProbabilityMeasure_macroJointLaw K dt hT μ_do
  rw [effectiveInfoNats_def, effectiveInfoENNReal_def, toReal_mutualInfo_eq,
    shannonEntropyReal_eq_snd_add_condEntropyReal (macroJointLaw K dt T μ_do),
    fst_macroJointLaw K dt hT μ_do]
  ring

/-- **Intervention-entropy upper bound on Effective Information** (used in the derivation of the
Middle-Scale Peak Theorem): on a finite macrostate space $M$, the effective information
$\mathrm{EI}_\ell$ is bounded above by the Shannon entropy $H(M_t)$ of the macrostate under the
intervention. -/
theorem effectiveInfoNats_le_shannonEntropyReal_map [Fintype M] [MeasurableSingletonClass M]
    (K : Kernel X X) [IsMarkovKernel K] (dt : ℕ) {T : X → M} (hT : Measurable T)
    (μ_do : Measure X) [IsProbabilityMeasure μ_do] :
    effectiveInfoNats K dt T μ_do ≤ shannonEntropyReal (μ_do.map T) := by
  let _ : IsProbabilityMeasure (macroJointLaw K dt T μ_do) :=
    isProbabilityMeasure_macroJointLaw K dt hT μ_do
  rw [effectiveInfoNats_eq_shannonEntropyReal_sub_condEntropyReal K dt hT μ_do]
  linarith [condEntropyReal_nonneg (macroJointLaw K dt T μ_do)]

/-- For a single block ($N_\ell = 1$), per-block effective information coincides with
`effectiveInfoBits`. -/
@[simp, grind =]
theorem perBlockEffectiveInfoBits_one (K : Kernel X X) (dt : ℕ) (T : X → M) (μ_do : Measure X) :
    perBlockEffectiveInfoBits 1 K dt T μ_do = effectiveInfoBits K dt T μ_do := by
  simp [perBlockEffectiveInfoBits_def]

/-- When the number of blocks $N_\ell$ is positive, `perBlockEffectiveInfoBits` is bounded above by
$B / N_\ell$ if and only if `effectiveInfoBits` is bounded above by $B$. -/
theorem perBlockEffectiveInfoBits_le_iff_of_pos {numBlocks : ℕ} (hN : 0 < numBlocks)
    (K : Kernel X X) (dt : ℕ) (T : X → M) (μ_do : Measure X) (B : ℝ) :
    perBlockEffectiveInfoBits numBlocks K dt T μ_do ≤ B / (numBlocks : ℝ) ↔
      effectiveInfoBits K dt T μ_do ≤ B := by
  rw [perBlockEffectiveInfoBits_def]
  exact div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hN)

/-- On a finite macrostate space $M$, the effective information in bits is bounded above by
$\log_2 |M|$. -/
theorem effectiveInfoBits_le_logb_two_card [Fintype M] [MeasurableSingletonClass M]
    (K : Kernel X X) [IsMarkovKernel K] (dt : ℕ) {T : X → M} (hT : Measurable T)
    (μ_do : Measure X) [IsProbabilityMeasure μ_do] :
    effectiveInfoBits K dt T μ_do ≤ Real.logb 2 (Fintype.card M) := by
  let _ : IsProbabilityMeasure (μ_do.map T) :=
    ⟨by rw [Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [effectiveInfoBits_def, Real.logb]
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
  exact (effectiveInfoNats_le_shannonEntropyReal_map K dt hT μ_do).trans
    (shannonEntropyReal_le_log_card (μ_do.map T))

/-- Under the uniform Maximum-Entropy intervention `uniformMaxEntPMF T hT` (Definition 2), the
time-$t$ macrostate marginal of `macroJointLaw` is the uniform distribution on $M$. -/
theorem fst_macroJointLaw_uniformMaxEntPMF [Fintype X] [Fintype M] [DecidableEq M] [Nonempty M]
    (K : Kernel X X) [IsMarkovKernel K] (dt : ℕ) {T : X → M} (hT : Measurable T)
    (hT_surj : Function.Surjective T) :
    (macroJointLaw K dt T (uniformMaxEntPMF T hT_surj).toMeasure).fst =
      (PMF.uniformFintype M).toMeasure := by
  rw [fst_macroJointLaw K dt hT (uniformMaxEntPMF T hT_surj).toMeasure,
    PMF.toMeasure_map T _ hT, map_uniformMaxEntPMF T hT_surj]

/-- **Definition 2–3 bridge**: under the uniform Maximum-Entropy intervention
`uniformMaxEntPMF T hT_surj`, the effective information at scale $\mathrm{EI}_\ell$ in nats equals
$\log |M| - H(M_t \mid M_{t+\Delta t})$ and is bounded above by $\log |M|$. -/
theorem effectiveInfoNats_uniformMaxEntPMF_eq [Fintype X] [Fintype M] [DecidableEq M] [Nonempty M]
    [MeasurableSingletonClass M] (K : Kernel X X) [IsMarkovKernel K] (dt : ℕ) {T : X → M}
    (hT : Measurable T) (hT_surj : Function.Surjective T) :
    effectiveInfoNats K dt T (uniformMaxEntPMF T hT_surj).toMeasure =
      Real.log (Fintype.card M) -
        condEntropyReal (macroJointLaw K dt T (uniformMaxEntPMF T hT_surj).toMeasure) := by
  rw [effectiveInfoNats_eq_shannonEntropyReal_sub_condEntropyReal K dt hT,
    PMF.toMeasure_map T _ hT, map_uniformMaxEntPMF T hT_surj,
    shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype M)).mpr rfl]

/-- Under the uniform Maximum-Entropy intervention `uniformMaxEntPMF T hT_surj`, the effective
information at scale $\mathrm{EI}_\ell$ in bits is bounded above by $\log_2 |M|$. -/
theorem effectiveInfoBits_uniformMaxEntPMF_le [Fintype X] [Fintype M] [DecidableEq M] [Nonempty M]
    [MeasurableSingletonClass M] (K : Kernel X X) [IsMarkovKernel K] (dt : ℕ) {T : X → M}
    (hT : Measurable T) (hT_surj : Function.Surjective T) :
    effectiveInfoBits K dt T (uniformMaxEntPMF T hT_surj).toMeasure ≤
      Real.logb 2 (Fintype.card M) :=
  effectiveInfoBits_le_logb_two_card K dt hT (uniformMaxEntPMF T hT_surj).toMeasure

/-- Non-vacuity witness for Definitions 2–3: on `Bool` with `T = id` and `K = Kernel.id`, the
uniform Maximum-Entropy intervention achieves effective information `1` bit (`0 < 1 ≤ log₂ 2`). -/
theorem exists_uniformMaxEntPMF_effectiveInfo_pos :
    ∃ (X M : Type) (_ : Fintype X) (_ : Fintype M) (_ : DecidableEq M) (_ : Nonempty M)
      (_ : MeasurableSpace X) (_ : MeasurableSpace M) (_ : MeasurableSingletonClass M)
      (K : Kernel X X) (_ : IsMarkovKernel K) (T : X → M) (_ : Measurable T)
      (hT_surj : Function.Surjective T),
      0 < effectiveInfoBits K 1 T (uniformMaxEntPMF T hT_surj).toMeasure ∧
        effectiveInfoBits K 1 T (uniformMaxEntPMF T hT_surj).toMeasure ≤
          Real.logb 2 (Fintype.card M) := by
  refine ⟨Bool, Bool, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Kernel.id, inferInstance, id, measurable_id,
    Function.surjective_id, ?_⟩
  have hmeas : (uniformMaxEntPMF (id : Bool → Bool) Function.surjective_id).toMeasure =
      uniformBoolMeasure := by
    ext s hs
    have hcard : ∀ b : Bool, fiberCard (id : Bool → Bool) b = 1 := fun b ↦ by cases b <;> decide
    rw [PMF.toMeasure_apply_fintype _ s, Fintype.sum_bool, uniformBoolMeasure_def, add_apply,
      smul_apply, smul_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
    by_cases h0 : false ∈ s <;> by_cases h1 : true ∈ s <;>
      simp [h0, h1, uniformMaxEntPMF_apply] <;> simp [hcard]
  have hei : effectiveInfoBits (Kernel.id : Kernel Bool Bool) 1 id
      (uniformMaxEntPMF (id : Bool → Bool) Function.surjective_id).toMeasure = 1 := by
    rw [hmeas, effectiveInfoBits_def, effectiveInfoNats_def, effectiveInfoENNReal_def,
      macroJointLaw_def, pow_one, Prod.map_id, Measure.map_id, ← channelMutualInfo_def,
      channelMutualInfo_uniformBoolMeasure_id,
      ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num)),
      div_self (Real.log_pos (by norm_num)).ne']
  rw [hei]
  norm_num [Real.logb_self_eq_one]

end EffectiveInformation

end Papers.arxiv_2508_12016
