module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Heidergott, Frank den Hollander, Ines
   Lindner, Azadeh Parvaneh, "Optimal Structure of Signal Networks for Efficient Information
   Aggregation", arXiv:2505.21350, https://arxiv.org/abs/2505.21350. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.Lumpability
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Signal Network Model, Exogenous Activation, and Markov Generator

This module formalizes the exogenous node activation profile, Gompertz hazard law, and
finite-graph continuous-time Markov signal network generator from Sections 1.1, 1.3, and 2.1 of
Heidergott, den Hollander, Lindner, and Parvaneh (`arXiv:2505.21350`):
1. **Exogenous node activation and Gompertz mortality law**: post-signal node response
   `exogenousNodeState`, activity predicate `IsExogenouslyActive`, persistence of inactivity and
   unique active holding duration for strictly decreasing continuous profiles, and `gompertzRate`.
2. **Finite-graph continuous-time Markov signal network**: Boolean configurations `Fin n → Bool`
   from `passiveConfig`, active fractions `activeNeighborFraction` and `activeFraction`, local
   rates `localActivationRate` and `localDeactivationRate`, single-bit flips `flipNode`, the
   exact $2^n \times 2^n$ generator `signalNetworkGenerator`, its `Matrix.IsMarkovGenerator`
   property, and exact Kolmogorov drift identities for expected node states and expected global
   active fraction.

## Main declarations

* `Papers.arxiv_2505_21350.exogenousNodeState`,
  `Papers.arxiv_2505_21350.IsExogenouslyActive`,
  `Papers.arxiv_2505_21350.existsUnique_exogenousHoldingDuration`,
  `Papers.arxiv_2505_21350.gompertzRate`,
  `Papers.arxiv_2505_21350.hasDerivAt_gompertzRate`.
* `Papers.arxiv_2505_21350.passiveConfig`, `Papers.arxiv_2505_21350.nodeState`,
  `Papers.arxiv_2505_21350.activeNeighborFraction`,
  `Papers.arxiv_2505_21350.activeFraction`,
  `Papers.arxiv_2505_21350.localActivationRate`,
  `Papers.arxiv_2505_21350.localDeactivationRate`,
  `Papers.arxiv_2505_21350.flipNode`,
  `Papers.arxiv_2505_21350.signalNetworkGenerator`,
  `Papers.arxiv_2505_21350.isMarkovGenerator_signalNetworkGenerator`,
  `Papers.arxiv_2505_21350.signalNetworkGenerator_mulVec_nodeState`,
  `Papers.arxiv_2505_21350.sum_vecMul_signalNetworkGenerator_nodeState`,
  `Papers.arxiv_2505_21350.sum_vecMul_signalNetworkGenerator_activeFraction`.

## Source correspondence

`Signal_network.tex` (`arXiv:2505.21350`):
* `\label{ss.SN}` (Section 1.1): `exogenousNodeState`, `IsExogenouslyActive`,
  `antitoneOn_isExogenouslyActive`, `not_isExogenouslyActive_of_le`,
  `existsUnique_exogenousHoldingDuration`.
* `\label{ss.AN}` (Section 1.3): `gompertzRate`, `gompertzRate_pos`, `strictMono_gompertzRate`,
  `hasDerivAt_gompertzRate`.
* `\label{s.modass}`, `\label{ss.model}` (Section 2.1): `passiveConfig`, `nodeState`,
  `card_neighborFinset_pos`, `activeNeighborFraction`, `activeNeighborFraction_mem_Icc`,
  `activeFraction`, `activeFraction_mem_Icc`, `localActivationRate`, `localDeactivationRate`,
  `flipNode`, `signalNetworkGenerator`, `isMarkovGenerator_signalNetworkGenerator`,
  `signalNetworkGenerator_mulVec_nodeState`, `sum_vecMul_signalNetworkGenerator_nodeState`,
  `sum_vecMul_signalNetworkGenerator_activeFraction`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2505_21350

/-! ### 1. Exogenous node activation and Gompertz mortality law -/

section ExogenousAndGompertz

/-- State $\phi(t' - t)$ at observation time $t'$ of a node triggered exogenously at time $t$ with
activation profile $\phi : \mathbb{R} \to \mathbb{R}$. -/
def exogenousNodeState (φ : ℝ → ℝ) (t t' : ℝ) : ℝ := φ (t' - t)

/-- Definitional equality for `exogenousNodeState`. -/
theorem exogenousNodeState_def (φ : ℝ → ℝ) (t : ℝ) :
    exogenousNodeState φ t = fun t' ↦ φ (t' - t) := rfl

@[simp, grind =] theorem exogenousNodeState_apply (φ : ℝ → ℝ) (t t' : ℝ) :
    exogenousNodeState φ t t' = φ (t' - t) := rfl

/-- Exogenous activity predicate $\theta \le \phi(t' - t)$ for threshold $\theta$, trigger time $t$,
and observation time $t'$. -/
def IsExogenouslyActive (φ : ℝ → ℝ) (θ t t' : ℝ) : Prop := θ ≤ φ (t' - t)

/-- Definitional equality for `IsExogenouslyActive`. -/
theorem isExogenouslyActive_def (φ : ℝ → ℝ) (θ t t' : ℝ) :
    IsExogenouslyActive φ θ t t' = (θ ≤ φ (t' - t)) := rfl

@[simp, grind =] theorem isExogenouslyActive_iff (φ : ℝ → ℝ) (θ t t' : ℝ) :
    IsExogenouslyActive φ θ t t' ↔ θ ≤ φ (t' - t) := Iff.rfl

theorem isExogenouslyActive_iff_exogenousNodeState (φ : ℝ → ℝ) (θ t t' : ℝ) :
    IsExogenouslyActive φ θ t t' ↔ θ ≤ exogenousNodeState φ t t' := Iff.rfl

/-- If $\phi$ is strictly decreasing on $[0, \infty)$, exogenous activity is antitone on
$[t, \infty)$. -/
theorem antitoneOn_isExogenouslyActive {φ : ℝ → ℝ} (hφ : StrictAntiOn φ (Ici 0)) (θ t : ℝ) :
    AntitoneOn (IsExogenouslyActive φ θ t) (Ici t) := fun _ ht₁ _ ht₂ h₁₂ hact ↦
  hact.trans (hφ.antitoneOn (sub_nonneg.mpr ht₁) (sub_nonneg.mpr ht₂) (sub_le_sub_right h₁₂ t))

/-- Once an exogenously triggered node drops below threshold $\theta$ at time $t_1 \ge t$, it stays
inactive at every later time $t_2 \ge t_1$ under a strictly decreasing profile on $[0, \infty)$. -/
theorem not_isExogenouslyActive_of_le {φ : ℝ → ℝ} (hφ : StrictAntiOn φ (Ici 0))
    {θ t t₁ t₂ : ℝ} (ht₁ : t ≤ t₁) (h₁₂ : t₁ ≤ t₂) (hinact : ¬ IsExogenouslyActive φ θ t t₁) :
    ¬ IsExogenouslyActive φ θ t t₂ :=
  fun hact ↦ hinact (antitoneOn_isExogenouslyActive hφ θ t ht₁ (ht₁.trans h₁₂) h₁₂ hact)

/-- For a strictly decreasing profile $\phi$ on $[0, \infty)$ continuous on $[0, u_{\max}]$
($0 < u_{\max}$) with $\phi(0) \ge \theta > \phi(u_{\max})$, there exists a unique active holding
duration $d \in [0, u_{\max})$ with $\phi(d) = \theta$, and on $[t, t + u_{\max}]$ activity holds
iff $t' \le t + d$. -/
theorem existsUnique_exogenousHoldingDuration {φ : ℝ → ℝ} {θ t u_max : ℝ}
    (hφ_anti : StrictAntiOn φ (Ici 0)) (hu_pos : 0 < u_max)
    (hφ_cont : ContinuousOn φ (Icc 0 u_max)) (h0 : θ ≤ φ 0) (hu : φ u_max < θ) :
    ∃! d : ℝ, d ∈ Ico 0 u_max ∧ φ d = θ ∧
      ∀ t' ∈ Icc t (t + u_max), IsExogenouslyActive φ θ t t' ↔ t' ≤ t + d := by
  obtain ⟨d, hd_mem, hd_eq⟩ := intermediate_value_Icc' hu_pos.le hφ_cont ⟨hu.le, h0⟩
  have hd_lt : d < u_max := hd_mem.2.lt_of_ne fun heq ↦ (heq ▸ hd_eq ▸ hu).false
  refine ⟨d, ⟨⟨hd_mem.1, hd_lt⟩, hd_eq, fun t' ht' ↦ ?_⟩, fun d' hd' ↦
    hφ_anti.injOn hd'.1.1 hd_mem.1 (hd'.2.1.trans hd_eq.symm)⟩
  rw [isExogenouslyActive_iff, ← hd_eq]
  have hu' : (0 : ℝ) ≤ t' - t := sub_nonneg.mpr ht'.1
  exact ⟨fun hle ↦ le_of_not_gt fun hgt ↦ (hφ_anti hd_mem.1 hu' (by linarith)).not_ge hle,
    fun hle ↦ hφ_anti.antitoneOn hu' hd_mem.1 (by linarith)⟩

/-- Gompertz exponential hazard law $m(t) = \alpha \mathrm{e}^{\beta t}$. -/
noncomputable def gompertzRate (α β t : ℝ) : ℝ := α * Real.exp (β * t)

/-- Definitional equality for `gompertzRate`. -/
theorem gompertzRate_def (α β : ℝ) : gompertzRate α β = fun t ↦ α * Real.exp (β * t) := rfl

@[simp, grind =] theorem gompertzRate_apply (α β t : ℝ) :
    gompertzRate α β t = α * Real.exp (β * t) := rfl

theorem gompertzRate_zero (α β : ℝ) : gompertzRate α β 0 = α := by simp

/-- `gompertzRate α β t` is strictly positive for all $\beta, t \in \mathbb{R}$ when $0 < \alpha$.
-/
theorem gompertzRate_pos {α : ℝ} (hα : 0 < α) (β t : ℝ) : 0 < gompertzRate α β t :=
  mul_pos hα (Real.exp_pos (β * t))

/-- `gompertzRate α β` is strictly increasing on $\mathbb{R}$ when $0 < \alpha$ and $0 < \beta$. -/
theorem strictMono_gompertzRate {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictMono (gompertzRate α β) :=
  fun _ _ hst ↦ mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hst hβ)) hα

/-- Linear differential law $\frac{\mathrm{d}}{\mathrm{d}t}(\alpha \mathrm{e}^{\beta t}) =
\beta (\alpha \mathrm{e}^{\beta t})$ for `gompertzRate`. -/
theorem hasDerivAt_gompertzRate (α β t : ℝ) :
    HasDerivAt (gompertzRate α β) (β * gompertzRate α β t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ β * s) β t := by simpa using (hasDerivAt_id t).const_mul β
  simpa [gompertzRate_def, gompertzRate_apply, mul_comm, mul_left_comm, mul_assoc] using
    hlin.exp.const_mul α

end ExogenousAndGompertz

/-! ### 2. Finite-graph signal network configurations, active fractions, and Markov generator -/

section FiniteGraphConfigs

/-- Initial all-passive network configuration $(0, \ldots, 0)$ on $n$ nodes. -/
def passiveConfig (n : ℕ) : Fin n → Bool := fun _ ↦ false

/-- Definitional equality for `passiveConfig`. -/
theorem passiveConfig_def (n : ℕ) : passiveConfig n = fun _ ↦ false := rfl

@[simp, grind =] theorem passiveConfig_apply (n : ℕ) (i : Fin n) : passiveConfig n i = false := rfl

/-- Real $\{0, 1\}$-valued activity state $X_i \in \{0, 1\}$ of node $i$ in configuration $x$. -/
def nodeState {n : ℕ} (x : Fin n → Bool) (i : Fin n) : ℝ := if x i = true then 1 else 0

/-- Definitional equality for `nodeState`. -/
theorem nodeState_def {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    nodeState x i = if x i = true then 1 else 0 := rfl

@[simp, grind =] theorem nodeState_passiveConfig (n : ℕ) (i : Fin n) :
    nodeState (passiveConfig n) i = 0 := rfl

@[simp, grind =] theorem nodeState_of_eq_true {n : ℕ} {x : Fin n → Bool} {i : Fin n}
    (h : x i = true) : nodeState x i = 1 := by simp [nodeState_def, h]

@[simp, grind =] theorem nodeState_of_eq_false {n : ℕ} {x : Fin n → Bool} {i : Fin n}
    (h : x i = false) : nodeState x i = 0 := by simp [nodeState_def, h]

/-- Global fraction $a = \frac{1}{n} \sum_{j=1}^n \mathbf{1}_{\{x_j = 1\}}$ of active nodes in $x$.
-/
noncomputable def activeFraction {n : ℕ} (x : Fin n → Bool) : ℝ :=
  ((Finset.univ.filter (fun j : Fin n ↦ x j = true)).card : ℝ) / n

/-- Definitional equality for `activeFraction`. -/
theorem activeFraction_def {n : ℕ} (x : Fin n → Bool) :
    activeFraction x = ((Finset.univ.filter (fun j : Fin n ↦ x j = true)).card : ℝ) / n := rfl

/-- Representation of `activeFraction` as the average of `nodeState` across all $n$ nodes. -/
theorem activeFraction_eq_sum_nodeState {n : ℕ} (x : Fin n → Bool) :
    activeFraction x = (∑ j : Fin n, nodeState x j) / n := by
  simp_rw [activeFraction_def, nodeState_def]; simp [Finset.sum_boole]

/-- For $1 \le n$, `activeFraction x` lies in $[0, 1]$. -/
theorem activeFraction_mem_Icc {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    activeFraction x ∈ Icc 0 1 := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [activeFraction_def]
  refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).mpr ?_⟩
  exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _).trans (by simp)

@[simp, grind =] theorem activeFraction_passiveConfig (n : ℕ) :
    activeFraction (passiveConfig n) = 0 := by simp [activeFraction_def]

/-- For $1 \le n$, the global active fraction of the all-active configuration is `1`. -/
theorem activeFraction_true {n : ℕ} (hn : 1 ≤ n) : activeFraction (fun _ : Fin n ↦ true) = 1 := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  simp [activeFraction_def, hne]

/-- Single-coordinate spin flip toggling node $i$ between `false` and `true`. -/
def flipNode {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool := Function.update x i (!x i)

/-- Definitional equality for `flipNode`. -/
theorem flipNode_def {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipNode x i = Function.update x i (!x i) := rfl

@[simp, grind =] theorem flipNode_same {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipNode x i i = !x i := by simp [flipNode_def]

@[simp, grind =] theorem flipNode_of_ne {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (hij : j ≠ i) :
    flipNode x i j = x j := by simp [flipNode_def, hij]

@[simp, grind =] theorem flipNode_flipNode {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipNode (flipNode x i) i = x := by
  ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]

/-- Flipping a single node always produces a configuration distinct from `x`. -/
theorem flipNode_ne {n : ℕ} (x : Fin n → Bool) (i : Fin n) : flipNode x i ≠ x := fun h ↦ by
  have hi := congr_fun h i; rw [flipNode_same] at hi; cases x i <;> simp at hi

/-- For any fixed configuration `x`, the single-flip map `i ↦ flipNode x i` is injective. -/
theorem flipNode_injective {n : ℕ} (x : Fin n → Bool) : Function.Injective (flipNode x) := by
  intro i j hij; by_contra hne
  have hi := congr_fun hij i; rw [flipNode_same, flipNode_of_ne x hne] at hi
  cases x i <;> simp at hi

end FiniteGraphConfigs

section FiniteGraphGenerator
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Every node with a nonempty neighborhood in a finite simple graph has positive degree. -/
theorem card_neighborFinset_pos {i : Fin n} (hN : (G.neighborFinset i).Nonempty) :
    0 < (G.neighborFinset i).card := hN.card_pos

/-- Fraction $a_i = \frac{1}{|N(i)|} \sum_{j \in N(i)} \mathbf{1}_{\{x_j = 1\}}$ of active
neighbors of node $i$ in configuration $x$ on graph $G$. -/
noncomputable def activeNeighborFraction (x : Fin n → Bool) (i : Fin n) : ℝ :=
  (((G.neighborFinset i).filter (fun j ↦ x j = true)).card : ℝ) / (G.neighborFinset i).card

/-- Definitional equality for `activeNeighborFraction`. -/
theorem activeNeighborFraction_def (x : Fin n → Bool) (i : Fin n) :
    activeNeighborFraction G x i =
      (((G.neighborFinset i).filter (fun j ↦ x j = true)).card : ℝ) /
        (G.neighborFinset i).card := rfl

/-- Sum-of-indicators representation of `activeNeighborFraction`. -/
theorem activeNeighborFraction_eq_sum_nodeState (x : Fin n → Bool) (i : Fin n) :
    activeNeighborFraction G x i =
      (∑ j ∈ G.neighborFinset i, nodeState x j) / (G.neighborFinset i).card := by
  simp_rw [activeNeighborFraction_def, nodeState_def]; simp [Finset.sum_boole]

/-- When node $i$ has at least one neighbor, `activeNeighborFraction G x i` lies in $[0, 1]$. -/
theorem activeNeighborFraction_mem_Icc (x : Fin n → Bool) {i : Fin n}
    (hN : (G.neighborFinset i).Nonempty) : activeNeighborFraction G x i ∈ Icc 0 1 := by
  have hpos : (0 : ℝ) < (G.neighborFinset i).card := Nat.cast_pos.mpr hN.card_pos
  rw [activeNeighborFraction_def]
  exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le,
    (div_le_one hpos).mpr (Nat.cast_le.mpr (Finset.card_filter_le _ _))⟩

@[simp, grind =] theorem activeNeighborFraction_passiveConfig (i : Fin n) :
    activeNeighborFraction G (passiveConfig n) i = 0 := by simp [activeNeighborFraction_def]

/-- In the all-active configuration, every node with a nonempty neighborhood has active-neighbor
fraction `1`. -/
theorem activeNeighborFraction_true {i : Fin n} (hN : (G.neighborFinset i).Nonempty) :
    activeNeighborFraction G (fun _ ↦ true) i = 1 := by
  have hne : ((G.neighborFinset i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.card_pos.ne'
  rw [activeNeighborFraction_def, Finset.filter_true_of_mem fun _ _ ↦ rfl, div_self hne]

/-- Local passive-to-active transition rate $\Gamma_+(i) = \lambda(a_i)$ at node $i$. -/
noncomputable def localActivationRate (lam : ℝ → ℝ) (x : Fin n → Bool) (i : Fin n) : ℝ :=
  lam (activeNeighborFraction G x i)

/-- Definitional equality for `localActivationRate`. -/
theorem localActivationRate_def (lam : ℝ → ℝ) (x : Fin n → Bool) :
    localActivationRate G lam x = fun i ↦ lam (activeNeighborFraction G x i) := rfl

@[simp, grind =] theorem localActivationRate_apply (lam : ℝ → ℝ) (x : Fin n → Bool) (i : Fin n) :
    localActivationRate G lam x i = lam (activeNeighborFraction G x i) := rfl

/-- Local active-to-passive transition rate $\Gamma_-(i) = \mu(a_i)$ at node $i$. -/
noncomputable def localDeactivationRate (mu : ℝ → ℝ) (x : Fin n → Bool) (i : Fin n) : ℝ :=
  mu (activeNeighborFraction G x i)

/-- Definitional equality for `localDeactivationRate`. -/
theorem localDeactivationRate_def (mu : ℝ → ℝ) (x : Fin n → Bool) :
    localDeactivationRate G mu x = fun i ↦ mu (activeNeighborFraction G x i) := rfl

@[simp, grind =] theorem localDeactivationRate_apply (mu : ℝ → ℝ) (x : Fin n → Bool) (i : Fin n) :
    localDeactivationRate G mu x i = mu (activeNeighborFraction G x i) := rfl

/-- Exact $2^n \times 2^n$ continuous-time Markov generator on `Fin n → Bool` of the finite-graph
signal network with local activation function $\lambda$ and deactivation function $\mu$. -/
noncomputable def signalNetworkGenerator (lam mu : ℝ → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  fun x y ↦
    if y = x then
      -∑ z ∈ Finset.univ.erase x,
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ z = flipNode x i),
          if x i = false then localActivationRate G lam x i else localDeactivationRate G mu x i
    else
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ y = flipNode x i),
        if x i = false then localActivationRate G lam x i else localDeactivationRate G mu x i

/-- Definitional equality for `signalNetworkGenerator`. -/
theorem signalNetworkGenerator_def (lam mu : ℝ → ℝ) (x y : Fin n → Bool) :
    signalNetworkGenerator G lam mu x y =
      if y = x then
        -∑ z ∈ Finset.univ.erase x,
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ z = flipNode x i),
            if x i = false then localActivationRate G lam x i else localDeactivationRate G mu x i
      else
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ y = flipNode x i),
          if x i = false then localActivationRate G lam x i
          else localDeactivationRate G mu x i := rfl

/-- Off-diagonal entry formula for `signalNetworkGenerator`. -/
theorem signalNetworkGenerator_of_ne (lam mu : ℝ → ℝ) {x y : Fin n → Bool} (hxy : x ≠ y) :
    signalNetworkGenerator G lam mu x y =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ y = flipNode x i),
        if x i = false then localActivationRate G lam x i else localDeactivationRate G mu x i := by
  rw [signalNetworkGenerator_def, ite_eq_right hxy.symm]

@[simp, grind =] theorem signalNetworkGenerator_apply_flipNode (lam mu : ℝ → ℝ)
    (x : Fin n → Bool) (i : Fin n) :
    signalNetworkGenerator G lam mu x (flipNode x i) =
      if x i = false then localActivationRate G lam x i else localDeactivationRate G mu x i := by
  rw [signalNetworkGenerator_of_ne G lam mu (flipNode_ne x i).symm]
  have hflt : Finset.univ.filter (fun j : Fin n ↦ flipNode x i = flipNode x j) = {i} := by
    ext j; simp [(flipNode_injective x).eq_iff, eq_comm]
  rw [hflt, Finset.sum_singleton]

/-- Off-diagonal transitions that are not single-node flips have rate `0`. -/
theorem signalNetworkGenerator_apply_of_forall_ne_flipNode (lam mu : ℝ → ℝ) {x y : Fin n → Bool}
    (hxy : x ≠ y) (hno : ∀ i : Fin n, y ≠ flipNode x i) :
    signalNetworkGenerator G lam mu x y = 0 := by
  rw [signalNetworkGenerator_of_ne G lam mu hxy]
  exact Finset.sum_eq_zero fun i hi ↦ absurd (Finset.mem_filter.mp hi).2 (hno i)

private lemma sum_erase_signalNetworkGenerator (lam mu : ℝ → ℝ) (x : Fin n → Bool)
    (f : (Fin n → Bool) → ℝ) :
    ∑ y ∈ Finset.univ.erase x, signalNetworkGenerator G lam mu x y * f y =
      ∑ i : Fin n,
        (if x i = false then localActivationRate G lam x i else localDeactivationRate G mu x i) *
          f (flipNode x i) := by
  have hrew : ∑ y ∈ Finset.univ.erase x, signalNetworkGenerator G lam mu x y * f y =
      ∑ y ∈ Finset.univ.erase x, ∑ i : Fin n,
        if y = flipNode x i then
          (if x i = false then localActivationRate G lam x i else localDeactivationRate G mu x i) *
            f y
        else 0 := Finset.sum_congr rfl fun y hy ↦ by
    rw [signalNetworkGenerator_of_ne G lam mu (Finset.ne_of_mem_erase hy).symm, Finset.sum_mul,
      Finset.sum_filter]
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (flipNode x i)]
  · simp
  · intro y _ hyi; exact ite_eq_right hyi
  · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨flipNode_ne x i, Finset.mem_univ _⟩) hmem

@[simp, grind =] theorem signalNetworkGenerator_diag (lam mu : ℝ → ℝ) (x : Fin n → Bool) :
    signalNetworkGenerator G lam mu x x =
      -∑ i : Fin n,
        if x i = false then localActivationRate G lam x i else localDeactivationRate G mu x i := by
  have h := sum_erase_signalNetworkGenerator G lam mu x (fun _ ↦ 1)
  simp only [mul_one] at h
  have hsum : ∑ y ∈ Finset.univ.erase x,
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ y = flipNode x i),
        (if x i = false then localActivationRate G lam x i else localDeactivationRate G mu x i) =
      ∑ i : Fin n,
        if x i = false then localActivationRate G lam x i else localDeactivationRate G mu x i := by
    rw [← h]
    exact Finset.sum_congr rfl fun y hy ↦ by
      rw [signalNetworkGenerator_of_ne G lam mu (Finset.ne_of_mem_erase hy).symm]
  rw [signalNetworkGenerator_def, ite_eq_left rfl, hsum]

/-- Every row of `signalNetworkGenerator G lam mu` sums to `0`. -/
theorem sum_signalNetworkGenerator_row (lam mu : ℝ → ℝ) (x : Fin n → Bool) :
    ∑ y : Fin n → Bool, signalNetworkGenerator G lam mu x y = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), signalNetworkGenerator_diag]
  have h := sum_erase_signalNetworkGenerator G lam mu x (fun _ ↦ 1)
  simp only [mul_one] at h; rw [h, neg_add_cancel]

/-- Whenever every node of $G$ has at least one neighbor and $\lambda, \mu \ge 0$ on $[0, 1]$,
`signalNetworkGenerator G lam mu` is a conservative Markov generator. -/
theorem isMarkovGenerator_signalNetworkGenerator {lam mu : ℝ → ℝ}
    (hN : ∀ i : Fin n, (G.neighborFinset i).Nonempty)
    (hrates : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a) :
    (signalNetworkGenerator G lam mu).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun x y hxy ↦ ?_, sum_signalNetworkGenerator_row G lam mu⟩
  rw [signalNetworkGenerator_of_ne G lam mu hxy]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hmem := activeNeighborFraction_mem_Icc G x (hN i)
  split_ifs <;> [exact (hrates _ hmem).1; exact (hrates _ hmem).2]

/-- Action of `signalNetworkGenerator` on the node-activity observable $x \mapsto X_i(x)$:
$(Q X_i)(x) = (1 - X_i(x)) \Gamma_+(i, x) - X_i(x) \Gamma_-(i, x)$. -/
theorem signalNetworkGenerator_mulVec_nodeState (lam mu : ℝ → ℝ) (i : Fin n) (x : Fin n → Bool) :
    (signalNetworkGenerator G lam mu *ᵥ (fun y ↦ nodeState y i)) x =
      (1 - nodeState x i) * localActivationRate G lam x i -
        nodeState x i * localDeactivationRate G mu x i := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    sum_erase_signalNetworkGenerator, signalNetworkGenerator_diag, neg_mul, Finset.sum_mul,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.sum_eq_single i]
  · cases hx : x i <;> simp [hx]
  · intro j _ hji; simp [nodeState_def, flipNode_of_ne x (Ne.symm hji)]
  · simp

/-- Exact Kolmogorov drift identity for the expected state of node $i$ under any distribution
weight $p$ on `Fin n → Bool` evolving along `signalNetworkGenerator G lam mu`. -/
theorem sum_vecMul_signalNetworkGenerator_nodeState (lam mu : ℝ → ℝ) (p : (Fin n → Bool) → ℝ)
    (i : Fin n) :
    ∑ y : Fin n → Bool, (p ᵥ* signalNetworkGenerator G lam mu) y * nodeState y i =
      ∑ x : Fin n → Bool, p x *
        ((1 - nodeState x i) * localActivationRate G lam x i -
          nodeState x i * localDeactivationRate G mu x i) := by
  calc
    ∑ y : Fin n → Bool, (p ᵥ* signalNetworkGenerator G lam mu) y * nodeState y i
      = (p ᵥ* signalNetworkGenerator G lam mu) ⬝ᵥ (fun y ↦ nodeState y i) := rfl
    _ = p ⬝ᵥ (signalNetworkGenerator G lam mu *ᵥ (fun y ↦ nodeState y i)) :=
        (Matrix.dotProduct_mulVec p (signalNetworkGenerator G lam mu) _).symm
    _ = _ := Finset.sum_congr rfl fun x _ ↦ by rw [signalNetworkGenerator_mulVec_nodeState]

/-- Exact Kolmogorov drift identity for the expected global active fraction
$\sum_x p(x)\, a(x)$ on `signalNetworkGenerator G lam mu`. -/
theorem sum_vecMul_signalNetworkGenerator_activeFraction (lam mu : ℝ → ℝ)
    (p : (Fin n → Bool) → ℝ) :
    ∑ y : Fin n → Bool, (p ᵥ* signalNetworkGenerator G lam mu) y * activeFraction y =
      (∑ x : Fin n → Bool, p x * ∑ i : Fin n,
        ((1 - nodeState x i) * localActivationRate G lam x i -
          nodeState x i * localDeactivationRate G mu x i)) / n := by
  have hdiv : ∑ y : Fin n → Bool, (p ᵥ* signalNetworkGenerator G lam mu) y * activeFraction y =
      (∑ y : Fin n → Bool, (p ᵥ* signalNetworkGenerator G lam mu) y * ∑ i : Fin n, nodeState y i) /
        n := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [activeFraction_eq_sum_nodeState, mul_div_assoc]
  rw [hdiv]; congr 1
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [sum_vecMul_signalNetworkGenerator_nodeState]; rw [Finset.sum_comm]

end FiniteGraphGenerator

end Papers.arxiv_2505_21350
