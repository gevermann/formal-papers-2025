module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Placke, Grace M. Sommers, Nikolas
   P. Breuckmann, Tibor Rakovszky, Vedika Khemani, "Expansion creates spin-glass order in
   finite-connectivity models: a rigorous and intuitive approach from the theory of LDPC codes",
   arXiv:2507.13342 (v1), https://arxiv.org/abs/2507.13342. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.EntropyTail
public import PaperLib.InformationTheory.Coding.ExpanderCode
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Papers.arxiv_2507_13342.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy Landscape Barriers, Clustering, and Shattering

Formalization of the energy-landscape analysis from Section 4.1 (`sec:bottlenecks_proof_main`)
and Appendix D.1 (`app:complexity`) of Placke et al., "Expansion creates spin-glass order in
finite-connectivity models: a rigorous and intuitive approach from the theory of LDPC codes"
(`arXiv:2507.13342v1`), proved under standard Lean axioms.

## Main declarations

- **Codeword clustering**: `isCodeClustering_of_isCodeExpanding`.
- **Extensive energy barriers and free-energy bottlenecks around low-energy states**:
  `energy_barrier_lower_bound`, `energy_barrier_along_path`, `lowEnergyBall`,
  `mem_lowEnergyBall_iff`, `self_mem_lowEnergyBall`, `gibbs_bottleneck_around_lowEnergy_state`,
  `tendsto_gibbs_bottleneck_around_lowEnergy_state`.
- **Cluster diameter bounds and boundary isolation**: `cluster_diameter_le`,
  `card_cluster_le_hammingBallVolume`, `hammingBoundary_cluster_subset_compl_lowEnergySet`,
  `lt_syndromeEnergy_of_mem_hammingBoundary_cluster`.
- **Low-energy cardinality and zero-energy entropy**: `IsFullRank.card_lowEnergySet_eq`,
  `landscapeConfigEntropyDensity_zero_eq_groundStateEntropyDensity`,
  `landscapeConfigEntropyDensity_zero_eq_codeRate`.
- **Entropy lower bounds, check density, and landscape shattering/incongruence**:
  `landscape_minEntropy_lower_bound`, `landscape_entropy_lower_bound`, `binEntropy_excess_pos`,
  `IsCodeExpanding.checkDensity_ge`, `thm_energy_landscape_shattering`.

## Source correspondence

Corresponds to `main_classical_ldpc_arXiv.tex`
(`arXiv:2507.13342v1`):
- `\label{lem:clustering}`: `isCodeClustering_of_isCodeExpanding`.
- `\label{eq:energy_landscape_barriers}`: `energy_barrier_lower_bound`,
  `energy_barrier_along_path`.
- `\label{eq:bottleneck_low_energy}`: `lowEnergyBall`, `gibbs_bottleneck_around_lowEnergy_state`,
  `tendsto_gibbs_bottleneck_around_lowEnergy_state`.
- `\label{lem:cluster_diameter}`: `cluster_diameter_le`, `card_cluster_le_hammingBallVolume`,
  `hammingBoundary_cluster_subset_compl_lowEnergySet`.
- `\label{eq:sconf_energy_proof3}`: `IsFullRank.card_lowEnergySet_eq`.
- `\label{eq:thm:landscape_complexity}`: `landscape_minEntropy_lower_bound`,
  `landscape_entropy_lower_bound`.
- `\label{thm:energy_landscape_shattering}` and `\label{thm:landscape_expanders}`:
  `landscapeConfigEntropyDensity_zero_eq_codeRate`, `binEntropy_excess_pos`,
  `IsCodeExpanding.checkDensity_ge`, `thm_energy_landscape_shattering`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_13342

open Finset Filter Function
open scoped Matrix Topology

/-! ### 1. Codeword Clustering from Code Expansion -/

section Clustering

variable {m n : ℕ}

/-- A `(δ, γ)`-code-expanding parity-check matrix is `(ε, ε / γ, δ)`-clustering with
`0 < ε / γ < δ` for every `0 < ε < δ * γ`. -/
theorem isCodeClustering_of_isCodeExpanding {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {δ γ ε : ℝ} (h : H.IsCodeExpanding δ γ) (hε0 : 0 < ε) (hεδγ : ε < δ * γ) :
    0 < ε / γ ∧ ε / γ < δ ∧ H.IsCodeClustering ε (ε / γ) δ :=
  ⟨div_pos hε0 h.pos_gamma, (div_lt_iff₀ h.pos_gamma).mpr hεδγ, h.isCodeClustering ε⟩

end Clustering

/-! ### 2. Extensive Energy Barriers Around Low-Energy States -/

section EnergyBarriers

variable {m n : ℕ}

private theorem hammingDist_eq_hammingNorm_sub {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    hammingDist u v = hammingNorm (u - v) := by
  simp [hammingDist, hammingNorm, sub_ne_zero]

private theorem hammingNorm_sub_le_add {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    hammingNorm (u - v) ≤ hammingNorm u + hammingNorm v := by
  rw [← hammingDist_eq_hammingNorm_sub]
  simpa [hammingDist_zero_right, hammingDist_zero_left] using hammingDist_triangle u 0 v

/-- Extensive energy barrier lower bound around any configuration `x`: for a `(δ, γ)`-expanding
parity-check matrix `H` and any `y` within Hamming distance `δ * n` of `x`,
`γ * d_H(x, y) - 2 E(x) ≤ E(y) - E(x)`. -/
theorem energy_barrier_lower_bound {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {δ γ : ℝ} (h : H.IsCodeExpanding δ γ) {x y : Fin n → ZMod 2}
    (hd : (hammingDist x y : ℝ) ≤ δ * (n : ℝ)) :
    γ * (hammingDist x y : ℝ) - 2 * (syndromeEnergy H x : ℝ) ≤
      (syndromeEnergy H y : ℝ) - (syndromeEnergy H x : ℝ) := by
  have hnorm : (hammingNorm (x - y) : ℝ) ≤ δ * (Fintype.card (Fin n) : ℝ) := by
    rwa [← hammingDist_eq_hammingNorm_sub, Fintype.card_fin]
  have hexp := h.bound hnorm
  rw [← hammingDist_eq_hammingNorm_sub, Matrix.mulVec_sub] at hexp
  have htri : (hammingNorm (H *ᵥ x - H *ᵥ y) : ℝ) ≤
      (hammingNorm (H *ᵥ x) : ℝ) + (hammingNorm (H *ᵥ y) : ℝ) := by
    exact_mod_cast hammingNorm_sub_le_add (H *ᵥ x) (H *ᵥ y)
  rw [syndromeEnergy_def, syndromeEnergy_def]
  linarith

private theorem exists_adjacent_crossing_of_isChain {α : Type*} {P : α → Prop}
    {R : α → α → Prop} {v : List α} {x y : α}
    (hchain : v.IsChain R) (hhead : v.head? = some x) (hlast : v.getLast? = some y)
    (hPx : P x) (hPy : ¬ P y) :
    ∃ u ∈ v, ∃ w ∈ v, P u ∧ ¬ P w ∧ R u w := by
  induction v generalizing x with
  | nil => simp at hhead
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact absurd (hlast ▸ hPx) hPy
    | cons b t' =>
      obtain ⟨hab, hchain'⟩ := List.isChain_cons_cons.mp hchain
      by_cases hPb : P b
      · have hlast' : (b :: t').getLast? = some y := by simpa using hlast
        obtain ⟨u, hu, w, hw, hPu, hPw, hR⟩ := ih hchain' rfl hlast' hPb
        exact ⟨u, List.mem_cons_of_mem a hu, w, List.mem_cons_of_mem a hw, hPu, hPw, hR⟩
      · exact ⟨a, List.mem_cons_self .., b,
          List.mem_cons_of_mem a (List.mem_cons_self ..), hPx, hPb, hab⟩

/-- Any `ξ`-step path in configuration space with `ξ ≤ δ - 2 * ε / γ` starting at a low-energy
state `x` (`E(x) ≤ ε * n`) and ending at a state `y` at Hamming distance `> δ * n` must pass
through a state `z` with syndrome energy strictly exceeding `ε * n`. -/
theorem energy_barrier_along_path {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {δ γ ε ξ : ℝ} {x y : Fin n → ZMod 2} {v : List (Fin n → ZMod 2)}
    (h : H.IsCodeExpanding δ γ) (hxy : δ * (n : ℝ) < (hammingDist x y : ℝ))
    (hεδγ : ε < δ * γ / 2) (hξ : ξ ≤ δ - 2 * ε / γ)
    (hx : (syndromeEnergy H x : ℝ) ≤ ε * (n : ℝ))
    (hv : IsXiStepPath Finset.univ ξ v) (hhead : v.head? = some x)
    (hlast : v.getLast? = some y) :
    ∃ z ∈ v, ε * (n : ℝ) < (syndromeEnergy H z : ℝ) := by
  have hγ : 0 < γ := h.pos_gamma
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn_eq
    have hdist0 : hammingDist x y = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [Fintype.card_fin] using
        (hammingDist_le_card_fintype (x := x) (y := y)))
    simp [hdist0] at hxy
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hε0 : 0 ≤ ε := by
    have hx_nn : (0 : ℝ) ≤ (syndromeEnergy H x : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hμ_lt : 2 * ε / γ < δ := by
    rw [div_lt_iff₀ hγ]
    linarith
  have hPx : (hammingDist x x : ℝ) ≤ (2 * ε / γ) * (n : ℝ) := by
    rw [hammingDist_self, Nat.cast_zero]
    positivity
  have hPy : ¬ (hammingDist x y : ℝ) ≤ (2 * ε / γ) * (n : ℝ) := by
    push Not
    exact (mul_lt_mul_of_pos_right hμ_lt hn_rpos).trans hxy
  obtain ⟨_, _, hchain⟩ := (isXiStepPath_iff Finset.univ ξ v).mp hv
  obtain ⟨u, _, w, hw, hPu, hPw, huw⟩ :=
    exists_adjacent_crossing_of_isChain (P := fun z ↦ (hammingDist x z : ℝ) ≤ (2 * ε / γ) * (n : ℝ))
      hchain hhead hlast hPx hPy
  push Not at hPw
  have htri : (hammingDist x w : ℝ) ≤ (hammingDist x u : ℝ) + (hammingDist u w : ℝ) := by
    exact_mod_cast hammingDist_triangle x u w
  have hdw_le : (hammingDist x w : ℝ) ≤ δ * (n : ℝ) := by
    have hsum_le : (2 * ε / γ + ξ) * (n : ℝ) ≤ δ * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hn_rpos.le
    linarith
  have hbar := energy_barrier_lower_bound h hdw_le
  have hγd : 2 * ε * (n : ℝ) < γ * (hammingDist x w : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hPw hγ
    have hsimp : γ * ((2 * ε / γ) * (n : ℝ)) = 2 * ε * (n : ℝ) := by
      field_simp [hγ.ne']
    linarith
  exact ⟨w, hw, by linarith⟩

end EnergyBarriers

/-! ### 3. Free-Energy Bottleneck Around Any Low-Energy State -/

section FreeEnergyBottleneck

variable {m n : ℕ}

/-- Open Hamming ball `{y | d_H(x, y) < ρ * n}` of relative radius `ρ` centered at `x`. -/
noncomputable def lowEnergyBall (x : Fin n → ZMod 2) (ρ : ℝ) : Finset (Fin n → ZMod 2) := by
  classical
  exact Finset.univ.filter fun y ↦ (hammingDist x y : ℝ) < ρ * (n : ℝ)

/-- Membership characterization for `lowEnergyBall`. -/
@[simp, grind =]
theorem mem_lowEnergyBall_iff (x : Fin n → ZMod 2) (ρ : ℝ) (y : Fin n → ZMod 2) :
    y ∈ lowEnergyBall x ρ ↔ (hammingDist x y : ℝ) < ρ * (n : ℝ) := by
  classical
  simp [lowEnergyBall]

/-- The center `x` lies in `lowEnergyBall x ρ` whenever `0 < ρ` and `0 < n`. -/
theorem self_mem_lowEnergyBall (x : Fin n → ZMod 2) {ρ : ℝ} (hρ : 0 < ρ) (hn : 0 < n) :
    x ∈ lowEnergyBall x ρ := by
  rw [mem_lowEnergyBall_iff, hammingDist_self, Nat.cast_zero]
  exact mul_pos hρ (Nat.cast_pos.mpr hn)

/-- Free-energy bottleneck around any low-energy configuration `x`: for a `(δ, γ)`-expanding
matrix `H`, inverse temperature `β ≥ 0`, `E(x) ≤ ε_x * n`, `ε_x < ε`, boundary width
`η ≤ δ - 2 * ε / γ`, and `0 < n`, the relative Gibbs weight of the `η`-boundary of
`lowEnergyBall x (2 * ε / γ)` is bounded by `exp (n * (log 2 - β * (ε - ε_x)))`. -/
theorem gibbs_bottleneck_around_lowEnergy_state {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {δ γ β ε_x ε η : ℝ} {x : Fin n → ZMod 2}
    (h : H.IsCodeExpanding δ γ) (hβ : 0 ≤ β) (hεx : ε_x < ε)
    (hη : η ≤ δ - 2 * ε / γ) (hx : (syndromeEnergy H x : ℝ) ≤ ε_x * (n : ℝ)) (hn : 0 < n) :
    gibbsSetProb H β (hammingBoundary η (lowEnergyBall x (2 * ε / γ))) /
      gibbsSetProb H β (lowEnergyBall x (2 * ε / γ)) ≤
        Real.exp ((n : ℝ) * (Real.log 2 - β * (ε - ε_x))) := by
  set Ω := lowEnergyBall x (2 * ε / γ)
  have hγ : 0 < γ := h.pos_gamma
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hεx0 : 0 ≤ ε_x := by
    have hx_nn : (0 : ℝ) ≤ (syndromeEnergy H x : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hε0 : 0 < ε := lt_of_le_of_lt hεx0 hεx
  have hxΩ : x ∈ Ω := self_mem_lowEnergyBall x (div_pos (by linarith) hγ) hn
  have hZ_pos : 0 < gibbsPartition H β := gibbsPartition_pos H β
  have hnum_eq : gibbsSetProb H β (hammingBoundary η Ω) =
      (∑ u ∈ hammingBoundary η Ω, gibbsWeight H β u) / gibbsPartition H β := by
    simp only [gibbsSetProb_def, gibbsProb_def, div_eq_mul_inv, ← Finset.sum_mul]
  have hden_eq : gibbsSetProb H β Ω =
      (∑ w ∈ Ω, gibbsWeight H β w) / gibbsPartition H β := by
    simp only [gibbsSetProb_def, gibbsProb_def, div_eq_mul_inv, ← Finset.sum_mul]
  have hratio_eq : gibbsSetProb H β (hammingBoundary η Ω) / gibbsSetProb H β Ω =
      (∑ u ∈ hammingBoundary η Ω, gibbsWeight H β u) / ∑ w ∈ Ω, gibbsWeight H β w := by
    rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hZ_pos.ne']
  have hx_le_sum : gibbsWeight H β x ≤ ∑ w ∈ Ω, gibbsWeight H β w :=
    Finset.single_le_sum (fun w _ ↦ (gibbsWeight_pos H β w).le) hxΩ
  have hsum_nn : 0 ≤ ∑ u ∈ hammingBoundary η Ω, gibbsWeight H β u :=
    Finset.sum_nonneg fun u _ ↦ (gibbsWeight_pos H β u).le
  have hstep1 : (∑ u ∈ hammingBoundary η Ω, gibbsWeight H β u) / ∑ w ∈ Ω, gibbsWeight H β w ≤
      (∑ u ∈ hammingBoundary η Ω, gibbsWeight H β u) / gibbsWeight H β x :=
    div_le_div_of_nonneg_left hsum_nn (gibbsWeight_pos H β x) hx_le_sum
  have hstep2 : (∑ u ∈ hammingBoundary η Ω, gibbsWeight H β u) / gibbsWeight H β x =
      ∑ u ∈ hammingBoundary η Ω,
        Real.exp (-β * ((syndromeEnergy H u : ℝ) - (syndromeEnergy H x : ℝ))) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← div_eq_mul_inv, gibbsWeight_def, gibbsWeight_def, ← Real.exp_sub,
      syndromeEnergy_def, syndromeEnergy_def]
    congr 1
    ring
  have hterm : ∀ u ∈ hammingBoundary η Ω,
      Real.exp (-β * ((syndromeEnergy H u : ℝ) - (syndromeEnergy H x : ℝ))) ≤
        Real.exp (-β * ((n : ℝ) * (ε - ε_x))) := by
    intro u hu
    obtain ⟨hu_not, w, hwΩ, huw⟩ := (mem_hammingBoundary_iff η Ω u).mp hu
    have hdu_ge : (2 * ε / γ) * (n : ℝ) ≤ (hammingDist x u : ℝ) := by
      have hnot := (mem_lowEnergyBall_iff x (2 * ε / γ) u).not.mp hu_not
      exact not_lt.mp hnot
    have hdw_lt : (hammingDist x w : ℝ) < (2 * ε / γ) * (n : ℝ) :=
      (mem_lowEnergyBall_iff x (2 * ε / γ) w).mp hwΩ
    have htri : (hammingDist x u : ℝ) ≤ (hammingDist x w : ℝ) + (hammingDist u w : ℝ) := by
      rw [hammingDist_comm u w]
      exact_mod_cast hammingDist_triangle x w u
    have hdu_le : (hammingDist x u : ℝ) ≤ δ * (n : ℝ) := by
      have hsum_le : (2 * ε / γ + η) * (n : ℝ) ≤ δ * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hn_rpos.le
      linarith
    have hbar := energy_barrier_lower_bound h hdu_le
    have hγd : 2 * ε * (n : ℝ) ≤ γ * (hammingDist x u : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hdu_ge hγ.le
      have hsimp : γ * ((2 * ε / γ) * (n : ℝ)) = 2 * ε * (n : ℝ) := by
        field_simp [hγ.ne']
      linarith
    have hEdiff : (n : ℝ) * (ε - ε_x) ≤
        (syndromeEnergy H u : ℝ) - (syndromeEnergy H x : ℝ) := by
      nlinarith
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hcard_le : (#(hammingBoundary η Ω) : ℝ) ≤ (2 : ℝ) ^ n := by
    have hnat : #(hammingBoundary η Ω) ≤ 2 ^ n := by
      calc
        #(hammingBoundary η Ω) ≤ #(Finset.univ : Finset (Fin n → ZMod 2)) :=
          Finset.card_le_univ _
        _ = 2 ^ n := by simp [ZMod.card]
    exact_mod_cast hnat
  have hpow_exp : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  calc
    gibbsSetProb H β (hammingBoundary η Ω) / gibbsSetProb H β Ω
        = (∑ u ∈ hammingBoundary η Ω, gibbsWeight H β u) / ∑ w ∈ Ω, gibbsWeight H β w :=
          hratio_eq
    _ ≤ (∑ u ∈ hammingBoundary η Ω, gibbsWeight H β u) / gibbsWeight H β x := hstep1
    _ = ∑ u ∈ hammingBoundary η Ω,
          Real.exp (-β * ((syndromeEnergy H u : ℝ) - (syndromeEnergy H x : ℝ))) := hstep2
    _ ≤ ∑ _u ∈ hammingBoundary η Ω, Real.exp (-β * ((n : ℝ) * (ε - ε_x))) :=
          Finset.sum_le_sum hterm
    _ = (#(hammingBoundary η Ω) : ℝ) * Real.exp (-β * ((n : ℝ) * (ε - ε_x))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ n * Real.exp (-β * ((n : ℝ) * (ε - ε_x))) :=
          mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ) * (Real.log 2 - β * (ε - ε_x))) := by
          rw [hpow_exp, ← Real.exp_add]
          congr 1
          ring

/-- Asymptotic vanishing of the free-energy bottleneck ratio around low-energy states along any
expanding code family with diverging block length whenever `β > log 2 / (ε - ε_x)`. -/
theorem tendsto_gibbs_bottleneck_around_lowEnergy_state {F : CodeFamily}
    {δ γ β ε_x ε η : ℝ} (x : ∀ k, Fin (F.blockLen k) → ZMod 2)
    (hF_len : Tendsto F.blockLen atTop atTop)
    (hF_exp : ∀ k, (F.matrix k).IsCodeExpanding δ γ)
    (hεx : ε_x < ε) (hη : η ≤ δ - 2 * ε / γ)
    (hβ : Real.log 2 / (ε - ε_x) < β)
    (hx : ∀ k, (syndromeEnergy (F.matrix k) (x k) : ℝ) ≤ ε_x * (F.blockLen k : ℝ)) :
    Tendsto (fun k ↦
      gibbsSetProb (F.matrix k) β (hammingBoundary η (lowEnergyBall (x k) (2 * ε / γ))) /
        gibbsSetProb (F.matrix k) β (lowEnergyBall (x k) (2 * ε / γ)))
      atTop (nhds 0) := by
  have hdiff_pos : 0 < ε - ε_x := sub_pos.mpr hεx
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ_pos : 0 < β := lt_trans (div_pos hlog2_pos hdiff_pos) hβ
  have hneg : Real.log 2 - β * (ε - ε_x) < 0 := by
    have hmul : Real.log 2 < β * (ε - ε_x) := (div_lt_iff₀ hdiff_pos).mp hβ
    linarith
  have hlen_real : Tendsto (fun k ↦ (F.blockLen k : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hF_len
  have hexp_zero : Tendsto
      (fun k ↦ Real.exp ((F.blockLen k : ℝ) * (Real.log 2 - β * (ε - ε_x)))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (hlen_real.atTop_mul_const_of_neg hneg)
  refine squeeze_zero' (Eventually.of_forall fun k ↦ div_nonneg
    (gibbsSetProb_nonneg ..) (gibbsSetProb_nonneg ..)) ?_ hexp_zero
  filter_upwards [hF_len.eventually_ge_atTop 1] with k hk
  exact gibbs_bottleneck_around_lowEnergy_state (hF_exp k) hβ_pos.le hεx hη (hx k) hk

end FreeEnergyBottleneck

/-! ### 4. Cluster Diameter Bound and Boundary Isolation -/

section ClusterDiameter

variable {m n : ℕ}

/-- **Cluster diameter bound**: for a `(δ, γ)`-expanding parity-check matrix `H`, `0 ≤ ε`, and
step parameter `ξ ≤ δ - 2 * ε / γ`, any two configurations `ξ`-connected inside `lowEnergySet H ε`
have Hamming distance at most `(2 * ε / γ) * n`. -/
theorem cluster_diameter_le {H : Matrix (Fin m) (Fin n) (ZMod 2)} {δ γ ε ξ : ℝ}
    {x y : Fin n → ZMod 2} (h : H.IsCodeExpanding δ γ) (hε0 : 0 ≤ ε)
    (hξ : ξ ≤ δ - 2 * ε / γ) (hconn : XiConnected (lowEnergySet H ε) ξ x y) :
    (hammingDist x y : ℝ) ≤ (2 * ε / γ) * (n : ℝ) := by
  by_contra hgt
  push Not at hgt
  have hγ : 0 < γ := h.pos_gamma
  have hx_mem : x ∈ lowEnergySet H ε := hconn.left_mem
  obtain ⟨v, hv, hhead, hlast⟩ := hconn
  obtain ⟨_, hvΩ, hchain⟩ := (isXiStepPath_iff (lowEnergySet H ε) ξ v).mp hv
  have hPx : (hammingDist x x : ℝ) ≤ (2 * ε / γ) * (n : ℝ) := by
    rw [hammingDist_self, Nat.cast_zero]
    positivity
  have hPy : ¬ (hammingDist x y : ℝ) ≤ (2 * ε / γ) * (n : ℝ) := not_le.mpr hgt
  obtain ⟨u, _, w, hw, hPu, hPw, huw⟩ :=
    exists_adjacent_crossing_of_isChain (P := fun z ↦ (hammingDist x z : ℝ) ≤ (2 * ε / γ) * (n : ℝ))
      hchain hhead hlast hPx hPy
  push Not at hPw
  have htri : (hammingDist x w : ℝ) ≤ (hammingDist x u : ℝ) + (hammingDist u w : ℝ) := by
    exact_mod_cast hammingDist_triangle x u w
  have hdw_le : (hammingDist x w : ℝ) ≤ δ * (n : ℝ) := by
    have hsum_le : (2 * ε / γ + ξ) * (n : ℝ) ≤ δ * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    linarith
  have hbar := energy_barrier_lower_bound h hdw_le
  have hxE : (syndromeEnergy H x : ℝ) ≤ ε * (n : ℝ) := by
    rw [syndromeEnergy_def]
    exact (mem_lowEnergySet_iff H ε x).mp hx_mem
  have hwE : (syndromeEnergy H w : ℝ) ≤ ε * (n : ℝ) := by
    rw [syndromeEnergy_def]
    exact (mem_lowEnergySet_iff H ε w).mp (hvΩ w hw)
  have hγd : 2 * ε * (n : ℝ) < γ * (hammingDist x w : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hPw hγ
    have hsimp : γ * ((2 * ε / γ) * (n : ℝ)) = 2 * ε * (n : ℝ) := by
      field_simp [hγ.ne']
    linarith
  linarith

/-- Every `ξ`-cluster of `lowEnergySet H ε` has cardinality bounded above by the binary Hamming
ball volume `TauCeti.hammingBallVolume 2 n ⌊(2 * ε / γ) * n⌋₊`. -/
theorem card_cluster_le_hammingBallVolume {H : Matrix (Fin m) (Fin n) (ZMod 2)} {δ γ ε ξ : ℝ}
    {C : Finset (Fin n → ZMod 2)} (h : H.IsCodeExpanding δ γ) (hε0 : 0 ≤ ε)
    (hξ : ξ ≤ δ - 2 * ε / γ) (hC : C ∈ clusterPartition (lowEnergySet H ε) ξ) :
    #C ≤ TauCeti.hammingBallVolume 2 n ⌊(2 * ε / γ) * (n : ℝ)⌋₊ := by
  obtain ⟨x, hx⟩ := clusterPartition_nonempty_mem hC
  have hγ : 0 < γ := h.pos_gamma
  have hsub : C ⊆ TauCeti.hammingBall x ⌊(2 * ε / γ) * (n : ℝ)⌋₊ := by
    intro y hy
    rw [TauCeti.mem_hammingBall]
    have hd := cluster_diameter_le h hε0 hξ (xiConnected_of_mem_cluster hC hx hy)
    exact (Nat.le_floor_iff (by positivity)).mpr hd
  calc
    #C ≤ #(TauCeti.hammingBall x ⌊(2 * ε / γ) * (n : ℝ)⌋₊) := Finset.card_le_card hsub
    _ = TauCeti.hammingBallVolume 2 n ⌊(2 * ε / γ) * (n : ℝ)⌋₊ := by
          rw [TauCeti.card_hammingBall, ZMod.card, Fintype.card_fin]

/-- Every configuration in the outer `η`-boundary of a `ξ`-cluster `C` of `lowEnergySet H ε`
with `η < ξ` lies outside `lowEnergySet H ε`. -/
theorem hammingBoundary_cluster_subset_compl_lowEnergySet
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} {ε ξ η : ℝ} {C : Finset (Fin n → ZMod 2)}
    (hC : C ∈ clusterPartition (lowEnergySet H ε) ξ) (hηξ : η < ξ) :
    hammingBoundary η C ⊆ (lowEnergySet H ε)ᶜ := by
  intro x hx
  rw [Finset.mem_compl]
  intro hx_low
  obtain ⟨hx_notC, y, hyC, hxy⟩ := (mem_hammingBoundary_iff η C x).mp hx
  have hne : x ≠ y := fun hEq ↦ hx_notC (hEq ▸ hyC)
  have hdist_pos : 0 < hammingDist x y :=
    Nat.pos_of_ne_zero (mt hammingDist_eq_zero.mp hne)
  have hn_pos : 0 < n := by
    have hle : hammingDist x y ≤ n := by
      simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := x) (y := y)
    omega
  have hxy_lt : (hammingDist y x : ℝ) < ξ * (n : ℝ) := by
    rw [hammingDist_comm]
    exact hxy.trans_lt (mul_lt_mul_of_pos_right hηξ (Nat.cast_pos.mpr hn_pos))
  have hy_low : y ∈ lowEnergySet H ε := clusterPartition_subset_mem hC hyC
  have hyx : XiConnected (lowEnergySet H ε) ξ y x :=
    xiConnected_of_hammingDist_lt hy_low hx_low hxy_lt
  obtain ⟨a, _, rfl⟩ := (mem_clusterPartition_iff (lowEnergySet H ε) ξ C).mp hC
  have hay : XiConnected (lowEnergySet H ε) ξ a y :=
    (mem_xiCluster_iff (lowEnergySet H ε) ξ a y).mp hyC
  exact hx_notC ((mem_xiCluster_iff (lowEnergySet H ε) ξ a x).mpr (xiConnected_trans hay hyx))

/-- Every configuration in the outer `η`-boundary of a `ξ`-cluster of `lowEnergySet H ε`
with `η < ξ` has syndrome energy strictly greater than `ε * n`. -/
theorem lt_syndromeEnergy_of_mem_hammingBoundary_cluster
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} {ε ξ η : ℝ} {C : Finset (Fin n → ZMod 2)}
    {x : Fin n → ZMod 2} (hC : C ∈ clusterPartition (lowEnergySet H ε) ξ) (hηξ : η < ξ)
    (hx : x ∈ hammingBoundary η C) :
    ε * (n : ℝ) < (syndromeEnergy H x : ℝ) := by
  have hx_not : x ∉ lowEnergySet H ε :=
    Finset.mem_compl.mp (hammingBoundary_cluster_subset_compl_lowEnergySet hC hηξ hx)
  rw [syndromeEnergy_def]
  exact not_le.mp ((mem_lowEnergySet_iff H ε x).not.mp hx_not)

end ClusterDiameter

/-! ### 5. Exact Low-Energy Cardinality and Zero-Energy Entropy -/

section ExactCardinalityAndZeroEnergy

variable {m n : ℕ}

/-- Exact cardinality of `lowEnergySet H ε` for a full-rank `m × n` parity-check matrix `H` and
`0 ≤ ε`: every syndrome of weight `≤ ⌊ε * n⌋₊` has fiber size `2 ^ (n - m)`. -/
theorem IsFullRank.card_lowEnergySet_eq {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (h : IsFullRank H) {ε : ℝ} (hε : 0 ≤ ε) :
    #(lowEnergySet H ε) = 2 ^ (n - m) * TauCeti.hammingBallVolume 2 m ⌊ε * (n : ℝ)⌋₊ := by
  classical
  have hεn : 0 ≤ ε * (n : ℝ) := mul_nonneg hε (Nat.cast_nonneg n)
  let B : Finset (Fin m → ZMod 2) := TauCeti.hammingBall (0 : Fin m → ZMod 2) ⌊ε * (n : ℝ)⌋₊
  have hmaps : ∀ x ∈ lowEnergySet H ε, H *ᵥ x ∈ B := by
    intro x hx
    rw [TauCeti.mem_hammingBall, hammingDist_zero_left]
    exact (Nat.le_floor_iff hεn).mpr ((mem_lowEnergySet_iff H ε x).mp hx)
  have hfib : #(lowEnergySet H ε) =
      ∑ s ∈ B, #((lowEnergySet H ε).filter fun x ↦ H *ᵥ x = s) :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hterm : ∀ s ∈ B,
      #((lowEnergySet H ε).filter fun x ↦ H *ᵥ x = s) = 2 ^ (n - m) := by
    intro s hs
    have hs_le : (hammingNorm s : ℝ) ≤ ε * (n : ℝ) := by
      have hs_nat : hammingNorm s ≤ ⌊ε * (n : ℝ)⌋₊ := by
        simpa [B, TauCeti.mem_hammingBall, hammingDist_zero_left] using hs
      exact (Nat.le_floor_iff hεn).mp hs_nat
    have heq : (lowEnergySet H ε).filter (fun x ↦ H *ᵥ x = s) =
        Finset.univ.filter fun x : Fin n → ZMod 2 ↦ H *ᵥ x = s := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_lowEnergySet_iff,
        and_iff_right_iff_imp]
      intro hxs
      rwa [hxs]
    rw [heq, h.card_fiber_eq s]
  rw [hfib, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  dsimp [B]
  rw [TauCeti.card_hammingBall, ZMod.card, Fintype.card_fin]

/-- At zero energy cutoff `ε = 0`, every `ξ`-cluster of a `(δ, γ)`-expanding parity-check matrix
with `ξ ≤ δ` is a singleton, so the landscape configurational entropy density equals
`groundStateEntropyDensity H`. -/
theorem landscapeConfigEntropyDensity_zero_eq_groundStateEntropyDensity
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} {δ γ ξ : ℝ}
    (h : H.IsCodeExpanding δ γ) (hξ : ξ ≤ δ) :
    landscapeConfigEntropyDensity H 0 ξ = groundStateEntropyDensity H := by
  have hsingleton : ∀ x ∈ lowEnergySet H 0, xiCluster (lowEnergySet H 0) ξ x = {x} := by
    intro x hx
    ext y
    rw [mem_xiCluster_iff, Finset.mem_singleton]
    constructor
    · intro hconn
      have hd := cluster_diameter_le h le_rfl (by simpa using hξ) hconn
      have hd0 : hammingDist x y = 0 := by
        have hle0 : (hammingDist x y : ℝ) ≤ 0 := by simpa using hd
        exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle0)
      exact (hammingDist_eq_zero.mp hd0).symm
    · rintro rfl
      exact xiConnected_refl hx
  have hpart : clusterPartition (lowEnergySet H 0) ξ = (lowEnergySet H 0).image singleton := by
    ext C
    simp only [mem_clusterPartition_iff, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hsingleton x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hsingleton x hx⟩
  have hcard_part : #(clusterPartition (lowEnergySet H 0) ξ) = #(lowEnergySet H 0) := by
    rw [hpart, Finset.card_image_of_injective _ Finset.singleton_injective]
  have hcard_zero : #(lowEnergySet H 0) = 2 ^ Module.finrank (ZMod 2) H.checkedBy := by
    classical
    have hcoe : #(lowEnergySet H 0) = Fintype.card H.checkedBy := by
      have hset := lowEnergySet_zero_eq_checkedBy H
      rw [Fintype.card_subtype]
      have heq : lowEnergySet H 0 =
          Finset.univ.filter fun x : Fin n → ZMod 2 ↦ x ∈ H.checkedBy := by
        ext x
        have hx := Set.ext_iff.mp hset x
        simp only [SetLike.mem_coe] at hx
        simp [hx]
      rw [heq]
    rw [hcoe, Module.card_eq_pow_finrank (K := ZMod 2) (V := H.checkedBy), ZMod.card]
  set k := Module.finrank (ZMod 2) H.checkedBy
  have hterm : ∀ C ∈ clusterPartition (lowEnergySet H 0) ξ,
      shannonTerm (landscapeClusterWeight H 0 C) = (k : ℝ) / (2 : ℝ) ^ k := by
    intro C hC
    rw [hpart, Finset.mem_image] at hC
    obtain ⟨x, _, rfl⟩ := hC
    rw [landscapeClusterWeight_def, Finset.card_singleton, Nat.cast_one, hcard_zero, Nat.cast_pow,
      Nat.cast_ofNat]
    have hp : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
    rw [shannonTerm_of_pos hp, one_div, Real.logb_inv, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
    ring
  rw [landscapeConfigEntropyDensity_def, landscapeConfigEntropy_def, groundStateEntropyDensity_def]
  congr 1
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard_part, hcard_zero,
    Nat.cast_pow, Nat.cast_ofNat]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2k]
  rfl

/-- At zero energy cutoff `ε = 0`, for a full-rank `(δ, γ)`-expanding parity-check matrix with
`ξ ≤ δ` and `0 < n`, the landscape configurational entropy density equals `codeRate m n`. -/
theorem landscapeConfigEntropyDensity_zero_eq_codeRate
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} {δ γ ξ : ℝ}
    (hfr : IsFullRank H) (h : H.IsCodeExpanding δ γ) (hξ : ξ ≤ δ) (hn : 0 < n) :
    landscapeConfigEntropyDensity H 0 ξ = codeRate m n :=
  (landscapeConfigEntropyDensity_zero_eq_groundStateEntropyDensity h hξ).trans
    (hfr.groundStateEntropyDensity_eq_codeRate hn)

end ExactCardinalityAndZeroEnergy

/-! ### 6. Entropy Lower Bounds, Check Density, and Landscape Shattering -/

section LandscapeComplexity

variable {m n : ℕ}

/-- Quantitative non-asymptotic lower bound on the landscape configurational min-entropy density
for a full-rank `(δ, γ)`-expanding parity-check matrix. -/
theorem landscape_minEntropy_lower_bound {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {δ γ ε ξ : ℝ} (hfr : IsFullRank H) (hexp : H.IsCodeExpanding δ γ)
    (hm : 0 < m) (hn : 0 < n) (hε0 : 0 ≤ ε) (h2εγ : 2 * ε / γ ≤ 1 / 2)
    (hεm : ε * (n : ℝ) ≤ (m : ℝ)) (hξ : ξ ≤ δ - 2 * ε / γ) :
    codeRate m n +
        (1 - codeRate m n) * Real.qaryEntropyBase 2 ((⌊ε * (n : ℝ)⌋₊ : ℝ) / (m : ℝ)) -
        Real.qaryEntropyBase 2 (2 * ε / γ) - Real.logb 2 ((m : ℝ) + 1) / (n : ℝ) ≤
      landscapeConfigMinEntropyDensity H ε ξ := by
  have hγ : 0 < γ := hexp.pos_gamma
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  set p : ℝ := (⌊ε * (n : ℝ)⌋₊ : ℝ) / (m : ℝ)
  set A : ℝ := (2 : ℝ) ^ (n - m) *
    ((2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 p) / ((m : ℝ) + 1))
  set B : ℝ := (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 (2 * ε / γ))
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hΩ_lb : A ≤ (#(lowEnergySet H ε) : ℝ) := by
    rw [hfr.card_lowEnergySet_eq hε0, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hV_lb := TauCeti.rpow_qaryEntropyBase_div_le_hammingBallVolume
      (q := 2) (n := m) (r := ⌊ε * (n : ℝ)⌋₊) (by decide) hm (Nat.floor_le_of_le hεm)
    simpa [A, p] using mul_le_mul_of_nonneg_left hV_lb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n - m))
  have hmax_le : landscapeMaxClusterWeight H ε ξ ≤ B / A := by
    refine landscapeMaxClusterWeight_le H hε0 ξ (B / A) fun C hC ↦ ?_
    rw [landscapeClusterWeight_def]
    have hC_ub : (#C : ℝ) ≤ B := by
      have hC_nat : (#C : ℝ) ≤ (TauCeti.hammingBallVolume 2 n ⌊(2 * ε / γ) * (n : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast card_cluster_le_hammingBallVolume hexp hε0 hξ hC
      have hV_ub := TauCeti.hammingBallVolume_floor_le_rpow_qaryEntropyBase
        (q := 2) (n := n) (ρ := 2 * ε / γ) (by decide) hn ⟨by positivity, by norm_num; exact h2εγ⟩
      exact hC_nat.trans (by simpa [B] using hV_ub)
    exact div_le_div₀ hB_pos.le hC_ub hA_pos hΩ_lb
  have hmax_pos : 0 < landscapeMaxClusterWeight H ε ξ := landscapeMaxClusterWeight_pos H hε0 ξ
  have hinv_le : A / B ≤ 1 / landscapeMaxClusterWeight H ε ξ := by
    rw [le_div_iff₀ hmax_pos, div_mul_eq_mul_div, div_le_one hB_pos]
    exact (le_div_iff₀ hA_pos).mp hmax_le |> fun h' ↦ by linarith
  have hlog : Real.logb 2 (A / B) ≤ landscapeConfigMinEntropy H ε ξ := by
    rw [landscapeConfigMinEntropy_def]
    exact Real.logb_le_logb_of_le h2gt1 (div_pos hA_pos hB_pos) hinv_le
  have hlog_eq : Real.logb 2 (A / B) =
      ((n : ℝ) - (m : ℝ)) + (m : ℝ) * Real.qaryEntropyBase 2 p -
        (n : ℝ) * Real.qaryEntropyBase 2 (2 * ε / γ) - Real.logb 2 ((m : ℝ) + 1) := by
    have hA_eq : Real.logb 2 A =
        ((n - m : ℕ) : ℝ) + (m : ℝ) * Real.qaryEntropyBase 2 p - Real.logb 2 ((m : ℝ) + 1) := by
      dsimp [A]
      rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_div (by positivity) (by positivity),
        Real.logb_pow, Real.logb_self_eq_one h2gt1, mul_one,
        Real.logb_rpow (by norm_num) (by norm_num)]
      ring
    have hB_eq : Real.logb 2 B = (n : ℝ) * Real.qaryEntropyBase 2 (2 * ε / γ) := by
      dsimp [B]
      exact Real.logb_rpow (by norm_num) (by norm_num)
    rw [Real.logb_div hA_pos.ne' hB_pos.ne', hA_eq, hB_eq, Nat.cast_sub hfr.le_card]
    ring
  rw [landscapeConfigMinEntropyDensity_def]
  have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
  rw [hlog_eq] at hdiv
  refine (le_of_eq ?_).trans hdiv
  rw [codeRate_def]
  field_simp [hn_pos.ne']
  ring

/-- Quantitative non-asymptotic lower bound on the landscape configurational Shannon entropy
density for a full-rank `(δ, γ)`-expanding parity-check matrix. -/
theorem landscape_entropy_lower_bound {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {δ γ ε ξ : ℝ} (hfr : IsFullRank H) (hexp : H.IsCodeExpanding δ γ)
    (hm : 0 < m) (hn : 0 < n) (hε0 : 0 ≤ ε) (h2εγ : 2 * ε / γ ≤ 1 / 2)
    (hεm : ε * (n : ℝ) ≤ (m : ℝ)) (hξ : ξ ≤ δ - 2 * ε / γ) :
    codeRate m n +
        (1 - codeRate m n) * Real.qaryEntropyBase 2 ((⌊ε * (n : ℝ)⌋₊ : ℝ) / (m : ℝ)) -
        Real.qaryEntropyBase 2 (2 * ε / γ) - Real.logb 2 ((m : ℝ) + 1) / (n : ℝ) ≤
      landscapeConfigEntropyDensity H ε ξ :=
  (landscape_minEntropy_lower_bound hfr hexp hm hn hε0 h2εγ hεm hξ).trans
    (landscapeConfigMinEntropyDensity_le_landscapeConfigEntropyDensity H hε0 ξ)

private theorem mul_logb_inv_le_qaryEntropyBase_two {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    p * Real.logb 2 (1 / p) ≤ Real.qaryEntropyBase 2 p := by
  rw [Real.qaryEntropyBase_eq_logb, Nat.cast_ofNat]
  have h1 : Real.logb 2 ((2 : ℝ) - 1) = 0 := by norm_num
  have h2 : Real.logb 2 (1 - p) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (sub_nonneg.mpr hp1) (by linarith)
  have h3 : 0 ≤ -(1 - p) * Real.logb 2 (1 - p) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) h2
  rw [h1, mul_zero, zero_sub, one_div, Real.logb_inv]
  linarith

private theorem qaryEntropyBase_two_le_mul_logb_exp_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Real.qaryEntropyBase 2 q ≤ q * Real.logb 2 (Real.exp 1 / q) := by
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_inv : Real.log (1 - q)⁻¹ ≤ (1 - q)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1mq)
  have hmul : (1 - q) * Real.log (1 - q)⁻¹ ≤ (1 - q) * ((1 - q)⁻¹ - 1) :=
    mul_le_mul_of_nonneg_left hlog_inv h1mq.le
  have hlin : -(1 - q) * Real.log (1 - q) ≤ q := by
    rw [Real.log_inv] at hmul
    have hrhs : (1 - q) * ((1 - q)⁻¹ - 1) = q := by
      field_simp [h1mq.ne']
      ring
    linarith
  have hdiv : -(1 - q) * Real.logb 2 (1 - q) ≤ q / Real.log 2 := by
    rw [Real.logb, show -(1 - q) * (Real.log (1 - q) / Real.log 2) =
      (-(1 - q) * Real.log (1 - q)) / Real.log 2 by ring]
    exact div_le_div_of_nonneg_right hlin hlog2.le
  rw [Real.qaryEntropyBase_eq_logb, Nat.cast_ofNat]
  have hlogb_exp : Real.logb 2 (Real.exp 1 / q) = 1 / Real.log 2 - Real.logb 2 q := by
    rw [Real.logb_div (Real.exp_pos 1).ne' hq0.ne', Real.logb, Real.log_exp]
  have h1 : Real.logb 2 ((2 : ℝ) - 1) = 0 := by norm_num
  rw [h1, mul_zero, zero_sub, hlogb_exp]
  linarith [show q * (1 / Real.log 2 - Real.logb 2 q) =
    q / Real.log 2 - q * Real.logb 2 q by ring]

private theorem qaryEntropyBase_scaled_excess {γ s_min α : ℝ}
    (hγ : 0 < γ) (hs_min : 0 < s_min) (hα : 2 / γ < α) (hα1 : α ≤ 1) :
    ∃ ε₀ > 0, ε₀ ≤ s_min / 2 ∧ ε₀ ≤ γ / 4 ∧
      ∀ ε, 0 < ε → ε < ε₀ → ∀ s, s_min ≤ s →
        ε ≤ s * Real.qaryEntropyBase 2 (α * ε / s) - Real.qaryEntropyBase 2 (2 * ε / γ) := by
  have hα0 : 0 < α := lt_trans (div_pos (by norm_num) hγ) hα
  have hgap : 0 < α - 2 / γ := sub_pos.mpr hα
  set C : ℝ := (1 - α * Real.logb 2 (s_min / α) +
    (2 / γ) * Real.logb 2 (Real.exp 1 * γ / 2)) / (α - 2 / γ)
  set ε₀ : ℝ := min (s_min / 2) (min (γ / 4) (1 / (2 : ℝ) ^ (max C 0 + 1)))
  have hε₀_pos : 0 < ε₀ := by
    refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨ε₀, hε₀_pos, min_le_left .., (min_le_right ..).trans (min_le_left ..), ?_⟩
  intro ε hε0 hεlt s hs
  have hs_pos : 0 < s := lt_of_lt_of_le hs_min hs
  have hε_s : ε < s_min / 2 := lt_of_lt_of_le hεlt (min_le_left ..)
  have hε_γ : ε < γ / 4 := lt_of_lt_of_le hεlt ((min_le_right ..).trans (min_le_left ..))
  have hε_pow : ε < 1 / (2 : ℝ) ^ (max C 0 + 1) :=
    lt_of_lt_of_le hεlt ((min_le_right ..).trans (min_le_right ..))
  have hp_pos : 0 < α * ε / s := by positivity
  have hp_le1 : α * ε / s ≤ 1 := by
    rw [div_le_one hs_pos]
    nlinarith
  have hq_pos : 0 < 2 * ε / γ := by positivity
  have hq_lt1 : 2 * ε / γ < 1 := by
    rw [div_lt_one hγ]
    linarith
  have hlb := mul_logb_inv_le_qaryEntropyBase_two hp_pos hp_le1
  have hub := qaryEntropyBase_two_le_mul_logb_exp_div hq_pos hq_lt1
  have hlog_lb : Real.logb 2 (s_min / α) + Real.logb 2 (1 / ε) ≤
      Real.logb 2 (1 / (α * ε / s)) := by
    have hle_arg : (s_min / α) * (1 / ε) ≤ 1 / (α * ε / s) := by
      have h1 : 1 / (α * ε / s) = (s / α) * (1 / ε) := by
        field_simp [hα0.ne', hε0.ne', hs_pos.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs hα0.le) (by positivity)
    rw [← Real.logb_mul (by positivity) (by positivity)]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hle_arg
  have hlog_ub : Real.logb 2 (Real.exp 1 / (2 * ε / γ)) =
      Real.logb 2 (Real.exp 1 * γ / 2) + Real.logb 2 (1 / ε) := by
    have heq : Real.exp 1 / (2 * ε / γ) = (Real.exp 1 * γ / 2) * (1 / ε) := by
      field_simp [hγ.ne', hε0.ne']
    rw [heq, Real.logb_mul (by positivity) (by positivity)]
  have hpow_lt : (2 : ℝ) ^ (max C 0 + 1) < 1 / ε := by
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (max C 0 + 1))).mp hε_pow
    rw [lt_div_iff₀ hε0]
    linarith
  have hlog_gt : C < Real.logb 2 (1 / ε) := by
    have h1 : max C 0 + 1 < Real.logb 2 (1 / ε) := by
      have hlt := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hpow_lt
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlt
    linarith [le_max_left C 0]
  have hcoeff : 1 < (α - 2 / γ) * Real.logb 2 (1 / ε) +
      α * Real.logb 2 (s_min / α) - (2 / γ) * Real.logb 2 (Real.exp 1 * γ / 2) := by
    have hmul := mul_lt_mul_of_pos_left hlog_gt hgap
    have hC_eq : (α - 2 / γ) * C =
        1 - α * Real.logb 2 (s_min / α) + (2 / γ) * Real.logb 2 (Real.exp 1 * γ / 2) := by
      dsimp [C]
      exact mul_div_cancel₀ _ hgap.ne'
    linarith
  have hterm1 : α * ε * (Real.logb 2 (s_min / α) + Real.logb 2 (1 / ε)) ≤
      s * Real.qaryEntropyBase 2 (α * ε / s) := by
    calc
      α * ε * (Real.logb 2 (s_min / α) + Real.logb 2 (1 / ε))
          ≤ α * ε * Real.logb 2 (1 / (α * ε / s)) :=
            mul_le_mul_of_nonneg_left hlog_lb (by positivity)
      _ = s * ((α * ε / s) * Real.logb 2 (1 / (α * ε / s))) := by
            field_simp [hs_pos.ne']
      _ ≤ s * Real.qaryEntropyBase 2 (α * ε / s) :=
            mul_le_mul_of_nonneg_left hlb hs_pos.le
  have hterm2 : Real.qaryEntropyBase 2 (2 * ε / γ) ≤
      (2 / γ) * ε * (Real.logb 2 (Real.exp 1 * γ / 2) + Real.logb 2 (1 / ε)) := by
    calc
      Real.qaryEntropyBase 2 (2 * ε / γ)
          ≤ (2 * ε / γ) * Real.logb 2 (Real.exp 1 / (2 * ε / γ)) := hub
      _ = (2 / γ) * ε * (Real.logb 2 (Real.exp 1 * γ / 2) + Real.logb 2 (1 / ε)) := by
            rw [hlog_ub]
            ring
  nlinarith

/-- For any expansion factor `γ > 2` and positive lower density `s_min > 0`, there exists
`ε_star > 0` such that `s * H₂(ε / s) - H₂(2 * ε / γ) ≥ ε > 0` for all `0 < ε < ε_star`
and all `s ≥ s_min`. -/
theorem binEntropy_excess_pos {γ s_min : ℝ} (hγ : 2 < γ) (hs_min : 0 < s_min) :
    ∃ ε_star > 0, ∀ ε, 0 < ε → ε < ε_star → ∀ s, s_min ≤ s →
      ε ≤ s * Real.qaryEntropyBase 2 (ε / s) - Real.qaryEntropyBase 2 (2 * ε / γ) := by
  have hγ_pos : 0 < γ := by linarith
  have h2γ : 2 / γ < 1 := (div_lt_one hγ_pos).mpr hγ
  obtain ⟨ε₀, hε₀, _, _, hbound⟩ := qaryEntropyBase_scaled_excess hγ_pos hs_min h2γ le_rfl
  exact ⟨ε₀, hε₀, fun ε hε0 hεlt s hs ↦ by simpa using hbound ε hε0 hεlt s hs⟩

/-- Check-density lower bound for full-rank code-expanding matrices with `1 < γ` and
`2 / δ ≤ n`: necessarily `δ < 1` and `γ * δ / 2 ≤ m / n`. -/
theorem IsCodeExpanding.checkDensity_ge {H : Matrix (Fin m) (Fin n) (ZMod 2)} {δ γ : ℝ}
    (hfr : IsFullRank H) (hexp : H.IsCodeExpanding δ γ) (hγ : 1 < γ)
    (hn : 2 / δ ≤ (n : ℝ)) :
    δ < 1 ∧ γ * δ / 2 ≤ (m : ℝ) / (n : ℝ) := by
  have hδ : 0 < δ := hexp.pos_delta
  have hγ0 : 0 < γ := hexp.pos_gamma
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) hδ) hn
  have hδ_lt_one : δ < 1 := by
    by_contra hge
    push Not at hge
    let ones : Fin n → ZMod 2 := fun _ ↦ 1
    have hnorm_ones : hammingNorm ones = n := by
      simp [ones, hammingNorm]
    have hle : (hammingNorm ones : ℝ) ≤ δ * (Fintype.card (Fin n) : ℝ) := by
      rw [hnorm_ones, Fintype.card_fin]
      nlinarith
    have hbd := hexp.bound hle
    rw [hnorm_ones] at hbd
    have hsyn_le : (hammingNorm (H *ᵥ ones) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast
        (by simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := H *ᵥ ones))
    have hmn : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hfr.le_card
    nlinarith
  refine ⟨hδ_lt_one, ?_⟩
  set k : ℕ := ⌊δ * (n : ℝ)⌋₊
  have hk_le_real : (k : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by positivity)
  have hk_lt_n : k < n := by
    have : (k : ℝ) < (n : ℝ) := lt_of_le_of_lt hk_le_real (by nlinarith)
    exact_mod_cast this
  let x : Fin n → ZMod 2 := fun i ↦ if i.val < k then 1 else 0
  have hnorm_x : hammingNorm x = k := by
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) =
        Finset.univ.filter fun i : Fin n ↦ i.val < k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
      split_ifs with hi <;> simp [hi]
    change #(Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) = k
    rw [hfilt]
    have hbij : #(Finset.univ.filter fun i : Fin n ↦ i.val < k) = #(Finset.range k) := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ heq
        exact Fin.ext heq
      · intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        exact ⟨⟨j, hjk.trans hk_lt_n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hbd := hexp.bound (x := x) (by rw [hnorm_x, Fintype.card_fin]; exact hk_le_real)
  rw [hnorm_x] at hbd
  have hsyn_le : (hammingNorm (H *ᵥ x) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast
      (by simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := H *ᵥ x))
  have h2le : 2 ≤ δ * (n : ℝ) := by linarith [(div_le_iff₀ hδ).mp hn]
  have hk_ge : δ * (n : ℝ) / 2 ≤ (k : ℝ) := by
    linarith [Nat.lt_floor_add_one (δ * (n : ℝ))]
  rw [le_div_iff₀ hn_pos]
  nlinarith

private theorem logb_add_one_div_le {ε : ℝ} {n : ℕ} (hε : 0 < ε) (hn1 : 1 ≤ n)
    (hn_big : 32 / (ε * Real.log 2) ^ 2 ≤ (n : ℝ)) :
    Real.logb 2 ((n : ℝ) + 1) / (n : ℝ) ≤ ε / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq_pos : 0 < (ε * Real.log 2) ^ 2 := by positivity
  have h32 : 32 ≤ (ε * Real.log 2) ^ 2 * (n : ℝ) := by
    linarith [(div_le_iff₀ hsq_pos).mp hn_big]
  have hlog_sqrt : Real.log ((n : ℝ) + 1) ≤ 2 * Real.sqrt (2 * (n : ℝ)) := by
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have h1 : Real.log ((n : ℝ) + 1) = 2 * Real.log (Real.sqrt ((n : ℝ) + 1)) := by
      rw [Real.log_sqrt (by positivity)]
      ring
    have h2 : Real.log (Real.sqrt ((n : ℝ) + 1)) ≤ Real.sqrt ((n : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    have h3 : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (2 * (n : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  have hsqrt_le : 2 * Real.sqrt (2 * (n : ℝ)) ≤ (ε / 2) * Real.log 2 * (n : ℝ) := by
    have hsq : (2 * Real.sqrt (2 * (n : ℝ))) ^ 2 ≤ ((ε / 2) * Real.log 2 * (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hle
  rw [Real.logb, div_div, div_le_iff₀ (mul_pos hlog2 hn_pos)]
  linarith

/-- **Complexity of the Energy Landscape** (`thm:energy_landscape_shattering`): for every `δ > 0`
and `γ > 2`, there exists `ε_star ∈ (0, δ * γ / 2)` such that for every `0 < ε < ε_star`, there
exist uniform constants `c₁ > 0`, `c₂ > 0`, and `N₀ : ℕ` so that every full-rank
`(δ, γ)`-expanding parity-check matrix `H : Matrix (Fin m) (Fin n) (ZMod 2)` with `N₀ ≤ n` and
every step parameter `ξ ≤ δ - 2 * ε / γ` (in particular `0 < ξ < (δ - 2 * ε / γ) / 2`) exhibits
shattering (`c₁ ≤ s_conf^(min)(ε)`), incongruence (`c₂ + s_conf(0) ≤ s_conf(ε)`), and
`s_conf(0) = codeRate m n ≥ 0`. -/
theorem thm_energy_landscape_shattering {δ γ : ℝ} (hδ : 0 < δ) (hγ : 2 < γ) :
    ∃ ε_star > 0, ε_star < δ * γ / 2 ∧
      ∀ ε, 0 < ε → ε < ε_star →
        ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ,
          ∀ (m n : ℕ) (H : Matrix (Fin m) (Fin n) (ZMod 2)),
            N₀ ≤ n → IsFullRank H → H.IsCodeExpanding δ γ →
              ∀ ξ, ξ ≤ δ - 2 * ε / γ →
                c₁ ≤ landscapeConfigMinEntropyDensity H ε ξ ∧
                c₂ + landscapeConfigEntropyDensity H 0 ξ ≤
                  landscapeConfigEntropyDensity H ε ξ ∧
                landscapeConfigEntropyDensity H 0 ξ = codeRate m n ∧
                0 ≤ codeRate m n := by
  have hγ0 : 0 < γ := by linarith
  set s_min : ℝ := γ * δ / 2
  have hs_min : 0 < s_min := by positivity
  set α : ℝ := (1 + 2 / γ) / 2
  have h2γ_lt1 : 2 / γ < 1 := (div_lt_one hγ0).mpr hγ
  have hα_gt : 2 / γ < α := by dsimp [α]; linarith
  have hα_lt1 : α < 1 := by dsimp [α]; linarith
  have hα_pos : 0 < α := lt_trans (div_pos (by norm_num) hγ0) hα_gt
  obtain ⟨ε₀, hε₀_pos, hε₀_s, hε₀_γ, h_excess⟩ :=
    qaryEntropyBase_scaled_excess hγ0 hs_min hα_gt hα_lt1.le
  set ε_star : ℝ := min ε₀ (δ * γ / 4)
  have hε_star_pos : 0 < ε_star := lt_min hε₀_pos (by positivity)
  have hε_star_lt : ε_star < δ * γ / 2 :=
    lt_of_le_of_lt (min_le_right ..) (by linarith [mul_pos hδ hγ0])
  refine ⟨ε_star, hε_star_pos, hε_star_lt, fun ε hε0 hεlt ↦ ?_⟩
  have hε_lt_ε₀ : ε < ε₀ := lt_of_lt_of_le hεlt (min_le_left ..)
  have h1mα : 0 < 1 - α := sub_pos.mpr hα_lt1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set N₀ : ℕ := max 1 (max ⌈2 / δ⌉₊ (max ⌈1 / ((1 - α) * ε)⌉₊ ⌈32 / (ε * Real.log 2) ^ 2⌉₊))
  refine ⟨ε / 2, by positivity, ε / 2, by positivity, N₀, ?_⟩
  intro m n H hn hfr hexp ξ hξ
  have hn1 : 1 ≤ n := (le_max_left ..).trans hn
  have hn_pos : 0 < n := hn1
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_δ : 2 / δ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (((le_max_left ..).trans (le_max_right ..)).trans hn))
  have hn_α : 1 / ((1 - α) * ε) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)).trans hn))
  have hn_log : 32 / (ε * Real.log 2) ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)).trans hn))
  have ⟨_, hs_ge⟩ := IsCodeExpanding.checkDensity_ge hfr hexp (by linarith) hn_δ
  set s : ℝ := (m : ℝ) / (n : ℝ)
  have hs_pos : 0 < s := lt_of_lt_of_le hs_min hs_ge
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by
    have : s * (n : ℝ) = (m : ℝ) := div_mul_cancel₀ _ hn_rpos.ne'
    nlinarith [mul_pos hs_pos hn_rpos]
  have hm_pos : 0 < m := by exact_mod_cast hm_rpos
  have h2εγ : 2 * ε / γ ≤ 1 / 2 := by
    have hlt : ε < γ / 4 := lt_of_lt_of_le hε_lt_ε₀ hε₀_γ
    rw [div_le_iff₀ hγ0]
    linarith
  have hε_div_s : ε / s ≤ 1 / 2 := by
    have hlt : ε < s_min / 2 := lt_of_lt_of_le hε_lt_ε₀ hε₀_s
    have hs_min_le : s_min ≤ s := hs_ge
    rw [div_le_iff₀ hs_pos]
    nlinarith
  have hεm : ε * (n : ℝ) ≤ (m : ℝ) := by
    have h1 : ε ≤ s / 2 := by
      rwa [div_le_iff₀ hs_pos, show (1 / 2 : ℝ) * s = s / 2 by ring] at hε_div_s
    have h2 : s * (n : ℝ) = (m : ℝ) := div_mul_cancel₀ _ hn_rpos.ne'
    nlinarith
  have hfloor_ge : α * ε / s ≤ (⌊ε * (n : ℝ)⌋₊ : ℝ) / (m : ℝ) := by
    have h1 : 1 ≤ (1 - α) * ε * (n : ℝ) := by
      have := (div_le_iff₀ (mul_pos h1mα hε0)).mp hn_α
      linarith
    have hfl : α * ε * (n : ℝ) ≤ (⌊ε * (n : ℝ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (ε * (n : ℝ))]
    have heq : α * ε / s = (α * ε * (n : ℝ)) / (m : ℝ) := by
      dsimp [s]
      field_simp [hm_rpos.ne', hn_rpos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right hfl hm_rpos.le
  have hfloor_le : (⌊ε * (n : ℝ)⌋₊ : ℝ) / (m : ℝ) ≤ 1 / 2 := by
    have hfl : (⌊ε * (n : ℝ)⌋₊ : ℝ) ≤ ε * (n : ℝ) := Nat.floor_le (by positivity)
    calc
      (⌊ε * (n : ℝ)⌋₊ : ℝ) / (m : ℝ) ≤ (ε * (n : ℝ)) / (m : ℝ) :=
        div_le_div_of_nonneg_right hfl hm_rpos.le
      _ = ε / s := by dsimp [s]; field_simp [hm_rpos.ne', hn_rpos.ne']
      _ ≤ 1 / 2 := hε_div_s
  have hH_mono : Real.qaryEntropyBase 2 (α * ε / s) ≤
      Real.qaryEntropyBase 2 ((⌊ε * (n : ℝ)⌋₊ : ℝ) / (m : ℝ)) := by
    refine (Real.qaryEntropyBase_strictMonoOn (by decide)).monotoneOn ?_ ?_ hfloor_ge
    · refine ⟨by positivity, ?_⟩
      norm_num
      exact hfloor_ge.trans hfloor_le
    · refine ⟨by positivity, ?_⟩
      norm_num
      exact hfloor_le
  have hexcess : ε ≤ s * Real.qaryEntropyBase 2 (α * ε / s) -
      Real.qaryEntropyBase 2 (2 * ε / γ) := h_excess ε hε0 hε_lt_ε₀ s hs_ge
  have hlog_err : Real.logb 2 ((m : ℝ) + 1) / (n : ℝ) ≤ ε / 2 := by
    have hmn : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hfr.le_card
      linarith
    have hle : Real.logb 2 ((m : ℝ) + 1) ≤ Real.logb 2 ((n : ℝ) + 1) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hmn
    exact (div_le_div_of_nonneg_right hle hn_rpos.le).trans
      (logb_add_one_div_le hε0 hn1 hn_log)
  have hlb := landscape_minEntropy_lower_bound hfr hexp hm_pos hn_pos hε0.le h2εγ hεm hξ
  have h1mr : 1 - codeRate m n = s := by
    rw [codeRate_def]
    dsimp [s]
    ring
  rw [h1mr] at hlb
  have hmin_ge : codeRate m n + ε / 2 ≤ landscapeConfigMinEntropyDensity H ε ξ := by
    have hmul_mono : s * Real.qaryEntropyBase 2 (α * ε / s) ≤
        s * Real.qaryEntropyBase 2 ((⌊ε * (n : ℝ)⌋₊ : ℝ) / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hH_mono hs_pos.le
    linarith
  have hξ_le_δ : ξ ≤ δ := by
    have hpos : 0 < 2 * ε / γ := by positivity
    linarith
  have hzero_eq : landscapeConfigEntropyDensity H 0 ξ = codeRate m n :=
    landscapeConfigEntropyDensity_zero_eq_codeRate hfr hexp hξ_le_δ hn_pos
  have hrate_nn : 0 ≤ codeRate m n := hfr.codeRate_nonneg
  refine ⟨by linarith, ?_, hzero_eq, hrate_nn⟩
  have hle_ent := landscapeConfigMinEntropyDensity_le_landscapeConfigEntropyDensity H hε0.le ξ
  linarith

end LandscapeComplexity

end Papers.arxiv_2507_13342
