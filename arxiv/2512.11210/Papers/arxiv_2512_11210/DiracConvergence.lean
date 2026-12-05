module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Anna L. Mazzucato, Helena J. Nussenzveig Lopes, "Pseudomeasure distributions for
   nonseparable, nonlocal mean field games", arXiv:2512.11210 (v1),
   https://arxiv.org/abs/2512.11210v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11210.Examples
public import Papers.arxiv_2512_11210.WeakStarConvergence

import all Papers.arxiv_2512_11210.Assumptions
import Papers.arxiv_2512_11210.Existence

/-!
# Dirac-Mass Weak-* Convergence and Pseudomeasure Separation

This module formalizes the Dirac-mass separation vs. weak-$\ast$ convergence example from
Section 5 and Theorem 3 of
`arXiv:2512.11210v1` (`PM-MFG-v6`) under standard Lean axioms: for shifted Dirac masses
$\mu_0^n = \delta_{1/(n+1)}$ converging weak-$\ast$ in $\mathcal{BM}(\mathbb{T}^1)$ to
$\mu_0 = \delta_0$, $\|\mu_0^n - \mu_0\|_{PM^0} = 2$ for every $n$ (so Theorem 2 gives only an
$O(1)$ bound), whereas for Example 1 with small scaled Bessel smoothing payoff $G = \delta L^1$,
the corresponding mild solutions converge uniformly in $v$ on $\mathbb{T}^1 \times [0, 1]$ and
weak-$\ast$ in $\mathcal{BM}(\mathbb{T}^1)$ in $m(\cdot, t)$ for all $t \in [0, 1]$.

## Main declarations

* `Papers.arxiv_2512_11210.dirac_weakStar_mildSolution_convergence`: concrete shifted Dirac-mass
  instantiation of Section 5 and Theorem 3.

## Source correspondence

* Section `convergenceSection`, Dirac-mass $PM^0$ separation discussion (`PM-MFG-v6.tex`,
  lines 884--894) and Theorem `Main3` (`PM-MFG-v6.tex`, lines 983--989) of `arXiv:2512.11210v1`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Real ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2512_11210

private lemma three_term_le {a b₁ b₂ c₁ c₂ q₁ q₂ ρ M W : ℝ} (hM : 0 ≤ M)
    (ha : a ≤ W) (hb : b₁ * b₂ * ρ ^ q₁ ≤ W) (hc : c₁ * c₂ * ρ ^ q₂ ≤ W) :
    2 * b₁ * b₂ * ρ ^ q₁ * M + 2 * c₁ * c₂ * ρ ^ q₂ * M + a ≤ (1 + 4 * M) * W := by
  have hbM := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)) hM
  have hcM := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)) hM
  have e1 : 2 * b₁ * b₂ * ρ ^ q₁ * M = 2 * (b₁ * b₂ * ρ ^ q₁) * M := by ring
  have e2 : 2 * c₁ * c₂ * ρ ^ q₂ * M = 2 * (c₁ * c₂ * ρ ^ q₂) * M := by ring
  have hr : 2 * W * M + 2 * W * M + W = (1 + 4 * M) * W := by ring
  linarith only [ha, hbM, hcM, e1, e2, hr]

private lemma eq_of_norm_sub_add_le_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {v₁ v₂ : E} {m₁ m₂ : F} (hle : ‖v₁ - v₂‖ + ‖m₁ - m₂‖ ≤ 0) :
    v₁ = v₂ ∧ m₁ = m₂ := by
  have hnv := norm_nonneg (v₁ - v₂); have hnm := norm_nonneg (m₁ - m₂)
  exact ⟨sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by linarith only [hle, hnm]) hnv)),
    sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by linarith only [hle, hnv]) hnm))⟩

private lemma tendsto_atTop_of_subseq {X : Type*} [MetricSpace X] {u : ℕ → X} {a : X}
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ u (ψ (φ k))) atTop (𝓝 a)) :
    Tendsto u atTop (𝓝 a) := by
  by_contra h
  rw [Metric.tendsto_atTop] at h; push Not at h
  obtain ⟨ε, hε, hfreq⟩ := h
  choose! g hg using hfreq
  let ψ : ℕ → ℕ := Nat.rec (g 0) fun _ pk ↦ g (pk + 1)
  have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hg (ψ k + 1)).1
  have hfar (k : ℕ) : ε ≤ dist (u (ψ k)) a := by
    cases k with
    | zero => exact (hg 0).2
    | succ k => exact (hg (ψ k + 1)).2
  obtain ⟨φ, _, hlim⟩ := hsub ψ hψ
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim ε hε
  exact absurd (hK K le_rfl) (not_lt.2 (hfar (φ K)))

private lemma eq_of_isMildSolution_common_m₀_of_small_velocity (d : ℕ) {T α : ℝ} (hT : 0 < T)
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    {f₁ f₂ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T)}
    {g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T)}
    {cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' : ℝ}
    (hH : HamiltonianAssumptionAt f₁ f₂ g₁ g₂
      cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂')
    (hp1 : 0 < pf₁ + pg₁) (hp2 : 0 < pf₁ + pg₁') (hp3 : 0 < pf₁' + pg₁)
    (hp4 : 0 < pf₂ + pg₂) (hp5 : 0 < pf₂ + pg₂') (hp6 : 0 < pf₂' + pg₂)
    {Ψ₁ Ψ₂ : ℝ → ℝ} (hΨ₂ : IsPayoffModulus Ψ₂) {cTildeMax M : ℝ}
    (hcMax : 0 ≤ cTildeMax) (hM : 0 < M) :
    ∃ ε > 0, ∀ (G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)) (cG cTildeG : ℝ),
      PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG → cTildeG ≤ cTildeMax →
      ∀ (m₀ : PseudomeasureSpace d 0)
        (v₁ v₂ : VecSpaceTimeWiener d T (α * T)) (m₁ m₂ : SpaceTimePseudomeasure d T α),
        IsMildSolution hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v₁ m₁ →
        IsMildSolution hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v₂ m₂ →
        ‖m₁‖ ≤ M → ‖m₂‖ ≤ M → ‖v₁‖ ≤ ε → ‖v₂‖ ≤ ε → v₁ = v₂ ∧ m₁ = m₂ := by
  rcases hH with ⟨hf₁, hg₁, hf₂, hg₂⟩
  rcases isPowerLipschitz_iff.1 hf₁ with ⟨hcf₁, _, hcf₁', _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₁ with ⟨hcg₁, _, hcg₁', _, _, _⟩
  rcases isPowerLipschitz_iff.1 hf₂ with ⟨hcf₂, hpf₂, hcf₂', _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₂ with ⟨hcg₂, hpg₂, hcg₂', _, _, _⟩
  rcases hΨ₂ with ⟨_, hΨ₂_mono, hΨ₂_nonneg⟩
  have h1a : 0 < 1 - α := sub_pos.2 hα1
  set pmin : ℝ := min (min (pf₁ + pg₁) (min (pf₁ + pg₁') (pf₁' + pg₁)))
    (min (pf₂ + pg₂) (min (pf₂ + pg₂') (pf₂' + pg₂)))
  have hpmin : 0 < pmin := lt_min (lt_min hp1 (lt_min hp2 hp3)) (lt_min hp4 (lt_min hp5 hp6))
  set KG : ℝ := Real.sqrt d * cTildeMax * Ψ₂ (2 * M)
  have hKG0 : 0 ≤ KG :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg d) hcMax) (hΨ₂_nonneg (2 * M) (by positivity))
  set K₀ : ℝ := (KG + 1) * ((2 / (1 - α)) * M * (1 + 2 * M)) + (d : ℝ) * (1 + 4 * M)
  have hK₀0 : 0 ≤ K₀ := by positivity
  set s1 := cf₁ * cg₁; set s2 := cf₁ * cg₁'; set s3 := cg₁ * cf₁'
  set s4 := cf₂ * cg₂; set s5 := cf₂ * cg₂'; set s6 := cg₂ * cf₂'
  set Csum : ℝ := s1 + s2 + s3 + s4 + s5 + s6
  have hs1 : 0 ≤ s1 := mul_nonneg hcf₁ hcg₁; have hs2 : 0 ≤ s2 := mul_nonneg hcf₁ hcg₁'
  have hs3 : 0 ≤ s3 := mul_nonneg hcg₁ hcf₁'; have hs4 : 0 ≤ s4 := mul_nonneg hcf₂ hcg₂
  have hs5 : 0 ≤ s5 := mul_nonneg hcf₂ hcg₂'; have hs6 : 0 ≤ s6 := mul_nonneg hcg₂ hcf₂'
  have hCsum0 : 0 ≤ Csum := by positivity
  set B : ℝ := K₀ * Csum + 1; have hB1 : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  set ε : ℝ := (3 / (4 * B)) ^ (1 / pmin)
  have hbase_pos : 0 < 3 / (4 * B) := div_pos (by norm_num) (by positivity)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hbase_pos (1 / pmin)
  have hε_le_one : ε ≤ 1 := (Real.rpow_le_rpow hbase_pos.le
    ((div_le_one (by positivity)).2 (by linarith only [hB1]))
    (one_div_nonneg.2 hpmin.le)).trans_eq (Real.one_rpow _)
  have hε_rpow : ε ^ pmin = 3 / (4 * B) := by
    dsimp only [ε]; rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hpmin.ne', Real.rpow_one]
  set W : ℝ := Csum * ε ^ pmin
  have hW0 : 0 ≤ W := mul_nonneg hCsum0 (Real.rpow_nonneg hε_pos.le _)
  have hK₀W : K₀ * W ≤ 3 / 4 := by
    have hε0 : 0 ≤ ε ^ pmin := Real.rpow_nonneg hε_pos.le pmin
    have hB_eq : B * ε ^ pmin = 3 / 4 := by rw [hε_rpow]; field_simp [hB_pos.ne']
    have hB_exp : B * ε ^ pmin = K₀ * W + ε ^ pmin := by dsimp only [B, W]; ring
    linarith only [hε0, hB_eq, hB_exp]
  refine ⟨ε, hε_pos, fun G cG cTildeG hG hcTilde_le m₀ v₁ v₂ m₁ m₂
      hsol₁ hsol₂ hm₁ hm₂ hv₁ hv₂ ↦ ?_⟩
  rcases payoffAssumption_iff.1 hG with ⟨_, _, _, hcTildeG0, _, hG_lip⟩
  have hC_def : Csum = s1 + s2 + s3 + s4 + s5 + s6 := rfl
  have hrpow {c q : ℝ} (hc : c ≤ Csum) (hq : pmin ≤ q) : c * ε ^ q ≤ W :=
    mul_le_mul hc (Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le_one hq)
      (Real.rpow_nonneg hε_pos.le _) hCsum0
  have hq3 : pmin ≤ pg₁ + pf₁' := by
    rw [add_comm]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hq6 : pmin ≤ pg₂ + pf₂' := by
    rw [add_comm]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hb1 : s1 * ε ^ (pf₁ + pg₁) ≤ W :=
    hrpow (by linarith only [hC_def, hs2, hs3, hs4, hs5, hs6])
      ((min_le_left _ _).trans (min_le_left _ _))
  have hb2 : s2 * ε ^ (pf₁ + pg₁') ≤ W :=
    hrpow (by linarith only [hC_def, hs1, hs3, hs4, hs5, hs6])
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hb3 : s3 * ε ^ (pg₁ + pf₁') ≤ W :=
    hrpow (by linarith only [hC_def, hs1, hs2, hs4, hs5, hs6]) hq3
  have hb4 : s4 * ε ^ (pf₂ + pg₂) ≤ W :=
    hrpow (by linarith only [hC_def, hs1, hs2, hs3, hs5, hs6])
      ((min_le_right _ _).trans (min_le_left _ _))
  have hb5 : s5 * ε ^ (pf₂ + pg₂') ≤ W :=
    hrpow (by linarith only [hC_def, hs1, hs2, hs3, hs4, hs6])
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hb6 : s6 * ε ^ (pg₂ + pf₂') ≤ W :=
    hrpow (by linarith only [hC_def, hs1, hs2, hs3, hs4, hs5]) hq6
  set D : ℝ := ‖v₁ - v₂‖ + ‖m₁ - m₂‖; have hD0 : 0 ≤ D := add_nonneg (norm_nonneg _) (norm_nonneg _)
  set L₁ : ℝ := (d : ℝ) * (1 + 4 * M) * W; set L₂ : ℝ := (2 / (1 - α)) * M * (1 + 2 * M) * W
  set H₁₁ := nonlocalHamiltonian1 hT.le hα0 f₁ g₁ v₁ m₁
  set H₁₂ := nonlocalHamiltonian1 hT.le hα0 f₁ g₁ v₂ m₂
  set H₂₁ := nonlocalHamiltonian2 hT.le hα0 f₂ g₂ v₁ m₁
  set H₂₂ := nonlocalHamiltonian2 hT.le hα0 f₂ g₂ v₂ m₂
  set J₁ := duhamelPlus hT.le hα0 hα1 H₂₁ m₁; set J₂ := duhamelPlus hT.le hα0 hα1 H₂₂ m₂
  have hH₂₁_le : ‖H₂₁‖ ≤ W * M := (norm_nonlocalHamiltonian2_le hT.le hα0 hf₂ hg₂ v₁ m₁).trans <|
    mul_le_mul ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg v₁) hv₁ (add_nonneg hpf₂ hpg₂))
      (mul_nonneg hcf₂ hcg₂)).trans hb4) hm₁ (norm_nonneg m₁) hW0
  have hJ_p1 : ‖duhamelPlus hT.le hα0 hα1 H₂₁ (m₁ - m₂)‖ ≤ (1 / (1 - α)) * (W * M) * D :=
    (norm_duhamelPlus_apply_le hT.le hα0 hα1 H₂₁ (m₁ - m₂)).trans <| mul_le_mul
      (mul_le_mul_of_nonneg_left hH₂₁_le (one_div_nonneg.2 h1a.le))
      (le_add_of_nonneg_left (norm_nonneg (v₁ - v₂))) (norm_nonneg _) (by positivity)
  have hH₂_sub := (norm_nonlocalHamiltonian2_sub_le hT.le hα0 hf₂ hg₂ hv₁ hv₂ hm₁ hm₂).trans
    (mul_le_mul_of_nonneg_right (three_term_le hM.le hb4 hb5 hb6) hD0)
  have hJ_p2 :
      ‖duhamelPlus hT.le hα0 hα1 (H₂₁ - H₂₂) m₂‖ ≤ (1 / (1 - α)) * ((1 + 4 * M) * W * D) * M :=
    (norm_duhamelPlus_apply_le hT.le hα0 hα1 (H₂₁ - H₂₂) m₂).trans <| mul_le_mul
      (mul_le_mul_of_nonneg_left hH₂_sub (one_div_nonneg.2 h1a.le))
      hm₂ (norm_nonneg _) (by positivity)
  have hJ_le : ‖J₁ - J₂‖ ≤ L₂ * D := by
    have hd : J₁ - J₂ =
        duhamelPlus hT.le hα0 hα1 H₂₁ (m₁ - m₂) + duhamelPlus hT.le hα0 hα1 (H₂₁ - H₂₂) m₂ := by
      dsimp only [J₁, J₂]; rw [map_sub, ContinuousLinearMap.map_sub, sub_apply]; abel
    rw [hd]; exact (norm_add_le _ _).trans ((add_le_add hJ_p1 hJ_p2).trans_eq (by dsimp [L₂]; ring))
  have hm_le : ‖m₁ - m₂‖ ≤ L₂ * D := by
    have hm₁_eq := ((isMildSolution_def hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v₁ m₁).1 hsol₁).2
    have hm₂_eq := ((isMildSolution_def hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v₂ m₂).1 hsol₂).2
    rw [mfgMap2_def] at hm₁_eq hm₂_eq
    have hsub : m₁ - m₂ = J₁ - J₂ := by
      conv_lhs => rw [hm₁_eq, hm₂_eq]
      dsimp only [J₁, J₂, H₂₁, H₂₂]; abel
    rw [hsub]; exact hJ_le
  set Ω₁ := terminalDist hT.le hα0 hα1 f₂ g₂ m₀ v₁ m₁
  set Ω₂ := terminalDist hT.le hα0 hα1 f₂ g₂ m₀ v₂ m₂
  have hΩ_sub : ‖Ω₁ - Ω₂‖ ≤ L₂ * D := by
    dsimp only [Ω₁, Ω₂]
    rw [hsol₁.terminalDist_eq_sliceTerminal, hsol₂.terminalDist_eq_sliceTerminal,
      ← SpaceTimePseudomeasure.sliceTerminal_sub hT.le m₁ m₂]
    exact ((m₁ - m₂).norm_sliceTerminal_le hT.le).trans hm_le
  have hΨ₂_le : Ψ₂ (‖Ω₁‖ + ‖Ω₂‖) ≤ Ψ₂ (2 * M) := by
    have h1 : ‖Ω₁‖ ≤ M := by
      dsimp only [Ω₁]; rw [hsol₁.terminalDist_eq_sliceTerminal]
      exact (m₁.norm_sliceTerminal_le hT.le).trans hm₁
    have h2 : ‖Ω₂‖ ≤ M := by
      dsimp only [Ω₂]; rw [hsol₂.terminalDist_eq_sliceTerminal]
      exact (m₂.norm_sliceTerminal_le hT.le).trans hm₂
    exact hΨ₂_mono (Set.mem_Ici.2 (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      (Set.mem_Ici.2 (by positivity)) (by linarith only [h1, h2])
  have hgrad_le : ‖backwardHeatGrad hT.le (mul_nonneg hα0 hT.le) (G Ω₁) -
      backwardHeatGrad hT.le (mul_nonneg hα0 hT.le) (G Ω₂)‖ ≤ KG * (L₂ * D) := by
    rw [← map_sub]
    have h1 := (norm_backwardHeatGrad_le hT.le (mul_nonneg hα0 hT.le) _).trans
      (mul_le_mul_of_nonneg_left ((hG_lip Ω₁ Ω₂).trans
        (mul_le_mul_of_nonneg_left hΨ₂_le (mul_nonneg hcTildeG0 (norm_nonneg _))))
        (Real.sqrt_nonneg d))
    have h2 : Real.sqrt d * (cTildeG * ‖Ω₁ - Ω₂‖ * Ψ₂ (2 * M)) ≤ KG * (L₂ * D) := by
      calc Real.sqrt d * (cTildeG * ‖Ω₁ - Ω₂‖ * Ψ₂ (2 * M))
          = (Real.sqrt d * cTildeG * Ψ₂ (2 * M)) * ‖Ω₁ - Ω₂‖ := by ring
        _ ≤ KG * (L₂ * D) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcTilde_le (Real.sqrt_nonneg d))
              (hΨ₂_nonneg (2 * M) (by positivity))) hΩ_sub (norm_nonneg _) hKG0
    exact h1.trans h2
  have hIminus_le : ‖duhamelMinus hT.le hα0 H₁₁ - duhamelMinus hT.le hα0 H₁₂‖ ≤ L₁ * D := by
    rw [← map_sub]; exact (norm_duhamelMinus_apply_le hT.le hα0 (H₁₁ - H₁₂)).trans
      ((mul_le_mul_of_nonneg_left ((norm_nonlocalHamiltonian1_sub_le hT.le hα0 hf₁ hg₁ hv₁ hv₂ hm₁
        hm₂).trans (mul_le_mul_of_nonneg_right (three_term_le hM.le hb1 hb2 hb3) hD0))
        (Nat.cast_nonneg d)).trans_eq (by dsimp only [L₁]; ring))
  have hv_le : ‖v₁ - v₂‖ ≤ KG * (L₂ * D) + L₁ * D := by
    have hv₁_eq := ((isMildSolution_def hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v₁ m₁).1 hsol₁).1
    have hv₂_eq := ((isMildSolution_def hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v₂ m₂).1 hsol₂).1
    rw [mfgMap1_def] at hv₁_eq hv₂_eq
    have hsub : v₁ - v₂ = (backwardHeatGrad hT.le (mul_nonneg hα0 hT.le) (G Ω₁) -
        backwardHeatGrad hT.le (mul_nonneg hα0 hT.le) (G Ω₂)) +
        (duhamelMinus hT.le hα0 H₁₁ - duhamelMinus hT.le hα0 H₁₂) := by
      conv_lhs => rw [hv₁_eq, hv₂_eq]
      dsimp only [Ω₁, Ω₂, H₁₁, H₁₂]; abel
    rw [hsub]; exact (norm_add_le _ _).trans (add_le_add hgrad_le hIminus_le)
  have hD_bound : D ≤ (KG * L₂ + L₁ + L₂) * D := by linarith only [hm_le, hv_le]
  have hL_eq : KG * L₂ + L₁ + L₂ = K₀ * W := by dsimp only [L₁, L₂, K₀]; ring
  have hD34 := mul_le_mul_of_nonneg_right (hL_eq.le.trans hK₀W) hD0
  exact eq_of_norm_sub_add_le_zero (by linarith only [hD_bound, hD34])

/-- **Weak-* Dirac-mass convergence for Example 1 (`arXiv:2512.11210v1`, Section 5)**:
for shifted Dirac initial data $\mu_0^n = \delta_{1/(n+1)} \rightharpoonup^* \delta_0 = \mu_0$
in $\mathcal{BM}(\mathbb{T}^1)$, $\|m_0^n - m_0\|_{PM^0(\mathbb{T}^1)} = 2$ for every $n$ (so
Theorem 2 cannot detect convergence), whereas for Example 1 with scaled Bessel smoothing payoff
$G = \delta L^1$ ($\delta > 0$ small), the mild solutions $(v^n, m^n)$ and $(v^\infty, m^\infty)$
satisfy $v^n \to v^\infty$ uniformly on $\mathbb{T}^1 \times [0, 1]$ and
$m^n(\cdot, t) \rightharpoonup^* m^\infty(\cdot, t)$ in $\mathcal{BM}(\mathbb{T}^1)$ at every
$t \in [0, 1]$. -/
theorem dirac_weakStar_mildSolution_convergence :
    ∃ (δ : ℝ), 0 < δ ∧
      let μ₀Seq : ℕ → BoundedRadonMeasure 1 := fun n ↦
        diracMeasure (fun _ : Fin 1 ↦ (((1 / ((n : ℚ) + 1) : ℚ) : ℝ) : AddCircle (2 * Real.pi)))
      let μ₀ : BoundedRadonMeasure 1 := diracMeasure 0
      let G : PseudomeasureSpace 1 ((1 / 2 : ℝ) * 1) →
          WienerC1Space 1 ((1 / 2 : ℝ) * 1) :=
        fun m ↦ δ • besselSmoothing (by norm_num) zero_lt_one m
      TendstoWeakStarBM μ₀Seq μ₀ ∧
      (∀ n : ℕ,
        ‖BoundedRadonMeasure.toPseudomeasure 1 (μ₀Seq n) -
          BoundedRadonMeasure.toPseudomeasure 1 μ₀‖ = 2) ∧
      ∃ (vSeq : ℕ → VecSpaceTimeWiener 1 1 ((1 / 2 : ℝ) * 1))
        (mSeq : ℕ → SpaceTimePseudomeasure 1 1 (1 / 2))
        (vInf : VecSpaceTimeWiener 1 1 ((1 / 2 : ℝ) * 1))
        (mInf : SpaceTimePseudomeasure 1 1 (1 / 2)),
        (∀ n, IsMildSolution zero_le_one (le_of_lt one_half_pos) one_half_lt_one
          (example1NormSqScale ((1 / 2 : ℝ) * 1)) (example1NormSqScale ((1 / 2 : ℝ) * 1))
          (example1NormSqScale ((1 / 2 : ℝ) * 1)) (example1TwoSMul ((1 / 2 : ℝ) * 1))
          G (BoundedRadonMeasure.toPseudomeasure 1 (μ₀Seq n)) (vSeq n) (mSeq n)) ∧
        IsMildSolution zero_le_one (le_of_lt one_half_pos) one_half_lt_one
          (example1NormSqScale ((1 / 2 : ℝ) * 1)) (example1NormSqScale ((1 / 2 : ℝ) * 1))
          (example1NormSqScale ((1 / 2 : ℝ) * 1)) (example1TwoSMul ((1 / 2 : ℝ) * 1))
          G (BoundedRadonMeasure.toPseudomeasure 1 μ₀) vInf mInf ∧
        (∀ i : Fin 1,
          Tendsto (fun n ↦ (vSeq n i).toContinuousMap) atTop (𝓝 (vInf i).toContinuousMap)) ∧
        (∀ t : Set.Icc (0 : ℝ) 1,
          TendstoWeakStarBM
            (fun n ↦ mildSliceMeasure one_half_pos (μ₀Seq n) (mSeq n) t)
            (mildSliceMeasure one_half_pos μ₀ mInf t)) := by
  have hβ : (0 : ℝ) ≤ (1 / 2 : ℝ) * 1 := by norm_num
  have hH : HamiltonianAssumptionAt
      (example1NormSqScale (d := 1) (T := 1) ((1 / 2 : ℝ) * 1))
      (example1NormSqScale (d := 1) (T := 1) ((1 / 2 : ℝ) * 1))
      (example1NormSqScale (d := 1) (T := 1) ((1 / 2 : ℝ) * 1))
      (example1TwoSMul (d := 1) (T := 1) ((1 / 2 : ℝ) * 1))
      1 2 1 1 1 2 1 1 1 2 1 1 2 1 1 0 :=
    ⟨isPowerLipschitz_example1NormSqScale hβ, isPowerLipschitz_example1NormSqScale hβ,
      isPowerLipschitz_example1NormSqScale hβ, isPowerLipschitz_example1TwoSMul _⟩
  have hScale := hamiltonianScaleAssumption_example1 (d := 1) (T := 1) zero_le_one
  have hmod : IsPayoffModulus (fun _ : ℝ ↦ (1 : ℝ)) :=
    (payoffAssumption_iff.1 (payoffAssumption_besselSmoothing (d := 1) hβ zero_lt_one)).1
  let cMax : ℝ := besselSmoothingConst 1 1
  have hcMax_pos : 0 < cMax := besselSmoothingConst_pos (d := 1) zero_lt_one
  obtain ⟨ε₀, hε₀_pos, huniq⟩ := eq_of_isMildSolution_common_m₀_of_small_velocity 1
    zero_lt_one (le_of_lt one_half_pos) one_half_lt_one hH
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hmod hcMax_pos.le (by norm_num : (0 : ℝ) < 2)
  let ρ_max : ℝ := min 1 ε₀
  have hρ_max_pos : 0 < ρ_max := lt_min zero_lt_one hε₀_pos
  obtain ⟨ε₁, hε₁_pos, hunif⟩ := exists_unique_mildSolution_of_small_payoff_uniform
    zero_lt_one (le_of_lt one_half_pos) one_half_lt_one hH
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hmod hmod (by norm_num : (0 : ℝ) ≤ 1) hρ_max_pos
  let δ : ℝ := min 1 ((ε₁ / 3) / cMax)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (by positivity) hcMax_pos)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδc_le : δ * cMax ≤ cMax := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hδ_le_one hcMax_pos.le
  have hδc_lt : δ * cMax + δ * cMax < ε₁ := by
    have h1 : δ * cMax ≤ ε₁ / 3 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hcMax_pos.le).trans_eq
        (div_mul_cancel₀ _ hcMax_pos.ne')
    linarith only [h1, hε₁_pos]
  let qSeq : ℕ → ℚ := fun n ↦ 1 / ((n : ℚ) + 1)
  have hq_ne (n : ℕ) : qSeq n ≠ 0 := one_div_ne_zero (by positivity)
  let xSeq : ℕ → Torus 1 := fun n _ ↦ ((qSeq n : ℝ) : AddCircle (2 * Real.pi))
  let μ₀Seq : ℕ → BoundedRadonMeasure 1 := fun n ↦ diracMeasure (xSeq n)
  let μ₀ : BoundedRadonMeasure 1 := diracMeasure 0
  let G : PseudomeasureSpace 1 ((1 / 2 : ℝ) * 1) → WienerC1Space 1 ((1 / 2 : ℝ) * 1) :=
    fun m ↦ δ • besselSmoothing hβ zero_lt_one m
  have hG : PayoffAssumption G (fun _ ↦ 1) (fun _ ↦ 1) (δ * cMax) (δ * cMax) :=
    payoffAssumption_smul_besselSmoothing hβ zero_lt_one hδ_pos.le
  have hμ₀_weak : TendstoWeakStarBM μ₀Seq μ₀ := by
    have hq_lim : Tendsto (fun n : ℕ ↦ (qSeq n : ℝ)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_inv_atTop_zero.comp hsub).congr fun n ↦ by
        dsimp only [Function.comp_apply, qSeq]; push_cast; rw [one_div]
    have hcirc : Tendsto (fun n ↦ ((qSeq n : ℝ) : AddCircle (2 * Real.pi))) atTop
        (𝓝 (0 : AddCircle (2 * Real.pi))) := by
      have hz : ((0 : ℝ) : AddCircle (2 * Real.pi)) = 0 :=
        (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))).map_zero
      rw [← hz]
      exact (QuotientAddGroup.continuous_mk.tendsto (0 : ℝ)).comp hq_lim
    exact tendstoWeakStarBM_dirac (tendsto_pi_nhds.2 fun _ ↦ hcirc)
  have hsep (n : ℕ) :
      ‖BoundedRadonMeasure.toPseudomeasure 1 (μ₀Seq n) -
        BoundedRadonMeasure.toPseudomeasure 1 μ₀‖ = 2 := by
    rw [norm_sub_rev, ← map_sub]
    exact norm_dirac_sub_dirac_rat (hq_ne n)
  have hnorm_seq (n : ℕ) : ‖BoundedRadonMeasure.toPseudomeasure 1 (μ₀Seq n)‖ ≤ 1 :=
    (BoundedRadonMeasure.norm_toPseudomeasure_le _).trans
      (by rw [MeasureTheory.VectorMeasure.regularSubmodule.norm_dirac])
  have hnorm_inf : ‖BoundedRadonMeasure.toPseudomeasure 1 μ₀‖ ≤ 1 :=
    (BoundedRadonMeasure.norm_toPseudomeasure_le _).trans
      (by rw [MeasureTheory.VectorMeasure.regularSubmodule.norm_dirac])
  have hsol_seq := fun n ↦ hunif (BoundedRadonMeasure.toPseudomeasure 1 (μ₀Seq n)) (hnorm_seq n) G
    (δ * cMax) (δ * cMax) hG hδc_lt
  choose ρSeq hρSeq vSeq mSeq hmSeq_mem hsolSeq hvSeq_le hmSeq_le _ using hsol_seq
  obtain ⟨ρInf, hρInf, vInf, mInf, hmInf_mem, hsolInf, hvInf_le, hmInf_le, _⟩ :=
    hunif (BoundedRadonMeasure.toPseudomeasure 1 μ₀) hnorm_inf G (δ * cMax) (δ * cMax) hG hδc_lt
  have hvSeq_eps (n : ℕ) : ‖vSeq n‖ ≤ ε₀ := (hvSeq_le n).trans (min_le_right 1 ε₀)
  have hvInf_eps : ‖vInf‖ ≤ ε₀ := hvInf_le.trans (min_le_right 1 ε₀)
  have hmSeq_two (n : ℕ) : ‖mSeq n‖ ≤ 2 := (hmSeq_le n).trans (by
    dsimp only [ρ_max]; linarith only [min_le_left (1 : ℝ) ε₀])
  have hmInf_two : ‖mInf‖ ≤ 2 := hmInf_le.trans (by
    dsimp only [ρ_max]; linarith only [min_le_left (1 : ℝ) ε₀])
  have hsub (ψ : ℕ → ℕ) (hψ : StrictMono ψ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ i : Fin 1, Tendsto (fun r ↦ (vSeq (ψ (φ r)) i).toContinuousMap) atTop
        (𝓝 (vInf i).toContinuousMap)) ∧
      (∀ t : Set.Icc (0 : ℝ) 1,
        TendstoWeakStarBM (fun r ↦ mildSliceMeasure one_half_pos (μ₀Seq (ψ (φ r)))
          (mSeq (ψ (φ r))) t) (mildSliceMeasure one_half_pos μ₀ mInf t)) := by
    obtain ⟨φ, hφ_mono, vTilde, mTilde, hsol_tilde, hvTilde, hmTilde, hv_conv, hm_conv⟩ :=
      exists_subseq_mildSolution_limit zero_lt_one one_half_pos one_half_lt_one hScale hH hG
        (tendstoWeakStarBM_iff.2 fun χ ↦ (tendstoWeakStarBM_iff.1 hμ₀_weak χ).comp
          hψ.tendsto_atTop)
        (fun n ↦ hsolSeq (ψ n)) (fun n ↦ hvSeq_eps (ψ n)) (fun n ↦ hmSeq_two (ψ n))
    obtain ⟨rfl, rfl⟩ := huniq G (δ * cMax) (δ * cMax) hG hδc_le
      (BoundedRadonMeasure.toPseudomeasure 1 μ₀) vTilde vInf mTilde mInf
      hsol_tilde hsolInf hmTilde hmInf_two hvTilde hvInf_eps
    exact ⟨φ, hφ_mono, hv_conv, hm_conv⟩
  refine ⟨δ, hδ_pos, hμ₀_weak, hsep, vSeq, mSeq, vInf, mInf, hsolSeq, hsolInf, fun i ↦ ?_,
    fun t ↦ tendstoWeakStarBM_iff.2 fun χ ↦ ?_⟩
  · exact tendsto_atTop_of_subseq fun ψ hψ ↦ by
      obtain ⟨φ, hφ_mono, hv_conv, _⟩ := hsub ψ hψ; exact ⟨φ, hφ_mono, hv_conv i⟩
  · exact tendsto_atTop_of_subseq fun ψ hψ ↦ by
      obtain ⟨φ, hφ_mono, _, hm_conv⟩ := hsub ψ hψ
      exact ⟨φ, hφ_mono, tendstoWeakStarBM_iff.1 (hm_conv t) χ⟩

end Papers.arxiv_2512_11210
