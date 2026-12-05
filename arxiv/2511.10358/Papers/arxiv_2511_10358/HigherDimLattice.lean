module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Wan, Heng Zhang, "Observable sets
   for Schrödinger equations on combinatorial graphs", arXiv:2511.10358,
   https://arxiv.org/abs/2511.10358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10358.Defs
public import Papers.arxiv_2511_10358.LatticesAndDensity

import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Higher-Dimensional Lattice Observability (`arXiv:2511.10358`)

This module formalizes the higher-dimensional lattice results of Zhiqiang Wan and Heng Zhang,
*Observable sets for Schrödinger equations on combinatorial graphs* (`arXiv:2511.10358`),
under standard Lean axioms:

* `diag2D`, `offDiag2D`, `isThick_offDiag2D`: the off-diagonal set `ℤ² \ {(m, m) : m ∈ ℤ}`
  is `γ`-thick for every `γ < 1`.
* `not_observableAtTime_offDiag2D`, `not_observableAtSomeTime_offDiag2D`,
  `not_observableAtAnyTime_offDiag2D`: `offDiag2D` is not observable at any positive time
  `T > 0` for the free Schrödinger equation (`V = 0`), proved via truncated diagonal
  quasimodes for `-Δ_disc ψ = 4 ψ` and bounded Duhamel's formula.
* `observableAtAnyTime_latticeGraph_of_compl_finite`: for `d ≥ 1`, bounded real potential
  `V ∈ ℓ^∞(ℤ^d; ℝ)`, and cofinite `E ⊂ ℤ^d`, `E` is observable at every time `T > 0`, proved via
  the compact self-adjoint operator `K_T = ∫₀ᵀ U(t)^* P_F U(t) dt`, Fredholm alternative, and
  absence of finitely supported eigenfunctions of `H = -Δ_disc + V`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_10358

open Complex Filter MeasureTheory Set Topology TauCeti.Semigroups
open scoped BigOperators ENNReal InnerProductSpace Real

private abbrev L2V (V : Type*) := lp (fun _ : V ↦ ℂ) 2

/-! ### 1. Thickness of the off-diagonal complement in `ℤ²` -/

section OffDiagonalThickness

/-- The diagonal subset `{(m, n) ∈ ℤ² : m = n}`. -/
@[expose]
def diag2D : Set (Fin 2 → ℤ) := {x | x 0 = x 1}

/-- The off-diagonal subset `ℤ² \ diag2D`. -/
@[expose]
def offDiag2D : Set (Fin 2 → ℤ) := diag2Dᶜ

@[simp]
theorem mem_diag2D_iff (x : Fin 2 → ℤ) : x ∈ diag2D ↔ x 0 = x 1 := Iff.rfl

@[simp]
theorem mem_offDiag2D_iff (x : Fin 2 → ℤ) : x ∈ offDiag2D ↔ x 0 ≠ x 1 := Iff.rfl

/-- The off-diagonal subset `ℤ² \ diag2D` is `γ`-thick for every `γ < 1`. -/
theorem isThick_offDiag2D : ∀ γ : ℝ, γ < 1 → IsThick γ offDiag2D := by
  intro γ hγ; classical
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - γ))
  let L : ℕ := max N 1
  have hL_bd : 1 / (1 - γ) ≤ 2 * (L : ℝ) + 1 :=
    hN.le.trans (by exact_mod_cast (by omega : N ≤ 2 * L + 1))
  refine ⟨L, lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1), fun x ↦ ?_⟩
  let D : Finset (Fin 2 → ℤ) := (boxLinf x L).filter (· ∈ diag2D)
  let O : Finset (Fin 2 → ℤ) := (boxLinf x L).filter (· ∈ offDiag2D)
  have hD_card : D.card ≤ 2 * L + 1 := by
    have hinj : Set.InjOn (fun y : Fin 2 → ℤ ↦ y 0) (D : Set (Fin 2 → ℤ)) := fun y hy z hz h ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, mem_diag2D_iff] at hy hz
      ext i; fin_cases i <;> [exact h; exact hy.2.symm.trans (h.trans hz.2)]
    have himg : D.image (fun y : Fin 2 → ℤ ↦ y 0) ⊆
        Finset.Icc (x 0 - (L : ℤ)) (x 0 + (L : ℤ)) := fun m hm ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_filter, mem_boxLinf] at hy
      have := abs_sub_le_iff.mp (hy.1 0)
      exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
    calc D.card = (D.image (fun y : Fin 2 → ℤ ↦ y 0)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc (x 0 - (L : ℤ)) (x 0 + (L : ℤ))).card := Finset.card_le_card himg
      _ = 2 * L + 1 := by rw [Int.card_Icc]; omega
  have hpart : D.card + O.card = (boxLinf x L).card := by
    rw [show O = (boxLinf x L).filter (· ∉ diag2D) by ext y; simp [O]]
    exact Finset.card_filter_add_card_filter_not _
  have hbox := card_boxLinf x L
  have hO_real : (2 * (L : ℝ)) * (2 * (L : ℝ) + 1) ≤ (O.card : ℝ) :=
    by exact_mod_cast (by nlinarith : 2 * L * (2 * L + 1) ≤ O.card)
  have hγ_le : γ * (2 * (L : ℝ) + 1) ≤ 2 * (L : ℝ) := by linarith [(div_le_iff₀ hpos).mp hL_bd]
  calc γ * ((boxLinf x L).card : ℝ)
      = γ * (2 * (L : ℝ) + 1) * (2 * (L : ℝ) + 1) := by rw [hbox]; push_cast; ring
    _ ≤ (2 * (L : ℝ)) * (2 * (L : ℝ) + 1) := mul_le_mul_of_nonneg_right hγ_le (by positivity)
    _ ≤ (O.card : ℝ) := hO_real

end OffDiagonalThickness

/-! ### 2. Bounded unitary exponential group helper API -/

section BoundedUnitaryAPI

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
  (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D) (V_pot : V → ℝ)
  (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M)

private def schrodingerCLM (t : ℝ) : L2V V →L[ℂ] L2V V :=
  NormedSpace.exp ((t : ℂ) • (Complex.I • (-schrodingerOp G hdeg V_pot hV)))

private lemma schrodingerEvo_eq_schrodingerCLM (t : ℝ) (f : L2V V) :
    schrodingerEvo G hdeg V_pot hV t f = schrodingerCLM G hdeg V_pot hV t f :=
  DFunLike.congr_fun
    (StronglyContinuousGroup.ofBoundedExp_apply (-schrodingerOp G hdeg V_pot hV) t) f

private lemma schrodingerCLM_zero : schrodingerCLM G hdeg V_pot hV 0 = 1 := by simp [schrodingerCLM]

private lemma schrodingerCLM_add (s t : ℝ) :
    schrodingerCLM G hdeg V_pot hV (s + t) =
      schrodingerCLM G hdeg V_pot hV s ∘L schrodingerCLM G hdeg V_pot hV t := by
  simp only [schrodingerCLM, Complex.ofReal_add]
  exact ContinuousLinearMap.exp_add_smul _ (s : ℂ) (t : ℂ)

private lemma schrodingerCLM_norm_map (t : ℝ) (f : L2V V) :
    ‖schrodingerCLM G hdeg V_pot hV t f‖ = ‖f‖ := by
  rw [← schrodingerEvo_eq_schrodingerCLM]
  exact (isUnitary_schrodingerEvo G hdeg V_pot hV).norm_map t f

private lemma schrodingerCLM_inner_left (t : ℝ) (f g : L2V V) :
    ⟪schrodingerCLM G hdeg V_pot hV t f, g⟫_ℂ = ⟪f, schrodingerCLM G hdeg V_pot hV (-t) g⟫_ℂ := by
  have hg : schrodingerCLM G hdeg V_pot hV t (schrodingerCLM G hdeg V_pot hV (-t) g) = g := by
    rw [← ContinuousLinearMap.comp_apply, ← schrodingerCLM_add, add_neg_cancel,
      schrodingerCLM_zero]; rfl
  conv_lhs => rw [← hg]
  simp_rw [← schrodingerEvo_eq_schrodingerCLM]
  exact (isUnitary_schrodingerEvo G hdeg V_pot hV).inner_map_map t f _

private lemma continuous_schrodingerCLM :
    Continuous (fun t : ℝ ↦ schrodingerCLM G hdeg V_pot hV t) := by
  let +nondep : NormedAlgebra ℚ (L2V V →L[ℂ] L2V V) := .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)

private lemma hasDerivAt_schrodingerCLM (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ schrodingerCLM G hdeg V_pot hV s)
      ((-Complex.I) • (schrodingerCLM G hdeg V_pot hV t ∘L schrodingerOp G hdeg V_pot hV)) t := by
  let A := Complex.I • (-schrodingerOp G hdeg V_pot hV)
  have hd :=
    ((hasDerivAt_exp_smul_const A (t : ℂ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      t Complex.ofRealCLM.hasDerivAt
  convert hd using 1 <;> [ (ext1 s; rfl); simp [schrodingerCLM, A, ContinuousLinearMap.mul_def] ]

private lemma hasDerivAt_schrodingerCLM_apply (f : L2V V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ schrodingerCLM G hdeg V_pot hV s f)
      ((-Complex.I) • schrodingerCLM G hdeg V_pot hV t (schrodingerOp G hdeg V_pot hV f)) t := by
  have hd := ((ContinuousLinearMap.apply ℂ (L2V V) f).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_schrodingerCLM G hdeg V_pot hV t)
  convert hd using 1 <;> [ (ext s; rfl); simp ]

private lemma hasDerivAt_schrodingerCLM_sub_apply (f : L2V V) (t s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ schrodingerCLM G hdeg V_pot hV (t - r) f)
      (Complex.I • schrodingerCLM G hdeg V_pot hV (t - s)
        (schrodingerOp G hdeg V_pot hV f)) s := by
  have hsub : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s := by
    simpa [sub_eq_add_neg] using (hasDerivAt_id s).neg.const_add t
  convert (hasDerivAt_schrodingerCLM_apply G hdeg V_pot hV f (t - s)).scomp s hsub using 1
  · ext r; rfl
  · rw [neg_one_smul, ← neg_smul, neg_neg]

end BoundedUnitaryAPI

/-! ### 3. Non-observability of the off-diagonal set on `ℤ²` -/

section NonObservabilityZ2

private def diagPsiFun (x : Fin 2 → ℤ) : ℂ := if x 0 = x 1 then (-1 : ℂ) ^ (x 0) else 0

private lemma diagPsiFun_sum_neighbors (x : Fin 2 → ℤ) :
    (∑ i : Fin 2, (diagPsiFun (x + Pi.single i (1 : ℤ)) +
      diagPsiFun (x - Pi.single i (1 : ℤ)))) = 0 := by
  rw [Fin.sum_univ_two]
  have hpair1 : diagPsiFun (x + Pi.single 0 (1 : ℤ)) +
      diagPsiFun (x - Pi.single 1 (1 : ℤ)) = 0 := by
    simp only [diagPsiFun, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, sub_zero]
    split_ifs with h1 h2 h2 <;>
      [ (rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring); omega; omega; simp ]
  have hpair2 : diagPsiFun (x - Pi.single 0 (1 : ℤ)) +
      diagPsiFun (x + Pi.single 1 (1 : ℤ)) = 0 := by
    simp only [diagPsiFun, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, sub_zero]
    split_ifs with h1 h2 h2 <;>
      [ (nth_rw 2 [show x 0 = (x 0 - 1) + 1 by omega]
         rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring); omega; omega; simp ]
  linear_combination hpair1 + hpair2

private def diagTruncFun (N : ℕ) (x : Fin 2 → ℤ) : ℂ :=
  if x 0 = x 1 ∧ |x 0| ≤ (N : ℤ) then (-1 : ℂ) ^ (x 0) else 0

private def diagTruncFinset (N : ℕ) : Finset (Fin 2 → ℤ) :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)).image (fun k _ ↦ k)

private lemma mem_diagTruncFinset_iff (N : ℕ) (x : Fin 2 → ℤ) :
    x ∈ diagTruncFinset N ↔ x 0 = x 1 ∧ |x 0| ≤ (N : ℤ) := by
  simp only [diagTruncFinset, Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨by rw [← hkx], by rw [← hkx]; exact abs_le.mpr hk⟩,
    fun ⟨h01, habs⟩ ↦ ⟨x 0, abs_le.mp habs, by ext i; fin_cases i <;> simp [h01]⟩⟩

private lemma memℓp_diagTruncFun (N : ℕ) : Memℓp (diagTruncFun N) 2 := by
  rw [memℓp_gen_iff (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine summable_of_ne_finset_zero (s := diagTruncFinset N) fun x hx ↦ ?_
  rw [mem_diagTruncFinset_iff] at hx; simp [diagTruncFun, hx]

private def diagTruncVec (N : ℕ) : L2V (Fin 2 → ℤ) := ⟨diagTruncFun N, memℓp_diagTruncFun N⟩

private lemma norm_sq_diagTruncVec (N : ℕ) : ‖diagTruncVec N‖ ^ 2 = (2 * (N : ℝ) + 1) := by
  rw [lp_norm_sq_eq_tsum, tsum_eq_sum (s := diagTruncFinset N)]
  · have hterm : ∀ x ∈ diagTruncFinset N, ‖diagTruncVec N x‖ ^ 2 = (1 : ℝ) := fun x hx ↦ by
      rw [mem_diagTruncFinset_iff] at hx; change ‖diagTruncFun N x‖ ^ 2 = 1
      rw [diagTruncFun]; split_ifs with h <;> [simp; exact absurd hx h]
    have hcard : (diagTruncFinset N).card = 2 * N + 1 := by
      rw [diagTruncFinset, Finset.card_image_of_injective _ (fun _ _ h ↦ congr_fun h 0),
        Int.card_Icc]; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]; push_cast; ring
  · intro x hx; rw [mem_diagTruncFinset_iff] at hx
    change ‖diagTruncFun N x‖ ^ 2 = 0; simp [diagTruncFun, hx]

private lemma obsProj_offDiag2D_diagTruncVec (N : ℕ) : obsProj offDiag2D (diagTruncVec N) = 0 := by
  ext x
  by_cases hx : x ∈ offDiag2D
  · rw [obsProj_apply_mem hx]; change diagTruncFun N x = 0
    simp [diagTruncFun, (mem_offDiag2D_iff x).mp hx]
  · rw [obsProj_apply_not_mem hx]; rfl

private lemma schrodingerOp_sub_four_diagTruncVec_apply (N : ℕ) (x : Fin 2 → ℤ) :
    (schrodingerOp (latticeGraph 2) (boundedDegree_latticeGraph 2)
      (0 : (Fin 2 → ℤ) → ℝ) bounded_zero_potential - (4 : ℂ) • 1) (diagTruncVec N) x =
      -(∑ i : Fin 2, (diagTruncFun N (x + Pi.single i (1 : ℤ)) +
        diagTruncFun N (x - Pi.single i (1 : ℤ)))) := by
  simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, schrodingerOp_apply, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
    add_zero, graphLaplacianFun_latticeGraph, PaperLib.DiscreteBox.discreteLaplacian_def]
  change -(∑ i : Fin 2, (diagTruncFun N (x + Pi.single i 1) +
    diagTruncFun N (x - Pi.single i 1)) - 2 * 2 * diagTruncFun N x) - 4 * diagTruncFun N x = _
  ring

private lemma diagTrunc_err_norm_sq_bound (N : ℕ) :
    ‖(schrodingerOp (latticeGraph 2) (boundedDegree_latticeGraph 2)
      (0 : (Fin 2 → ℤ) → ℝ) bounded_zero_potential - (4 : ℂ) • 1) (diagTruncVec N)‖ ^ 2 ≤ 320 := by
  let H0 := schrodingerOp (latticeGraph 2) (boundedDegree_latticeGraph 2)
    (0 : (Fin 2 → ℤ) → ℝ) bounded_zero_potential
  let endpts : Finset ℤ := {-(N : ℤ) - 1, -(N : ℤ), (N : ℤ), (N : ℤ) + 1}
  let B : Finset (ℤ × ℤ) := endpts ×ˢ Finset.Icc (-2 : ℤ) 2
  let S : Finset (Fin 2 → ℤ) := B.image fun p i ↦ if i = 0 then p.1 else p.1 + p.2
  have hS_card : S.card ≤ 20 := by
    have h1 : endpts.card ≤ 4 := (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| by simp
    have h2 : (Finset.Icc (-2 : ℤ) 2).card = 5 := by rw [Int.card_Icc]; omega
    exact Finset.card_image_le.trans <| by rw [Finset.card_product, h2]; omega
  have habs_le : ∀ y : Fin 2 → ℤ, |y 0| ≤ (N : ℤ) → diagTruncFun N y = diagPsiFun y :=
    fun y hy ↦ by simp only [diagTruncFun, diagPsiFun, hy, and_true]
  have hzero_big : ∀ y : Fin 2 → ℤ, (N : ℤ) < |y 0| → diagTruncFun N y = 0 :=
    fun y hy ↦ by simp [diagTruncFun, hy.not_ge]
  have hzero_ne : ∀ y : Fin 2 → ℤ, y 0 ≠ y 1 → diagTruncFun N y = 0 :=
    fun y hy ↦ by simp [diagTruncFun, hy]
  have hsupp : ∀ x : Fin 2 → ℤ, x ∉ S → (H0 - (4 : ℂ) • 1) (diagTruncVec N) x = 0 := by
    intro x hxS
    rw [schrodingerOp_sub_four_diagTruncVec_apply, Fin.sum_univ_two]
    let e0 : Fin 2 → ℤ := Pi.single 0 1
    let e1 : Fin 2 → ℤ := Pi.single 1 1
    change -(diagTruncFun N (x + e0) + diagTruncFun N (x - e0) +
      (diagTruncFun N (x + e1) + diagTruncFun N (x - e1))) = 0
    have hc : (x + e0) 0 = x 0 + 1 ∧ (x - e0) 0 = x 0 - 1 ∧ (x + e1) 0 = x 0 ∧
        (x - e1) 0 = x 0 ∧ (x + e0) 1 = x 1 ∧ (x - e0) 1 = x 1 ∧
        (x + e1) 1 = x 1 + 1 ∧ (x - e1) 1 = x 1 - 1 := by simp [e0, e1]
    have hnot : ¬ (((N : ℤ) ≤ |x 0| ∧ |x 0| ≤ (N : ℤ) + 1) ∧ |x 1 - x 0| ≤ 2) := by
      intro ⟨habs0, habs12⟩; apply hxS
      refine Finset.mem_image.mpr ⟨(x 0, x 1 - x 0), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · rcases abs_cases (x 0) with ⟨_, _⟩ | ⟨_, _⟩ <;>
          have : x 0 = -(N : ℤ) - 1 ∨ x 0 = -(N : ℤ) ∨ x 0 = (N : ℤ) ∨
            x 0 = (N : ℤ) + 1 := by omega
        all_goals rcases this with h | h | h | h <;> simp [endpts, h]
      · exact Finset.mem_Icc.mpr (abs_le.mp habs12)
      · ext i; fin_cases i <;> simp
    by_cases hsmall : |x 0| < (N : ℤ)
    · have hs := abs_lt.mp hsmall
      have hpsi := diagPsiFun_sum_neighbors x; rw [Fin.sum_univ_two] at hpsi
      rw [habs_le _ (by rw [hc.1]; exact abs_le.mpr ⟨by omega, by omega⟩),
        habs_le _ (by rw [hc.2.1]; exact abs_le.mpr ⟨by omega, by omega⟩),
        habs_le _ (by rw [hc.2.2.1]; exact hsmall.le),
        habs_le _ (by rw [hc.2.2.2.1]; exact hsmall.le), hpsi, neg_zero]
    · by_cases hbig : (N : ℤ) + 2 ≤ |x 0|
      · rcases le_or_gt 0 (x 0) with hx0 | hx0 <;>
          [rw [abs_of_nonneg hx0] at hbig; rw [abs_of_neg hx0] at hbig]
        all_goals
          rw [hzero_big _ (by rw [hc.1, lt_abs]; omega),
            hzero_big _ (by rw [hc.2.1, lt_abs]; omega),
            hzero_big _ (by rw [hc.2.2.1, lt_abs]; omega),
            hzero_big _ (by rw [hc.2.2.2.1, lt_abs]; omega)]; simp
      · have hdiff : 2 < |x 1 - x 0| := by
          by_contra hle; exact hnot ⟨⟨by omega, by omega⟩, by omega⟩
        have := abs_cases (x 1 - x 0)
        rw [hzero_ne _ (by rw [hc.1, hc.2.2.2.2.1]; omega),
          hzero_ne _ (by rw [hc.2.1, hc.2.2.2.2.2.1]; omega),
          hzero_ne _ (by rw [hc.2.2.1, hc.2.2.2.2.2.2.1]; omega),
          hzero_ne _ (by rw [hc.2.2.2.1, hc.2.2.2.2.2.2.2]; omega)]; simp
  have hpt : ∀ x : Fin 2 → ℤ, ‖(H0 - (4 : ℂ) • 1) (diagTruncVec N) x‖ ≤ 4 := fun x ↦ by
    rw [schrodingerOp_sub_four_diagTruncVec_apply, norm_neg]
    have hbd : ∀ y : Fin 2 → ℤ, ‖diagTruncFun N y‖ ≤ 1 := fun y ↦ by
      rw [diagTruncFun]; split_ifs <;> simp
    exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun _ _ ↦ (norm_add_le _ _).trans
      (add_le_add (hbd _) (hbd _))).trans_eq (by norm_num)
  rw [lp_norm_sq_eq_tsum,
    tsum_eq_sum (s := S) (fun x hx ↦ by rw [hsupp x hx, norm_zero, sq, mul_zero])]
  refine (Finset.sum_le_sum fun x _ ↦ show ‖(H0 - (4 : ℂ) • 1) (diagTruncVec N) x‖ ^ 2 ≤ 16 by
    nlinarith [norm_nonneg ((H0 - (4 : ℂ) • 1) (diagTruncVec N) x), hpt x]).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  linarith [show (S.card : ℝ) ≤ 20 by exact_mod_cast hS_card]

private lemma bounded_duhamel_eigen_bound {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D) (V_pot : V → ℝ)
    (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M) (lam : ℝ) (f : L2V V) {t : ℝ} (ht : 0 ≤ t) :
    ‖schrodingerCLM G hdeg V_pot hV t f -
        Complex.exp (-(lam : ℂ) * Complex.I * (t : ℂ)) • f‖ ≤
      t * ‖(schrodingerOp G hdeg V_pot hV - (lam : ℂ) • 1) f‖ := by
  let U := schrodingerCLM G hdeg V_pot hV
  let c : ℝ → ℂ := fun s ↦ Complex.exp (-(lam : ℂ) * Complex.I * (s : ℂ))
  let g : ℝ → L2V V := fun s ↦ c s • U (t - s) f
  let err := (schrodingerOp G hdeg V_pot hV - (lam : ℂ) • 1) f
  let g' : ℝ → L2V V := fun s ↦ (Complex.I * c s) • U (t - s) err
  have hc_deriv : ∀ s : ℝ, HasDerivAt c ((-(lam : ℂ) * Complex.I) * c s) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -(lam : ℂ) * Complex.I * (r : ℂ))
        (-(lam : ℂ) * Complex.I) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-(lam : ℂ) * Complex.I)
    convert hlin.cexp using 1; ring
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    convert (hc_deriv s).smul (hasDerivAt_schrodingerCLM_sub_apply G hdeg V_pot hV f t s) using 1
    simp only [g', err, sub_apply, smul_apply, one_apply_eq_self, smul_smul, sub_eq_add_neg,
      map_add, map_neg, map_smul, smul_add, smul_neg]
    congr 1 <;> [congr 1; (rw [← neg_smul]; congr 1)] <;> ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s)
    (((continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).smul
      (((continuous_schrodingerCLM G hdeg V_pot hV).comp
        (continuous_const.sub continuous_id)).clm_apply continuous_const)).intervalIntegrable
      (μ := volume) 0 t)
  have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖g' s‖ ≤ ‖err‖ := fun s _ ↦ by
    dsimp only [g', c]
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, schrodingerCLM_norm_map,
      show -(lam : ℂ) * Complex.I * (s : ℂ) = ((-lam * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  calc ‖U t f - Complex.exp (-(lam : ℂ) * Complex.I * (t : ℂ)) • f‖
      = ‖g t - g 0‖ := by simp [g, c, U, schrodingerCLM_zero, norm_sub_rev]
    _ = ‖∫ s in (0 : ℝ)..t, g' s‖ := by rw [← hftc]
    _ ≤ ‖err‖ * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = t * ‖err‖ := by rw [sub_zero, abs_of_nonneg ht, mul_comm]

/-- For every `T > 0`, `offDiag2D` is not observable at time `T` for the free Schrödinger
equation on `ℤ²`. -/
theorem not_observableAtTime_offDiag2D :
    ∀ T : ℝ, 0 < T →
      ¬ ObservableAtTime (latticeGraph 2) (boundedDegree_latticeGraph 2)
        (0 : (Fin 2 → ℤ) → ℝ) bounded_zero_potential offDiag2D T := by
  intro T hT ⟨C_obs, hC_pos, hobs⟩
  let H0 := schrodingerOp (latticeGraph 2) (boundedDegree_latticeGraph 2)
    (0 : (Fin 2 → ℤ) → ℝ) bounded_zero_potential
  let U0 := schrodingerCLM (latticeGraph 2) (boundedDegree_latticeGraph 2)
    (0 : (Fin 2 → ℤ) → ℝ) bounded_zero_potential
  obtain ⟨N, hN⟩ := exists_nat_gt (C_obs * (T ^ 3 / 3) * 320)
  let ψ := diagTruncVec N
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖obsProj offDiag2D (U0 t ψ)‖ ^ 2 ≤ t ^ 2 * ‖(H0 - (4 : ℂ) • 1) ψ‖ ^ 2 := fun t ht ↦ by
    have hzero : obsProj offDiag2D (Complex.exp (-(4 : ℝ) * Complex.I * (t : ℂ)) • ψ) = 0 := by
      rw [map_smul, obsProj_offDiag2D_diagTruncVec, smul_zero]
    have hle1 : ‖obsProj offDiag2D (U0 t ψ)‖ ≤
        ‖U0 t ψ - Complex.exp (-(4 : ℝ) * Complex.I * (t : ℂ)) • ψ‖ := by
      rw [← sub_zero (obsProj offDiag2D (U0 t ψ)), ← hzero, ← map_sub]; exact norm_obsProj_le _ _
    have hduh := bounded_duhamel_eigen_bound (latticeGraph 2) (boundedDegree_latticeGraph 2)
      (0 : (Fin 2 → ℤ) → ℝ) bounded_zero_potential 4 ψ ht.1
    rw [show ((4 : ℝ) : ℂ) = (4 : ℂ) by norm_num] at hduh
    exact (pow_le_pow_left₀ (norm_nonneg _) (hle1.trans hduh) 2).trans_eq (by ring)
  have hint_cont : Continuous fun t : ℝ ↦ ‖obsProj offDiag2D (U0 t ψ)‖ ^ 2 :=
    ((obsProj offDiag2D).continuous.comp
      ((continuous_schrodingerCLM _ _ _ _).clm_apply continuous_const)).norm.pow 2
  have hint_le : ∫ t in (0 : ℝ)..T, ‖obsProj offDiag2D (U0 t ψ)‖ ^ 2 ≤
      (T ^ 3 / 3) * ‖(H0 - (4 : ℂ) • 1) ψ‖ ^ 2 :=
    (intervalIntegral.integral_mono_on hT.le (hint_cont.intervalIntegrable (μ := volume) 0 T)
      (Continuous.intervalIntegrable (by fun_prop) 0 T) hpt).trans_eq <| by
        rw [intervalIntegral.integral_mul_const, integral_pow]; norm_num
  have hobsN := hobs ψ
  rw [show (fun t : ℝ ↦ ‖obsProj offDiag2D (schrodingerEvo (latticeGraph 2)
      (boundedDegree_latticeGraph 2) (0 : (Fin 2 → ℤ) → ℝ) bounded_zero_potential t ψ)‖ ^ 2) =
      fun t : ℝ ↦ ‖obsProj offDiag2D (U0 t ψ)‖ ^ 2 from
    funext fun t ↦ by rw [schrodingerEvo_eq_schrodingerCLM], norm_sq_diagTruncVec N] at hobsN
  have hle_N : (2 * (N : ℝ) + 1) ≤ C_obs * ((T ^ 3 / 3) * 320) :=
    (hobsN.trans (mul_le_mul_of_nonneg_left hint_le hC_pos.le)).trans <|
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (diagTrunc_err_norm_sq_bound N) (by positivity)) hC_pos.le
  linarith

/-- `offDiag2D` is not observable at any positive time on `ℤ²`. -/
theorem not_observableAtSomeTime_offDiag2D :
    ¬ ObservableAtSomeTime (latticeGraph 2) (boundedDegree_latticeGraph 2)
      (0 : (Fin 2 → ℤ) → ℝ) bounded_zero_potential offDiag2D := by
  rintro ⟨T, hT, hobs⟩; exact not_observableAtTime_offDiag2D T hT hobs

/-- `offDiag2D` is not observable at all positive times on `ℤ²`. -/
theorem not_observableAtAnyTime_offDiag2D :
    ¬ ObservableAtAnyTime (latticeGraph 2) (boundedDegree_latticeGraph 2)
      (0 : (Fin 2 → ℤ) → ℝ) bounded_zero_potential offDiag2D :=
  fun h ↦ not_observableAtTime_offDiag2D 1 zero_lt_one (h 1 zero_lt_one)

end NonObservabilityZ2

/-! ### 4. Exterior observability on `ℤ^d` -/

section ExteriorObservabilityZd

private lemma hasFiniteRange_obsProj_of_finite {V : Type*} {F : Set V} (hF : F.Finite) :
    ((obsProj F : L2V V →L[ℂ] L2V V) : L2V V →ₗ[ℂ] L2V V).HasFiniteRange := by
  classical
  let S : Finset V := hF.toFinset
  let M : Submodule ℂ (L2V V) :=
    Submodule.span ℂ ((S.image fun x ↦ lp.single (E := fun _ : V ↦ ℂ) 2 x (1 : ℂ)) : Set (L2V V))
  have : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
  have hle : ((obsProj F : L2V V →L[ℂ] L2V V) : L2V V →ₗ[ℂ] L2V V).range ≤ M := by
    rintro _ ⟨f, rfl⟩
    have hsum : obsProj F f = ∑ x ∈ S, f x • lp.single (E := fun _ : V ↦ ℂ) 2 x (1 : ℂ) := by
      ext y; rw [lp.coeFn_sum, Finset.sum_apply]
      by_cases hy : y ∈ F
      · rw [obsProj_apply_mem hy, Finset.sum_eq_single y (fun z _ hzy ↦ by
          simp [lp.coeFn_smul, lp.coeFn_single, Pi.single_eq_of_ne hzy.symm])
          (fun hyS' ↦ absurd (hF.mem_toFinset.mpr hy) hyS')]
        simp
      · rw [obsProj_apply_not_mem hy]; symm
        refine Finset.sum_eq_zero fun z hz ↦ ?_
        have hzy : y ≠ z := by rintro rfl; exact hy (hF.mem_toFinset.mp hz)
        simp [lp.coeFn_smul, lp.coeFn_single, Pi.single_eq_of_ne hzy]
    change obsProj F f ∈ M; rw [hsum]
    exact Submodule.sum_mem M fun x hx ↦ Submodule.smul_mem M (f x)
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)))
  rw [LinearMap.hasFiniteRange_iff_range, Submodule.fg_iff_finiteDimensional]
  exact Submodule.finiteDimensional_of_le hle

private lemma isCompactOperator_intervalIntegral {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {Φ : ℝ → X →L[ℂ] X} {T : ℝ} (hT : 0 < T) (hcont : Continuous Φ)
    (hcomp : ∀ t : ℝ, IsCompactOperator (Φ t)) :
    IsCompactOperator (⇑(∫ t in (0 : ℝ)..T, Φ t)) := by
  refine isClosed_setOfPred_isCompactOperator.closure_subset
    (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  have huc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous hcont.continuousOn)
  obtain ⟨δ, hδ, hucδ⟩ := huc (ε / (2 * T)) (div_pos hε (by positivity))
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hδ hT)
  let M : ℕ := N + 1; have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let h : ℝ := T / (M : ℝ); let a : ℕ → ℝ := fun k ↦ (k : ℝ) * h
  let S : X →L[ℂ] X := ∑ k ∈ Finset.range M, (h : ℂ) • Φ (a k)
  refine ⟨S, Submodule.sum_mem (compactOperator (RingHom.id ℂ) X X) fun k _ ↦
    Submodule.smul_mem _ (h : ℂ) (hcomp (a k)), ?_⟩
  have hh_lt : h < δ := by
    calc h = T * (1 / (M : ℝ)) := by ring
      _ < T * (δ / T) := mul_lt_mul_of_pos_left (by simpa [M] using hN) hT
      _ = δ := by field_simp [hT.ne']
  have hsplit : ∫ t in (0 : ℝ)..T, Φ t =
      ∑ k ∈ Finset.range M, ∫ t in (a k)..(a (k + 1)), Φ t := by
    rw [show (0 : ℝ) = a 0 by simp [a],
      show T = a M by dsimp only [a, h]; field_simp [hM_pos.ne']]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      hcont.intervalIntegrable (μ := volume) (a k) (a (k + 1))).symm
  have hS_int : S = ∑ k ∈ Finset.range M, ∫ _t in (a k)..(a (k + 1)), Φ (a k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const,
      show a (k + 1) - a k = h by dsimp only [a]; push_cast; ring]; ext v; simp
  have hterm : ∀ k ∈ Finset.range M,
      ‖(∫ t in (a k)..(a (k + 1)), Φ t) - ∫ _t in (a k)..(a (k + 1)), Φ (a k)‖ ≤
        (ε / (2 * T)) * h := fun k hk ↦ by
    have hk_lt : k < M := Finset.mem_range.mp hk
    have hak_le : a k ≤ a (k + 1) := by dsimp only [a]; gcongr; exact Nat.le_succ k
    have hak1_T : a (k + 1) ≤ T := by
      calc a (k + 1) ≤ (M : ℝ) * h := by dsimp only [a]; gcongr; exact_mod_cast hk_lt
        _ = T := by dsimp only [h]; field_simp [hM_pos.ne']
    have hsub : a (k + 1) - a k = h := by dsimp only [a]; push_cast; ring
    rw [← intervalIntegral.integral_sub (hcont.intervalIntegrable (μ := volume) (a k) (a (k + 1)))
      (intervalIntegrable_const (μ := volume))]
    have hbd : ∀ t ∈ Set.uIoc (a k) (a (k + 1)), ‖Φ t - Φ (a k)‖ ≤ ε / (2 * T) := fun t ht ↦ by
      rw [Set.uIoc_of_le hak_le] at ht; rw [← dist_eq_norm]
      exact (hucδ t ⟨(by dsimp only [a]; positivity : 0 ≤ a k).trans ht.1.le, ht.2.trans hak1_T⟩
        (a k) ⟨by dsimp only [a]; positivity, hak_le.trans hak1_T⟩ <| by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
          linarith [ht.2, hh_lt, hsub]).le
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans_eq <| by
      rw [hsub, abs_of_pos (div_pos hT hM_pos)]
  have hnorm_sum : dist (∫ t in (0 : ℝ)..T, Φ t) S ≤ M * ((ε / (2 * T)) * h) := by
    rw [dist_eq_norm, hsplit, hS_int, ← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum hterm).trans_eq <| by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith [show (M : ℝ) * ((ε / (2 * T)) * h) = ε / 2 by
    dsimp only [h]; field_simp [hM_pos.ne', hT.ne']]

private lemma no_finite_support_eigenfunction_lattice {d : ℕ} (hd : 1 ≤ d)
    {E : Set (Fin d → ℤ)} (hE : Eᶜ.Finite) (V_pot : (Fin d → ℤ) → ℝ)
    (hV : ∃ M : ℝ, ∀ x, |V_pot x| ≤ M) {ψ : L2V (Fin d → ℤ)} {μ : ℂ}
    (hψ_ne : ψ ≠ 0) (hψ_supp : ∀ x ∈ E, ψ x = 0)
    (heig : schrodingerOp (latticeGraph d) (boundedDegree_latticeGraph d) V_pot hV ψ = μ • ψ) :
    False := by
  classical
  let S : Finset (Fin d → ℤ) := hE.toFinset.filter fun x ↦ ψ x ≠ 0
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := not_forall.mp fun h ↦ hψ_ne (by ext x; exact h x)
    exact ⟨x₀, Finset.mem_filter.mpr ⟨hE.mem_toFinset.mpr fun hxE ↦ hx₀ (hψ_supp x₀ hxE), hx₀⟩⟩
  let i0 : Fin d := ⟨0, hd⟩
  obtain ⟨n₀, hn₀_S, hn₀_max⟩ := Finset.exists_max_image S (fun x ↦ x i0) hS_ne
  have hzero_gt : ∀ z : Fin d → ℤ, n₀ i0 < z i0 → ψ z = 0 := fun z hz ↦ by
    by_contra hz_ne
    have := hn₀_max z (Finset.mem_filter.mpr
      ⟨hE.mem_toFinset.mpr fun hzE ↦ hz_ne (hψ_supp z hzE), hz_ne⟩); omega
  let y : Fin d → ℤ := n₀ + Pi.single i0 (1 : ℤ)
  have hψ_y : ψ y = 0 := hzero_gt y (by simp [y])
  have hlhs : schrodingerOp (latticeGraph d) (boundedDegree_latticeGraph d) V_pot hV ψ y = 0 := by
    rw [heig, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hψ_y, mul_zero]
  have hsum :
      (∑ i : Fin d, (ψ (y + Pi.single i (1 : ℤ)) + ψ (y - Pi.single i (1 : ℤ)))) = ψ n₀ := by
    rw [Finset.sum_eq_single i0]
    · rw [hzero_gt _ (by simp [y]),
        show y - Pi.single i0 (1 : ℤ) = n₀ by ext j; by_cases hj : j = i0 <;> simp [y, hj],
        zero_add]
    · intro i _ hi; rw [hzero_gt _ (by simp [y, Pi.single_eq_of_ne hi.symm]),
        hzero_gt _ (by simp [y, Pi.single_eq_of_ne hi.symm]), add_zero]
    · exact fun hi0 ↦ absurd (Finset.mem_univ i0) hi0
  have hrhs : schrodingerOp (latticeGraph d) (boundedDegree_latticeGraph d) V_pot hV ψ y = -ψ n₀ :=
    by rw [schrodingerOp_apply, graphLaplacianFun_latticeGraph,
      PaperLib.DiscreteBox.discreteLaplacian_def,
      hψ_y, mul_zero, sub_zero, mul_zero, add_zero, hsum]
  exact (Finset.mem_filter.mp hn₀_S).2 (neg_eq_zero.mp (hrhs.symm.trans hlhs))

private lemma not_vanish_on_compl_finite_interval {d : ℕ} (hd : 1 ≤ d)
    {E : Set (Fin d → ℤ)} (hE : Eᶜ.Finite) (V_pot : (Fin d → ℤ) → ℝ)
    (hV : ∃ M : ℝ, ∀ x, |V_pot x| ≤ M) {T : ℝ} (hT : 0 < T) {f : L2V (Fin d → ℤ)}
    (hf_ne : f ≠ 0)
    (hvan_0 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ E,
      schrodingerCLM (latticeGraph d) (boundedDegree_latticeGraph d) V_pot hV t f x = 0) :
    False := by
  let H := schrodingerOp (latticeGraph d) (boundedDegree_latticeGraph d) V_pot hV
  let P_F : L2V (Fin d → ℤ) →L[ℂ] L2V (Fin d → ℤ) := obsProj Eᶜ
  have hP_fin := hasFiniteRange_obsProj_of_finite (V := Fin d → ℤ) hE
  have hvan_k : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ E,
      schrodingerCLM (latticeGraph d) (boundedDegree_latticeGraph d)
        V_pot hV t ((H ^ k) f) x = 0 := by
    intro k; induction k with
    | zero => simpa using hvan_0
    | succ k ih =>
        intro t ht x hxE
        let evalX : L2V (Fin d → ℤ) →L[ℂ] ℂ := LinearMap.mkContinuous
          { toFun := fun v ↦ v x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          1 fun v ↦ by rw [one_mul]; exact lp.norm_apply_le_norm (by simp) v x
        let φ : ℝ → ℂ := fun s ↦ evalX
          (schrodingerCLM (latticeGraph d) (boundedDegree_latticeGraph d) V_pot hV s ((H ^ k) f))
        have hφ_deriv : HasDerivAt φ ((-Complex.I) * evalX (schrodingerCLM (latticeGraph d)
            (boundedDegree_latticeGraph d) V_pot hV t ((H ^ (k + 1)) f))) t := by
          have hd' := evalX.restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt t
            (hasDerivAt_schrodingerCLM_apply (latticeGraph d) (boundedDegree_latticeGraph d)
              V_pot hV ((H ^ k) f) t)
          convert hd' using 1
          · ext1 r; rfl
          · rw [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul, pow_succ',
              ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        have heq_d := (uniqueDiffOn_Icc hT t ht).eq_deriv _ hφ_deriv.hasDerivWithinAt
          ((hasDerivWithinAt_const t (Set.Icc (0 : ℝ) T) (0 : ℂ)).congr
            (fun s hs ↦ ih s hs x hxE) (ih t ht x hxE))
        exact mul_eq_zero.mp heq_d |>.resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  have hHk_mem : ∀ k : ℕ, (H ^ k) f ∈ (P_F : L2V (Fin d → ℤ) →ₗ[ℂ] L2V (Fin d → ℤ)).range :=
    fun k ↦ ⟨(H ^ k) f, by
      ext x; dsimp only [P_F]; rw [ContinuousLinearMap.coe_coe]
      by_cases hxF : x ∈ Eᶜ
      · rw [obsProj_apply_mem hxF]
      · rw [obsProj_apply_not_mem hxF]
        simpa [schrodingerCLM_zero] using (hvan_k k 0 ⟨le_rfl, hT.le⟩ x (not_not.mp hxF)).symm⟩
  let M : Submodule ℂ (L2V (Fin d → ℤ)) := Submodule.span ℂ (Set.range fun k : ℕ ↦ (H ^ k) f)
  have hM_le : M ≤ (P_F : L2V (Fin d → ℤ) →ₗ[ℂ] L2V (Fin d → ℤ)).range :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hHk_mem)
  have : FiniteDimensional ℂ (P_F : L2V (Fin d → ℤ) →ₗ[ℂ] L2V (Fin d → ℤ)).range :=
    Module.Finite.of_fg hP_fin.fg_range
  have : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le hM_le
  have : Nontrivial M :=
    ⟨⟨⟨f, Submodule.subset_span ⟨0, by simp⟩⟩, 0, fun h ↦ hf_ne (congrArg Subtype.val h)⟩⟩
  have hM_inv : ∀ v ∈ M, H v ∈ M := fun v hv ↦ Submodule.span_induction
    (fun _ ⟨k, hk⟩ ↦ Submodule.subset_span ⟨k + 1, by
      rw [← hk]; simp [pow_succ', ContinuousLinearMap.mul_def]⟩)
    (by simp) (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem M hu hv)
    (fun c _ _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem M c hu) hv
  have hH_symm := (isSelfAdjoint_schrodingerOp (latticeGraph d) (boundedDegree_latticeGraph d)
    V_pot hV).isSymmetric.restrict_invariant hM_inv
  obtain ⟨ψ_M, hψ_eig, hψ_ne⟩ :=
    hH_symm.hasEigenvalue_iSup_of_finiteDimensional.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hψ_eig
  refine no_finite_support_eigenfunction_lattice hd hE V_pot hV
    (fun h ↦ hψ_ne (Subtype.ext h)) (fun x hxE ↦ ?_)
    (by simpa [← Complex.coe_smul] using congrArg Subtype.val hψ_eig)
  obtain ⟨w, hw⟩ := hM_le ψ_M.2
  rw [← hw, ContinuousLinearMap.coe_coe, obsProj_apply_not_mem (notMem_compl_iff.mpr hxE)]

/-- Every cofinite subset `E ⊂ ℤ^d` (`d ≥ 1`) is observable at any positive time `T > 0` for the
Schrödinger equation with any bounded real potential `V ∈ ℓ^∞(ℤ^d; ℝ)`. -/
theorem observableAtAnyTime_latticeGraph_of_compl_finite {d : ℕ} (hd : 1 ≤ d)
    {E : Set (Fin d → ℤ)} (hE : Eᶜ.Finite)
    (V_pot : (Fin d → ℤ) → ℝ) (hV : ∃ M : ℝ, ∀ x, |V_pot x| ≤ M) :
    ObservableAtAnyTime (latticeGraph d) (boundedDegree_latticeGraph d) V_pot hV E := by
  intro T hT
  let F : Set (Fin d → ℤ) := Eᶜ
  let P_F : L2V (Fin d → ℤ) →L[ℂ] L2V (Fin d → ℤ) := obsProj F
  let U := schrodingerCLM (latticeGraph d) (boundedDegree_latticeGraph d) V_pot hV
  let Φ : ℝ → L2V (Fin d → ℤ) →L[ℂ] L2V (Fin d → ℤ) := fun t ↦ U (-t) ∘L P_F ∘L U t
  let K_T : L2V (Fin d → ℤ) →L[ℂ] L2V (Fin d → ℤ) := ∫ t in (0 : ℝ)..T, Φ t
  have hU_cont : Continuous U :=
    continuous_schrodingerCLM (latticeGraph d) (boundedDegree_latticeGraph d) V_pot hV
  have hU_sq : ∀ f : L2V (Fin d → ℤ), ∀ t : ℝ, ‖U t f‖ ^ 2 = ‖f‖ ^ 2 := fun f t ↦ by
    rw [schrodingerCLM_norm_map]
  have hcont_P : ∀ f : L2V (Fin d → ℤ), Continuous fun t : ℝ ↦ ‖P_F (U t f)‖ ^ 2 := fun f ↦
    (P_F.continuous.comp (hU_cont.clm_apply continuous_const)).norm.pow 2
  have hle_P : ∀ f : L2V (Fin d → ℤ), ∀ t : ℝ, ‖P_F (U t f)‖ ^ 2 ≤ ‖f‖ ^ 2 := fun f t ↦
    pow_le_pow_left₀ (norm_nonneg _)
      ((norm_obsProj_le F (U t f)).trans_eq (schrodingerCLM_norm_map _ _ _ _ t f)) 2
  have hΦ_cont : Continuous Φ :=
    (hU_cont.comp continuous_neg).clm_comp (continuous_const.clm_comp hU_cont)
  have hP_fin := hasFiniteRange_obsProj_of_finite (V := Fin d → ℤ) hE
  have hK_comp : IsCompactOperator K_T :=
    isCompactOperator_intervalIntegral hT hΦ_cont fun t ↦
      ((hP_fin.comp_right (U t : L2V (Fin d → ℤ) →ₗ[ℂ] L2V (Fin d → ℤ))).comp_left
        (U (-t) : L2V (Fin d → ℤ) →ₗ[ℂ] L2V (Fin d → ℤ))).isCompactOperator
  have hK_inner : ∀ f g : L2V (Fin d → ℤ),
      ⟪g, K_T f⟫_ℂ = ∫ t in (0 : ℝ)..T, ⟪P_F (U t g), P_F (U t f)⟫_ℂ := fun f g ↦ by
    rw [show K_T f = ∫ t in (0 : ℝ)..T, Φ t f from ContinuousLinearMap.intervalIntegral_apply
        (hΦ_cont.intervalIntegrable (μ := volume) 0 T) f,
      show ⟪g, ∫ t in (0 : ℝ)..T, Φ t f⟫_ℂ = (innerSL ℂ g) (∫ t in (0 : ℝ)..T, Φ t f) from rfl,
      ← (innerSL ℂ g).intervalIntegral_comp_comm
        ((hΦ_cont.clm_apply continuous_const).intervalIntegrable (μ := volume) 0 T)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change ⟪g, U (-t) (P_F (U t f))⟫_ℂ = ⟪P_F (U t g), P_F (U t f)⟫_ℂ
    rw [← schrodingerCLM_inner_left]
    have h1 := ((isSelfAdjoint_obsProj F).isSymmetric (U t g) (P_F (U t f))).symm
    change ⟪U t g, P_F (P_F (U t f))⟫_ℂ = ⟪P_F (U t g), P_F (U t f)⟫_ℂ at h1
    rwa [obsProj_idem] at h1
  have hK_symm : (K_T : L2V (Fin d → ℤ) →ₗ[ℂ] L2V (Fin d → ℤ)).IsSymmetric := fun f g ↦ by
    change ⟪K_T f, g⟫_ℂ = ⟪f, K_T g⟫_ℂ
    rw [← inner_conj_symm (K_T f) g, hK_inner f g, hK_inner g f,
      ← intervalIntegral.intervalIntegral_conj]
    exact intervalIntegral.integral_congr fun _ _ ↦ inner_conj_symm _ _
  have hK_re : ∀ f : L2V (Fin d → ℤ),
      (⟪K_T f, f⟫_ℂ).re = ∫ t in (0 : ℝ)..T, ‖P_F (U t f)‖ ^ 2 := fun f ↦ by
    have hsym : ⟪K_T f, f⟫_ℂ = ⟪f, K_T f⟫_ℂ := hK_symm f f
    have hfun : (fun t : ℝ ↦ ⟪P_F (U t f), P_F (U t f)⟫_ℂ) =
        fun t : ℝ ↦ ((‖P_F (U t f)‖ ^ 2 : ℝ) : ℂ) := funext fun t ↦ by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hsym, hK_inner f f, hfun, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  have hK_ray_nonneg : ∀ f : L2V (Fin d → ℤ), 0 ≤ K_T.rayleighQuotient f := fun f ↦ by
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_complex, hK_re f]
    exact div_nonneg (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  have hK_norm_le : ‖K_T‖ ≤ T := by
    rw [K_T.norm_eq_iSup_rayleighQuotient hK_symm]
    refine ciSup_le fun f ↦ ?_
    rw [abs_of_nonneg (hK_ray_nonneg f), ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, hK_re f]
    by_cases hf : f = 0
    · simp [hf, hT.le]
    · rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hf))]
      exact (intervalIntegral.integral_mono_on hT.le ((hcont_P f).intervalIntegrable
        (μ := volume) 0 T) (intervalIntegrable_const (μ := volume))
        fun t _ ↦ hle_P f t).trans_eq (by simp)
  have hK_norm_lt : ‖K_T‖ < T := by
    by_contra hnot
    have hK_norm_eq : ‖K_T‖ = T := le_antisymm hK_norm_le (not_lt.mp hnot)
    have : Nontrivial (L2V (Fin d → ℤ)) := ⟨⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦ by
      have := congrArg (fun g : L2V (Fin d → ℤ) ↦ g 0) h; simp at this⟩⟩
    have hT_spec : (T : ℂ) ∈ spectrum ℂ K_T := by
      rw [spectrum, Set.mem_compl_iff]; intro hres
      obtain ⟨ε, _, hbd⟩ := K_T.rayleighQuotient_le_of_norm_mem_resolventSet
        (by simpa [hK_norm_eq] using hres : algebraMap ℝ ℂ ‖K_T‖ ∈ resolventSet ℂ K_T)
      have hsup : ‖K_T‖ ≤ ‖K_T‖ - ε := by
        conv_lhs => rw [K_T.norm_eq_iSup_rayleighQuotient hK_symm]
        exact ciSup_le fun f ↦ by rw [abs_of_nonneg (hK_ray_nonneg f)]; exact hbd f
      linarith
    obtain ⟨f, hf_eig, hf_ne⟩ := ((hK_comp.hasEigenvalue_iff_mem_spectrum
      (by exact_mod_cast hT.ne')).mpr hT_spec).exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hf_eig
    have hf_int : ∫ t in (0 : ℝ)..T, ‖P_F (U t f)‖ ^ 2 = ∫ _t in (0 : ℝ)..T, ‖f‖ ^ 2 := by
      have hf_eig' : K_T f = (T : ℂ) • f := hf_eig
      have hKff : ⟪K_T f, f⟫_ℂ = ((T : ℂ) * ((‖f‖ ^ 2 : ℝ) : ℂ)) := by
        rw [hf_eig', inner_smul_left, inner_self_eq_norm_sq_to_K]; simp
      have hre_val : ((T : ℂ) * ((‖f‖ ^ 2 : ℝ) : ℂ)).re = T * ‖f‖ ^ 2 := by norm_cast
      rw [← hK_re f, hKff, hre_val]; simp
    have hP_eq : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖P_F (U t f)‖ ^ 2 = ‖f‖ ^ 2 := fun t ht ↦ by
      by_contra hne
      linarith [intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        hT (hcont_P f).continuousOn continuousOn_const (fun s _ ↦ hle_P f s)
        ⟨t, ht, lt_of_le_of_ne (hle_P f t) hne⟩]
    refine not_vanish_on_compl_finite_interval hd hE V_pot hV hT hf_ne fun t ht x hxE ↦ ?_
    have hsq : ‖obsProj E (U t f)‖ ^ 2 = 0 := by
      have hadd := norm_obsProj_sq_add_compl E (U t f)
      change ‖obsProj E (U t f)‖ ^ 2 + ‖P_F (U t f)‖ ^ 2 = ‖U t f‖ ^ 2 at hadd
      linarith [hP_eq t ht, hU_sq f t, sq_nonneg ‖obsProj E (U t f)‖]
    simpa [obsProj_apply_mem hxE] using congrArg (fun g : L2V (Fin d → ℤ) ↦ g x)
      (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  refine ⟨(T - ‖K_T‖)⁻¹, inv_pos.mpr (sub_pos.mpr hK_norm_lt), fun f ↦ ?_⟩
  have hid : ∫ t in (0 : ℝ)..T, ‖obsProj E (U t f)‖ ^ 2 = T * ‖f‖ ^ 2 - (⟪K_T f, f⟫_ℂ).re := by
    rw [show (fun t : ℝ ↦ ‖obsProj E (U t f)‖ ^ 2) = fun t : ℝ ↦ ‖f‖ ^ 2 - ‖P_F (U t f)‖ ^ 2 from
        funext fun t ↦ by
          have hadd := norm_obsProj_sq_add_compl E (U t f)
          change ‖obsProj E (U t f)‖ ^ 2 + ‖P_F (U t f)‖ ^ 2 = ‖U t f‖ ^ 2 at hadd
          linarith [hU_sq f t],
      intervalIntegral.integral_sub (f := fun _ : ℝ ↦ ‖f‖ ^ 2) (g := fun t : ℝ ↦ ‖P_F (U t f)‖ ^ 2)
        (intervalIntegrable_const (μ := volume)) ((hcont_P f).intervalIntegrable (μ := volume) 0 T),
      hK_re f]; simp
  have hre_bd : (⟪K_T f, f⟫_ℂ).re ≤ ‖K_T‖ * ‖f‖ ^ 2 := (Complex.re_le_norm _).trans <|
    (norm_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_right (K_T.le_opNorm f) (norm_nonneg f)).trans_eq (by ring)
  have hlow : (T - ‖K_T‖) * ‖f‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖obsProj E (schrodingerEvo (latticeGraph d)
        (boundedDegree_latticeGraph d) V_pot hV t f)‖ ^ 2 := by
    rw [show (fun t : ℝ ↦ ‖obsProj E (schrodingerEvo (latticeGraph d)
        (boundedDegree_latticeGraph d) V_pot hV t f)‖ ^ 2) =
        fun t : ℝ ↦ ‖obsProj E (U t f)‖ ^ 2 from
      funext fun t ↦ by rw [schrodingerEvo_eq_schrodingerCLM], hid]; linarith
  have hinv := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr (sub_pos.mpr hK_norm_lt).le)
  rwa [← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hK_norm_lt).ne', one_mul] at hinv

end ExteriorObservabilityZd

end Papers.arxiv_2511_10358

end
