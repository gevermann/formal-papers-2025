module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangsu Lee, "Adaptively Secure Distributed
   Broadcast Encryption with Linear-Size Public Parameters", arXiv:2505.17527,
   https://arxiv.org/abs/2505.17527. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17527.SemiStaticHybrids
public import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.UniversalHash
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semi-Static Security Proof for `DBE_SS` (Section 5.2)

This module completes the proof of Theorem `thm:dbe-ss-sec` (`main.tex:788-1095`) of Kwangsu Lee,
*Adaptively Secure Distributed Broadcast Encryption with Linear-Size Public Parameters*
(`arXiv:2505.17527`), proving Lemmas `lem:dbe-ss-h0-h1`, `lem:dbe-ss-g3-g4`, `lem:dbe-ss-g4-g5`,
and combining all hybrid transitions into both the concrete and asymptotic forms of Theorem 1.

## Main definitions

* `Papers.arxiv_2505_17527.gsdReduction`, `gsdAvgReduction`: explicit single-hop and uniformly
  averaged GSD reductions (`lem:dbe-ss-h0-h1`).
* `Papers.arxiv_2505_17527.AsymptoticDBEParams`: asymptotic parameter family for `DBE_SS`.

## Main results

* `Papers.arxiv_2505_17527.advantage_ssHybrid0_ssHybrid1_le` and
  `advantage_ssGame2_ssGame3_le_gsdAvg`: Lemma `lem:dbe-ss-h0-h1` and the `2L`-hop average bound.
* `Papers.arxiv_2505_17527.advantage_ssGame3_ssGame4_le`: Lemma `lem:dbe-ss-g3-g4` (shifted
  Vandermonde bijection with explicit `L (2L + 1) / p₂` bound).
* `Papers.arxiv_2505_17527.advantage_ssGame4_ssGame5_le`, `ssGame5_eq_uniform`, and
  `guessingAdvantage_ssGame5`: Lemma `lem:dbe-ss-g4-g5` (Leftover Hash Lemma with explicit
  `1 / p₂ + √(2^λ / p₂) / 2` bound).
* `Papers.arxiv_2505_17527.dbeSS_semiStaticAdvantage_le` and `dbeSS_semiStaticallySecure`:
  Theorem `thm:dbe-ss-sec` in concrete and asymptotic forms.
-/

public section

namespace Papers.arxiv_2505_17527

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal Cslib.Probability.PMF

/-! ### Lemma `lem:dbe-ss-h0-h1`: `H_{η, 0} → H_{η, 1}` via GSD (`main.tex:967-1013`) -/

/-- Explicit single-hop GSD reduction `B_η` from a semi-static adversary `A`
(`lem:dbe-ss-h0-h1`, `main.tex:975-1007`). -/
@[expose] noncomputable def gsdReduction (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (η : ℕ) (A : SemiStaticAdversary (dbeSS BG L hL H)) : GSDDistinguisher BG := fun inst ↦
  BG.uniformZN.bind fun α ↦
  (sampleFin (fun _ : Fin η ↦ BG.uniformZN)).bind fun r' ↦
  (sampleFin (fun _ : Fin η ↦ BG.uniformZN)).bind fun a' ↦
  (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y' ↦
  (PMF.uniformOfFintype H.Seed).bind fun seed ↦
  let UL : Fin (2 * L) → BG.G := fun m ↦
    BG.gpow inst.Z (α ^ (m.val + 1)) *
      BG.gpow inst.T₂ (∑ j : Fin η, r' j * a' j ^ (m.val + 1)) * Y' m
  dbeSSSimCore BG hL H A α UL seed inst.T₁
    (PMF.pure (H.hash seed (BG.e inst.T₁ (UL (omittedIdx hL)))))

/-- Uniformly averaged `2L`-hop GSD reduction `B_avg` (independent of security parameter / best
hop), used for asymptotic Theorem `thm:dbe-ss-sec`. -/
@[expose] noncomputable def gsdAvgReduction (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) : GSDDistinguisher BG := fun inst ↦
  have : Nonempty (Fin (2 * L)) := ⟨⟨0, by omega⟩⟩
  (PMF.uniformOfFintype (Fin (2 * L))).bind fun η ↦
    gsdReduction BG hL H η.val A inst

/-- Shared algebraic core for `gsdGame0` and `gsdGame1`: when `R₂ = g₂^{ρ₂}` with `ρ₂ ≠ 0`,
`gsdReduction η` simulates `H_{η, 0}` (for `ρ₃ = 0`) and `H_{η, 1}` (for uniform `ρ₃`) exactly. -/
private theorem gsdReduction_core_eq (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (η : ℕ) (A : SemiStaticAdversary (dbeSS BG L hL H))
    {ρ₂ : ZMod BG.p₂} (hρ₂ : ρ₂ ≠ 0) (ρ₃ : ZMod BG.p₂)
    {X₁ X₂ R₁ Y₁ Y₂ : BG.G} (hY₁ : Y₁ ∈ BG.Gp₃) (hY₂ : Y₂ ∈ BG.Gp₃) :
    gsdReduction BG hL H η A ⟨BG.g₁, BG.g₃, X₁ * R₁, BG.g₂ ^ ρ₂.val * Y₁,
      X₂ * BG.g₂ ^ ρ₃.val * Y₂⟩ =
    BG.uniformZN.bind fun α ↦
    (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
    (PMF.uniformOfFintype H.Seed).bind fun seed ↦
    (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun r ↦
    (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
    let UL : Fin (2 * L) → BG.G := fun m ↦
      BG.gpow X₂ (α ^ (m.val + 1)) *
        BG.g₂ ^ (ρ₃ * BG.crt₂ α ^ (m.val + 1) + ∑ j : Fin η, r j * a j ^ (m.val + 1)).val * Y m
    dbeSSSimCore BG hL H A α UL seed (X₁ * R₁)
      (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL))))) := by
  have : Fact BG.p₂.Prime := ⟨BG.prime_p₂⟩
  dsimp only [gsdReduction]
  refine pmf_bind_congr_support BG.uniformZN fun α _ ↦ ?_
  have hY_absorb : ∀ (r' a' : Fin η → ZMod BG.N),
      (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind (fun Y' ↦
        (PMF.uniformOfFintype H.Seed).bind fun seed ↦
        let UL : Fin (2 * L) → BG.G := fun m ↦
          BG.gpow (X₂ * BG.g₂ ^ ρ₃.val * Y₂) (α ^ (m.val + 1)) *
            BG.gpow (BG.g₂ ^ ρ₂.val * Y₁) (∑ j : Fin η, r' j * a' j ^ (m.val + 1)) * Y' m
        dbeSSSimCore BG hL H A α UL seed (X₁ * R₁)
          (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL)))))) =
      (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind (fun Y ↦
        (PMF.uniformOfFintype H.Seed).bind fun seed ↦
        let UL : Fin (2 * L) → BG.G := fun m ↦
          BG.gpow X₂ (α ^ (m.val + 1)) *
            BG.g₂ ^ (ρ₃ * BG.crt₂ α ^ (m.val + 1) +
              ∑ j : Fin η, (ρ₂ * BG.crt₂ (r' j)) * BG.crt₂ (a' j) ^ (m.val + 1)).val * Y m
        dbeSSSimCore BG hL H A α UL seed (X₁ * R₁)
          (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL)))))) := by
    intro r' a'
    let g3fac : Fin (2 * L) → BG.G := fun m ↦
      BG.gpow Y₂ (α ^ (m.val + 1)) * BG.gpow Y₁ (∑ j : Fin η, r' j * a' j ^ (m.val + 1))
    have hg3_mem : ∀ m, g3fac m ∈ BG.Gp₃ := fun m ↦
      Subgroup.mul_mem BG.Gp₃ (BG.gpow_mem_Gp₃ hY₂ _) (BG.gpow_mem_Gp₃ hY₁ _)
    have hY_eq : (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).map
        (fun Y' m ↦ g3fac m * Y' m) = sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃) := by
      rw [sampleFin_map_pointwise]
      congr 1; funext m
      exact BG.map_mul_uniformGp₃ (hg3_mem m)
    conv_rhs => rw [← hY_eq, PMF.bind_map]
    congr 1; funext Y'
    congr 1; funext seed
    have hUL_eq : ∀ m : Fin (2 * L),
        BG.gpow (X₂ * BG.g₂ ^ ρ₃.val * Y₂) (α ^ (m.val + 1)) *
          BG.gpow (BG.g₂ ^ ρ₂.val * Y₁) (∑ j : Fin η, r' j * a' j ^ (m.val + 1)) * Y' m =
        BG.gpow X₂ (α ^ (m.val + 1)) *
          BG.g₂ ^ (ρ₃ * BG.crt₂ α ^ (m.val + 1) +
            ∑ j : Fin η, (ρ₂ * BG.crt₂ (r' j)) * BG.crt₂ (a' j) ^ (m.val + 1)).val *
          (g3fac m * Y' m) := by
      intro m
      dsimp only [g3fac]
      rw [BG.mul_gpow, BG.mul_gpow, BG.mul_gpow, gpow_pow_g₂, gpow_pow_g₂, map_pow, map_sum]
      have hsum_mul : ρ₂ * ∑ j : Fin η, BG.crt₂ (r' j * a' j ^ (m.val + 1)) =
          ∑ j : Fin η, (ρ₂ * BG.crt₂ (r' j)) * BG.crt₂ (a' j) ^ (m.val + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, map_pow, mul_assoc]
      rw [hsum_mul, ← pow_g₂_mul_pow_g₂ BG (ρ₃ * BG.crt₂ α ^ (m.val + 1))]
      ac_rfl
    dsimp only [Function.comp_def]
    simp_rw [hUL_eq]
  simp_rw [hY_absorb]
  have hr'_map : (sampleFin (fun _ : Fin η ↦ BG.uniformZN)).map
      (fun r' j ↦ ρ₂ * BG.crt₂ (r' j)) =
      sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂)) := by
    rw [sampleFin_map_pointwise (fun _ : Fin η ↦ BG.uniformZN) (fun _ x ↦ ρ₂ * BG.crt₂ x)]
    congr 1; funext _
    rw [show (fun x : ZMod BG.N ↦ ρ₂ * BG.crt₂ x) = (fun y : ZMod BG.p₂ ↦ ρ₂ * y) ∘ BG.crt₂
      from rfl, ← PMF.map_comp, map_crt₂_uniformZN]
    exact PMF.uniformOfFintype_map_equiv (Equiv.mulLeft₀ ρ₂ hρ₂)
  have ha'_map : (sampleFin (fun _ : Fin η ↦ BG.uniformZN)).map
      (fun a' j ↦ BG.crt₂ (a' j)) =
      sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂)) := by
    rw [sampleFin_map_pointwise (fun _ : Fin η ↦ BG.uniformZN) (fun _ x ↦ BG.crt₂ x)]
    congr 1; funext _
    exact map_crt₂_uniformZN BG
  have hstep1 : ∀ (r' : Fin η → ZMod BG.N),
      ((sampleFin (fun _ : Fin η ↦ BG.uniformZN)).bind fun a' ↦
        (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
        (PMF.uniformOfFintype H.Seed).bind fun seed ↦
        let UL : Fin (2 * L) → BG.G := fun m ↦
          BG.gpow X₂ (α ^ (m.val + 1)) *
            BG.g₂ ^ (ρ₃ * BG.crt₂ α ^ (m.val + 1) +
              ∑ j : Fin η, (ρ₂ * BG.crt₂ (r' j)) * BG.crt₂ (a' j) ^ (m.val + 1)).val * Y m
        dbeSSSimCore BG hL H A α UL seed (X₁ * R₁)
          (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL)))))) =
      (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
        (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
        (PMF.uniformOfFintype H.Seed).bind fun seed ↦
        let UL : Fin (2 * L) → BG.G := fun m ↦
          BG.gpow X₂ (α ^ (m.val + 1)) *
            BG.g₂ ^ (ρ₃ * BG.crt₂ α ^ (m.val + 1) +
              ∑ j : Fin η, (ρ₂ * BG.crt₂ (r' j)) * a j ^ (m.val + 1)).val * Y m
        dbeSSSimCore BG hL H A α UL seed (X₁ * R₁)
          (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL))))) := by
    intro r'
    conv_rhs => rw [← ha'_map, PMF.bind_map]
    rfl
  simp_rw [hstep1]
  have hstep2 :
      ((sampleFin (fun _ : Fin η ↦ BG.uniformZN)).bind fun r' ↦
        (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
        (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
        (PMF.uniformOfFintype H.Seed).bind fun seed ↦
        let UL : Fin (2 * L) → BG.G := fun m ↦
          BG.gpow X₂ (α ^ (m.val + 1)) *
            BG.g₂ ^ (ρ₃ * BG.crt₂ α ^ (m.val + 1) +
              ∑ j : Fin η, (ρ₂ * BG.crt₂ (r' j)) * a j ^ (m.val + 1)).val * Y m
        dbeSSSimCore BG hL H A α UL seed (X₁ * R₁)
          (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL)))))) =
      (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun r ↦
        (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
        (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
        (PMF.uniformOfFintype H.Seed).bind fun seed ↦
        let UL : Fin (2 * L) → BG.G := fun m ↦
          BG.gpow X₂ (α ^ (m.val + 1)) *
            BG.g₂ ^ (ρ₃ * BG.crt₂ α ^ (m.val + 1) +
              ∑ j : Fin η, r j * a j ^ (m.val + 1)).val * Y m
        dbeSSSimCore BG hL H A α UL seed (X₁ * R₁)
          (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL))))) := by
    conv_rhs =>
      arg 1
      rw [← hr'_map]
    rw [PMF.bind_map]
    rfl
  rw [hstep2]
  have hcomm_ra : ∀ {γ : Type} (μ : PMF γ) (f : γ → (Fin η → ZMod BG.p₂) →
      (Fin η → ZMod BG.p₂) → Game),
      ((sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun r ↦
        (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
          μ.bind fun x ↦ f x r a) =
      μ.bind fun x ↦
        (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun r ↦
        (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦ f x r a := by
    intro γ μ f
    calc
      _ = (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun r ↦
            μ.bind fun x ↦
            (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
              f x r a := by
        congr 1; funext r
        exact PMF.bind_comm (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))) μ _
      _ = _ := PMF.bind_comm (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))) μ _
  rw [hcomm_ra (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃))]
  congr 1; funext Y
  rw [hcomm_ra (PMF.uniformOfFintype H.Seed)]

/-- Distance between `gsdGame0 (gsdReduction η)` and `H_{η, 0}` is at most `1 / p₂` (the
probability that `R₂ = 1` in the GSD instance). -/
theorem advantage_gsdGame0_ssHybrid0_le (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (η : ℕ) (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    Game.advantage (gsdGame0 BG (gsdReduction BG hL H η A)) (ssHybrid0 BG hL H η A) ≤
      (BG.p₂ : ℝ≥0)⁻¹ := by
  have hlhs : gsdGame0 BG (gsdReduction BG hL H η A) =
      (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun ρ₂ ↦
        BG.uniformGp₁.bind fun X₁ ↦
        BG.uniformGp₁.bind fun X₂ ↦
        BG.uniformGp₂.bind fun R₁ ↦
        BG.uniformGp₃.bind fun Y₁ ↦
        BG.uniformGp₃.bind fun Y₂ ↦
          gsdReduction BG hL H η A ⟨BG.g₁, BG.g₃, X₁ * R₁, BG.g₂ ^ ρ₂.val * Y₁, X₂ * Y₂⟩ := by
    rw [gsdGame0_eq_bind]
    conv_lhs =>
      arg 2; ext X₁; arg 2; ext X₂; arg 2; ext R₁
      rw [BG.uniformGp₂_eq_map_pow]
      simp only [PMF.bind_map, Function.comp_def]
    conv_lhs =>
      arg 2; ext X₁; arg 2; ext X₂
      rw [PMF.bind_comm BG.uniformGp₂ (PMF.uniformOfFintype (ZMod BG.p₂))]
    conv_lhs =>
      arg 2; ext X₁
      rw [PMF.bind_comm BG.uniformGp₁ (PMF.uniformOfFintype (ZMod BG.p₂))]
    rw [PMF.bind_comm BG.uniformGp₁ (PMF.uniformOfFintype (ZMod BG.p₂))]
  rw [hlhs]
  have hrhs : ssHybrid0 BG hL H η A =
      (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun _ ↦ ssHybrid0 BG hL H η A :=
    (PMF.bind_const _ _).symm
  rw [hrhs]
  refine (advantage_bind_le_bad_add (PMF.uniformOfFintype (ZMod BG.p₂))
    (fun ρ₂ ↦ ρ₂ ≠ 0) _ (fun _ ↦ ssHybrid0 BG hL H η A) 0 fun ρ₂ hρ₂ ↦ ?_).trans ?_
  · have heq : (BG.uniformGp₁.bind fun X₁ ↦ BG.uniformGp₁.bind fun X₂ ↦
        BG.uniformGp₂.bind fun R₁ ↦ BG.uniformGp₃.bind fun Y₁ ↦ BG.uniformGp₃.bind fun Y₂ ↦
          gsdReduction BG hL H η A ⟨BG.g₁, BG.g₃, X₁ * R₁, BG.g₂ ^ ρ₂.val * Y₁, X₂ * Y₂⟩) =
        ssHybrid0 BG hL H η A := by
      have hclean : (BG.uniformGp₁.bind fun X₁ ↦ BG.uniformGp₁.bind fun X₂ ↦
          BG.uniformGp₂.bind fun R₁ ↦ BG.uniformGp₃.bind fun Y₁ ↦ BG.uniformGp₃.bind fun Y₂ ↦
            gsdReduction BG hL H η A ⟨BG.g₁, BG.g₃, X₁ * R₁, BG.g₂ ^ ρ₂.val * Y₁, X₂ * Y₂⟩) =
          BG.uniformGp₁.bind fun X₁ ↦ BG.uniformGp₁.bind fun X₂ ↦ BG.uniformGp₂.bind fun R₁ ↦
          BG.uniformZN.bind fun α ↦
          (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
          (PMF.uniformOfFintype H.Seed).bind fun seed ↦
          (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun r ↦
          (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
          let UL : Fin (2 * L) → BG.G := fun m ↦
            BG.gpow X₂ (α ^ (m.val + 1)) * BG.g₂ ^ (∑ j : Fin η, r j * a j ^ (m.val + 1)).val * Y m
          dbeSSSimCore BG hL H A α UL seed (X₁ * R₁)
            (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL))))) := by
        refine pmf_bind_congr_support BG.uniformGp₁ fun X₁ _ ↦ ?_
        refine pmf_bind_congr_support BG.uniformGp₁ fun X₂ _ ↦ ?_
        refine pmf_bind_congr_support BG.uniformGp₂ fun R₁ _ ↦ ?_
        calc
          _ = BG.uniformGp₃.bind fun _ ↦ BG.uniformGp₃.bind fun _ ↦
                BG.uniformZN.bind fun α ↦
                (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
                (PMF.uniformOfFintype H.Seed).bind fun seed ↦
                (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun r ↦
                (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
                let UL : Fin (2 * L) → BG.G := fun m ↦
                  BG.gpow X₂ (α ^ (m.val + 1)) *
                    BG.g₂ ^ (∑ j : Fin η, r j * a j ^ (m.val + 1)).val * Y m
                dbeSSSimCore BG hL H A α UL seed (X₁ * R₁)
                  (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL))))) := by
            refine pmf_bind_congr_support BG.uniformGp₃ fun Y₁ hY₁ ↦ ?_
            refine pmf_bind_congr_support BG.uniformGp₃ fun Y₂ hY₂ ↦ ?_
            have hc := gsdReduction_core_eq BG hL H η A hρ₂ 0
              (BG.mem_Gp₃_of_mem_support_uniformGp₃ hY₁)
              (BG.mem_Gp₃_of_mem_support_uniformGp₃ hY₂) (X₁ := X₁) (X₂ := X₂) (R₁ := R₁)
            simpa only [ZMod.val_zero, pow_zero, mul_one, zero_mul, zero_add] using hc
          _ = _ := by simp only [PMF.bind_const]
      rw [hclean, ssHybrid0_eq_bind]
      conv_lhs =>
        arg 2; ext X₁; arg 2; ext X₂
        rw [PMF.bind_comm BG.uniformGp₂ BG.uniformZN]
        arg 2; ext α
        rw [PMF.bind_comm BG.uniformGp₂ (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃))]
        arg 2; ext Y
        rw [PMF.bind_comm BG.uniformGp₂ (PMF.uniformOfFintype H.Seed)]
      conv_lhs =>
        arg 2; ext X₁
        rw [PMF.bind_comm BG.uniformGp₁ BG.uniformZN]
      rw [PMF.bind_comm BG.uniformGp₁ BG.uniformZN]
      congr 1; funext α
      rw [PMF.bind_comm BG.uniformGp₁ BG.uniformGp₁]
      congr 1; funext u
      rw [PMF.bind_comm BG.uniformGp₁ (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃))]
      congr 1; funext Y
      rw [PMF.bind_comm BG.uniformGp₁ (PMF.uniformOfFintype H.Seed)]
    rw [heq, Game.advantage_self]
  · rw [add_zero, succProbability_uniform_decide]
    have hcard : (Finset.univ.filter fun ρ₂ : ZMod BG.p₂ ↦ ¬ ρ₂ ≠ 0).card = 1 := by
      simp [Finset.filter_eq']
    rw [hcard, ZMod.card, Nat.cast_one, one_div]

/-- Distance between `gsdGame1 (gsdReduction η)` and `H_{η, 1}` is at most `1 / p₂`. -/
theorem advantage_gsdGame1_ssHybrid1_le (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (η : ℕ) (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    Game.advantage (gsdGame1 BG (gsdReduction BG hL H η A)) (ssHybrid1 BG hL H η A) ≤
      (BG.p₂ : ℝ≥0)⁻¹ := by
  have hlhs : gsdGame1 BG (gsdReduction BG hL H η A) =
      (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun ρ₂ ↦
        BG.uniformGp₁.bind fun X₁ ↦
        BG.uniformGp₁.bind fun X₂ ↦
        BG.uniformGp₂.bind fun R₁ ↦
        (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun ρ₃ ↦
        BG.uniformGp₃.bind fun Y₁ ↦
        BG.uniformGp₃.bind fun Y₂ ↦
          gsdReduction BG hL H η A
            ⟨BG.g₁, BG.g₃, X₁ * R₁, BG.g₂ ^ ρ₂.val * Y₁, X₂ * BG.g₂ ^ ρ₃.val * Y₂⟩ := by
    rw [gsdGame1_eq_bind]
    conv_lhs =>
      arg 2; ext X₁; arg 2; ext X₂; arg 2; ext R₁
      rw [BG.uniformGp₂_eq_map_pow]
      simp only [PMF.bind_map, Function.comp_def]
    conv_lhs =>
      arg 2; ext X₁; arg 2; ext X₂
      rw [PMF.bind_comm BG.uniformGp₂ (PMF.uniformOfFintype (ZMod BG.p₂))]
    conv_lhs =>
      arg 2; ext X₁
      rw [PMF.bind_comm BG.uniformGp₁ (PMF.uniformOfFintype (ZMod BG.p₂))]
    rw [PMF.bind_comm BG.uniformGp₁ (PMF.uniformOfFintype (ZMod BG.p₂))]
  rw [hlhs]
  have hrhs : ssHybrid1 BG hL H η A =
      (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun _ ↦ ssHybrid1 BG hL H η A :=
    (PMF.bind_const _ _).symm
  rw [hrhs]
  refine (advantage_bind_le_bad_add (PMF.uniformOfFintype (ZMod BG.p₂))
    (fun ρ₂ ↦ ρ₂ ≠ 0) _ (fun _ ↦ ssHybrid1 BG hL H η A) 0 fun ρ₂ hρ₂ ↦ ?_).trans ?_
  · have heq : (BG.uniformGp₁.bind fun X₁ ↦ BG.uniformGp₁.bind fun X₂ ↦
        BG.uniformGp₂.bind fun R₁ ↦ (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun ρ₃ ↦
        BG.uniformGp₃.bind fun Y₁ ↦ BG.uniformGp₃.bind fun Y₂ ↦
          gsdReduction BG hL H η A
            ⟨BG.g₁, BG.g₃, X₁ * R₁, BG.g₂ ^ ρ₂.val * Y₁, X₂ * BG.g₂ ^ ρ₃.val * Y₂⟩) =
        ssHybrid1 BG hL H η A := by
      have hclean : (BG.uniformGp₁.bind fun X₁ ↦ BG.uniformGp₁.bind fun X₂ ↦
          BG.uniformGp₂.bind fun R₁ ↦ (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun ρ₃ ↦
          BG.uniformGp₃.bind fun Y₁ ↦ BG.uniformGp₃.bind fun Y₂ ↦
            gsdReduction BG hL H η A
              ⟨BG.g₁, BG.g₃, X₁ * R₁, BG.g₂ ^ ρ₂.val * Y₁, X₂ * BG.g₂ ^ ρ₃.val * Y₂⟩) =
          BG.uniformGp₁.bind fun X₁ ↦ BG.uniformGp₁.bind fun X₂ ↦ BG.uniformGp₂.bind fun R₁ ↦
          (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun ρ₃ ↦
          BG.uniformZN.bind fun α ↦
          (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
          (PMF.uniformOfFintype H.Seed).bind fun seed ↦
          (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun r ↦
          (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
          let UL : Fin (2 * L) → BG.G := fun m ↦
            BG.gpow X₂ (α ^ (m.val + 1)) *
              BG.g₂ ^ (ρ₃ * BG.crt₂ α ^ (m.val + 1) +
                ∑ j : Fin η, r j * a j ^ (m.val + 1)).val * Y m
          dbeSSSimCore BG hL H A α UL seed (X₁ * R₁)
            (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL))))) := by
        refine pmf_bind_congr_support BG.uniformGp₁ fun X₁ _ ↦ ?_
        refine pmf_bind_congr_support BG.uniformGp₁ fun X₂ _ ↦ ?_
        refine pmf_bind_congr_support BG.uniformGp₂ fun R₁ _ ↦ ?_
        refine pmf_bind_congr_support (PMF.uniformOfFintype (ZMod BG.p₂)) fun ρ₃ _ ↦ ?_
        calc
          _ = BG.uniformGp₃.bind fun _ ↦ BG.uniformGp₃.bind fun _ ↦
                BG.uniformZN.bind fun α ↦
                (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
                (PMF.uniformOfFintype H.Seed).bind fun seed ↦
                (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun r ↦
                (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
                let UL : Fin (2 * L) → BG.G := fun m ↦
                  BG.gpow X₂ (α ^ (m.val + 1)) *
                    BG.g₂ ^ (ρ₃ * BG.crt₂ α ^ (m.val + 1) +
                      ∑ j : Fin η, r j * a j ^ (m.val + 1)).val * Y m
                dbeSSSimCore BG hL H A α UL seed (X₁ * R₁)
                  (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL))))) := by
            refine pmf_bind_congr_support BG.uniformGp₃ fun Y₁ hY₁ ↦ ?_
            refine pmf_bind_congr_support BG.uniformGp₃ fun Y₂ hY₂ ↦ ?_
            exact gsdReduction_core_eq BG hL H η A hρ₂ ρ₃
              (BG.mem_Gp₃_of_mem_support_uniformGp₃ hY₁)
              (BG.mem_Gp₃_of_mem_support_uniformGp₃ hY₂)
          _ = _ := by simp only [PMF.bind_const]
      rw [hclean, ssHybrid1_eq_bind]
      conv_lhs =>
        arg 2; ext X₁; arg 2; ext X₂; arg 2; ext R₁
        rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod BG.p₂)) BG.uniformZN]
        arg 2; ext α
        rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod BG.p₂))
          (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃))]
        arg 2; ext Y
        rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod BG.p₂)) (PMF.uniformOfFintype H.Seed)]
        arg 2; ext seed
        rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod BG.p₂))
          (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂)))]
        arg 2; ext r
        rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod BG.p₂))
          (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂)))]
      conv_lhs =>
        arg 2; ext X₁; arg 2; ext X₂
        rw [PMF.bind_comm BG.uniformGp₂ BG.uniformZN]
        arg 2; ext α
        rw [PMF.bind_comm BG.uniformGp₂ (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃))]
        arg 2; ext Y
        rw [PMF.bind_comm BG.uniformGp₂ (PMF.uniformOfFintype H.Seed)]
      conv_lhs =>
        arg 2; ext X₁
        rw [PMF.bind_comm BG.uniformGp₁ BG.uniformZN]
      rw [PMF.bind_comm BG.uniformGp₁ BG.uniformZN]
      congr 1; funext α
      rw [PMF.bind_comm BG.uniformGp₁ BG.uniformGp₁]
      congr 1; funext u
      rw [PMF.bind_comm BG.uniformGp₁ (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃))]
      congr 1; funext Y
      rw [PMF.bind_comm BG.uniformGp₁ (PMF.uniformOfFintype H.Seed)]
    rw [heq, Game.advantage_self]
  · rw [add_zero, succProbability_uniform_decide]
    have hcard : (Finset.univ.filter fun ρ₂ : ZMod BG.p₂ ↦ ¬ ρ₂ ≠ 0).card = 1 := by
      simp [Finset.filter_eq']
    rw [hcard, ZMod.card, Nat.cast_one, one_div]

/-- **Lemma `lem:dbe-ss-h0-h1`** (`main.tex:967-1013`): single-hop distinguishing advantage between
`H_{η, 0}` and `H_{η, 1}` is bounded by `Adv^{GSD}(B_η) + 2 / p₂`. -/
theorem advantage_ssHybrid0_ssHybrid1_le (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (η : ℕ) (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    Game.advantage (ssHybrid0 BG hL H η A) (ssHybrid1 BG hL H η A) ≤
      gsdAdvantage BG (gsdReduction BG hL H η A) + 2 * (BG.p₂ : ℝ≥0)⁻¹ := by
  have h1 := advantage_gsdGame0_ssHybrid0_le BG hL H η A
  have h2 := advantage_gsdGame1_ssHybrid1_le BG hL H η A
  rw [Game.advantage_comm] at h1
  have htri := (Game.advantage_triangle _ (gsdGame0 BG (gsdReduction BG hL H η A)) _).trans
    (add_le_add h1 ((Game.advantage_triangle _ (gsdGame1 BG (gsdReduction BG hL H η A)) _).trans
      (add_le_add le_rfl h2)))
  calc
    _ ≤ (BG.p₂ : ℝ≥0)⁻¹ + (gsdAdvantage BG (gsdReduction BG hL H η A) + (BG.p₂ : ℝ≥0)⁻¹) := htri
    _ = gsdAdvantage BG (gsdReduction BG hL H η A) + 2 * (BG.p₂ : ℝ≥0)⁻¹ := by ring

/-- Combined `2L`-hop hybrid bound (`G_2 → G_3`) using the single uniformly averaged GSD reduction
`gsdAvgReduction` (`main.tex:846-857, 875`):
`Adv(G_2, G_3) ≤ 2L · Adv^{GSD}(B_avg) + 4L / p₂`. -/
theorem advantage_ssGame2_ssGame3_le_gsdAvg (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    Game.advantage (ssGame2 BG hL H A) (ssGame3 BG hL H A) ≤
      (2 * L : ℝ≥0) * gsdAdvantage BG (gsdAvgReduction BG hL H A) +
        (4 * L : ℝ≥0) / (BG.p₂ : ℝ≥0) := by
  have : NeZero (2 * L) := ⟨by omega⟩
  have havg := Game.advantage_hybrid_average (fun η ↦ ssHybrid0 BG hL H η A) (2 * L) (2 * L) le_rfl
  rw [ssHybrid0_zero, show ssHybrid0 BG hL H (2 * L) A = ssGame3 BG hL H A from rfl] at havg
  have hlhs_simp : ((PMF.uniformOfFintype (Fin (2 * L))).bind fun i ↦
      if i.val < 2 * L then ssHybrid0 BG hL H i.val A else PMF.pure false) =
      (PMF.uniformOfFintype (Fin (2 * L))).bind fun i ↦ ssHybrid0 BG hL H i.val A := by
    congr 1; funext i; rw [ite_eq_left i.isLt]
  have hrhs_simp : ((PMF.uniformOfFintype (Fin (2 * L))).bind fun i ↦
      if i.val < 2 * L then ssHybrid0 BG hL H (i.val + 1) A else PMF.pure false) =
      (PMF.uniformOfFintype (Fin (2 * L))).bind fun i ↦ ssHybrid1 BG hL H i.val A := by
    congr 1; funext i
    rw [ite_eq_left i.isLt, ← ssHybrid1_eq_ssHybrid0_succ]
  rw [hlhs_simp, hrhs_simp] at havg
  have havg0 : gsdGame0 BG (gsdAvgReduction BG hL H A) =
      (PMF.uniformOfFintype (Fin (2 * L))).bind fun i ↦
        gsdGame0 BG (gsdReduction BG hL H i.val A) := by
    simp_rw [gsdGame0_eq_bind]
    dsimp only [gsdAvgReduction]
    have hcomm : ∀ {γ : Type} (μ : PMF γ) (f : γ → Fin (2 * L) → Game),
        (μ.bind fun x ↦ (PMF.uniformOfFintype (Fin (2 * L))).bind fun i ↦ f x i) =
          (PMF.uniformOfFintype (Fin (2 * L))).bind fun i ↦ μ.bind fun x ↦ f x i :=
      fun μ f ↦ PMF.bind_comm μ (PMF.uniformOfFintype (Fin (2 * L))) f
    simp_rw [hcomm BG.uniformGp₃, hcomm BG.uniformGp₂, hcomm BG.uniformGp₁]
  have havg1 : gsdGame1 BG (gsdAvgReduction BG hL H A) =
      (PMF.uniformOfFintype (Fin (2 * L))).bind fun i ↦
        gsdGame1 BG (gsdReduction BG hL H i.val A) := by
    simp_rw [gsdGame1_eq_bind]
    dsimp only [gsdAvgReduction]
    have hcomm : ∀ {γ : Type} (μ : PMF γ) (f : γ → Fin (2 * L) → Game),
        (μ.bind fun x ↦ (PMF.uniformOfFintype (Fin (2 * L))).bind fun i ↦ f x i) =
          (PMF.uniformOfFintype (Fin (2 * L))).bind fun i ↦ μ.bind fun x ↦ f x i :=
      fun μ f ↦ PMF.bind_comm μ (PMF.uniformOfFintype (Fin (2 * L))) f
    simp_rw [hcomm BG.uniformGp₃, hcomm BG.uniformGp₂, hcomm BG.uniformGp₁]
  have hdist0 : Game.advantage
      ((PMF.uniformOfFintype (Fin (2 * L))).bind fun i ↦ ssHybrid0 BG hL H i.val A)
      (gsdGame0 BG (gsdAvgReduction BG hL H A)) ≤ (BG.p₂ : ℝ≥0)⁻¹ := by
    rw [havg0]
    refine Game.advantage_bind_le_nnreal _ _ _ fun i ↦ ?_
    rw [Game.advantage_comm]
    exact advantage_gsdGame0_ssHybrid0_le BG hL H i.val A
  have hdist1 : Game.advantage
      (gsdGame1 BG (gsdAvgReduction BG hL H A))
      ((PMF.uniformOfFintype (Fin (2 * L))).bind fun i ↦ ssHybrid1 BG hL H i.val A) ≤
      (BG.p₂ : ℝ≥0)⁻¹ := by
    rw [havg1]
    refine Game.advantage_bind_le_nnreal _ _ _ fun i ↦
      advantage_gsdGame1_ssHybrid1_le BG hL H i.val A
  have hmid : Game.advantage
      ((PMF.uniformOfFintype (Fin (2 * L))).bind fun i ↦ ssHybrid0 BG hL H i.val A)
      ((PMF.uniformOfFintype (Fin (2 * L))).bind fun i ↦ ssHybrid1 BG hL H i.val A) ≤
      gsdAdvantage BG (gsdAvgReduction BG hL H A) + 2 * (BG.p₂ : ℝ≥0)⁻¹ := by
    have htri := (Game.advantage_triangle _ (gsdGame0 BG (gsdAvgReduction BG hL H A)) _).trans
      (add_le_add hdist0
        ((Game.advantage_triangle _ (gsdGame1 BG (gsdAvgReduction BG hL H A)) _).trans
          (add_le_add le_rfl hdist1)))
    calc
      _ ≤ (BG.p₂ : ℝ≥0)⁻¹ + (gsdAdvantage BG (gsdAvgReduction BG hL H A) + (BG.p₂ : ℝ≥0)⁻¹) := htri
      _ = gsdAdvantage BG (gsdAvgReduction BG hL H A) + 2 * (BG.p₂ : ℝ≥0)⁻¹ := by ring
  rw [havg]
  calc
    ((2 * L : ℕ) : ℝ≥0) * Game.advantage _ _
      ≤ ((2 * L : ℕ) : ℝ≥0) *
          (gsdAdvantage BG (gsdAvgReduction BG hL H A) + 2 * (BG.p₂ : ℝ≥0)⁻¹) :=
        mul_le_mul_of_nonneg_left hmid zero_le
    _ = (2 * L : ℝ≥0) * gsdAdvantage BG (gsdAvgReduction BG hL H A) +
          (4 * L : ℝ≥0) / (BG.p₂ : ℝ≥0) := by
        push_cast
        rw [div_eq_mul_inv]
        ring

/-! ### Lemma `lem:dbe-ss-g3-g4`: Shifted Vandermonde Bijection (`main.tex:1037-1072`) -/

/-- Shifted Vandermonde linear map `r ↦ (m ↦ ∑ j, r j * a j ^ (m + 1))` over `ZMod p₂`
(`main.tex:1046-1065`). -/
private def shiftedVandermondeMul {p n : ℕ} (a r : Fin n → ZMod p) : Fin n → ZMod p :=
  fun m ↦ ∑ j : Fin n, r j * a j ^ (m.val + 1)

/-- Whenever all `a_j` are nonzero and pairwise distinct in the field `ZMod p` (prime `p`),
`shiftedVandermondeMul a` is a bijection on `Fin n → ZMod p`. -/
private theorem shiftedVandermondeMul_bijective {p n : ℕ} (hp : Nat.Prime p)
    {a : Fin n → ZMod p} (hnz : ∀ j, a j ≠ 0) (hinj : Function.Injective a) :
    Function.Bijective (shiftedVandermondeMul a) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← Finite.injective_iff_bijective]
  intro r₁ r₂ h
  have hzero : ∀ i : Fin n, ∑ j : Fin n, ((r₁ j - r₂ j) * a j) * a j ^ i.val = 0 := by
    intro i
    have hi := congrFun h i
    dsimp only [shiftedVandermondeMul] at hi
    have hsub : (∑ j : Fin n, r₁ j * a j ^ (i.val + 1)) -
        (∑ j : Fin n, r₂ j * a j ^ (i.val + 1)) = 0 := sub_eq_zero.mpr hi
    rw [← Finset.sum_sub_distrib] at hsub
    convert hsub using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ']
    ring
  have hv0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj hzero
  funext j
  have hj := congrFun hv0 j
  dsimp only [Pi.zero_apply] at hj
  exact sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right (hnz j))

/-- Cardinality of `{a : Fin n → F | a j = 0}` is `|F| ^ (n - 1)`. -/
private theorem card_filter_apply_eq_zero {n : ℕ} (F : Type*) [Fintype F]
    [DecidableEq F] [Zero F] (j : Fin n) :
    (Finset.univ.filter fun a : Fin n → F ↦ a j = 0).card = Fintype.card F ^ (n - 1) := by
  let e : {a : Fin n → F // a j = 0} ≃ ({i : Fin n // i ≠ j} → F) :=
    { toFun := fun a i ↦ a.1 i.1
      invFun := fun f ↦ ⟨fun i ↦ if hi : i = j then 0 else f ⟨i, hi⟩, by simp⟩
      left_inv := fun ⟨a, ha⟩ ↦ by
        ext i; dsimp only; split_ifs with hi
        · subst hi; exact ha.symm
        · rfl
      right_inv := fun f ↦ by
        ext ⟨i, hi⟩; simp [hi] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun]
  have hsub : Fintype.card {i : Fin n // i ≠ j} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {x : Fin n // x = j} = 1 := Fintype.card_unique
    rw [h1]
  rw [hsub]

/-- Cardinality of `{a : Fin n → F | a j = a k}` for `j ≠ k` is `|F| ^ (n - 1)`. -/
private theorem card_filter_apply_eq_apply {n : ℕ} (F : Type*) [Fintype F] [DecidableEq F]
    {j k : Fin n} (hjk : j ≠ k) :
    (Finset.univ.filter fun a : Fin n → F ↦ a j = a k).card = Fintype.card F ^ (n - 1) := by
  let e : {a : Fin n → F // a j = a k} ≃ ({i : Fin n // i ≠ k} → F) :=
    { toFun := fun a i ↦ a.1 i.1
      invFun := fun f ↦ ⟨fun i ↦ if hi : i = k then f ⟨j, hjk⟩ else f ⟨i, hi⟩, by simp [hjk]⟩
      left_inv := fun ⟨a, ha⟩ ↦ by
        ext i; dsimp only; split_ifs with hi
        · subst hi; exact ha
        · rfl
      right_inv := fun f ↦ by
        ext ⟨i, hi⟩; simp [hi] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun]
  have hsub : Fintype.card {i : Fin n // i ≠ k} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {x : Fin n // x = k} = 1 := Fintype.card_unique
    rw [h1]
  rw [hsub]

/-- Cardinality of `{(j, k) : Fin n × Fin n | j < k}` is `n * (n - 1) / 2`. -/
private theorem card_fin_lt_pairs (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card = n * (n - 1) / 2 := by
  have hcard : 2 * (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).card := by
    have hdisj : Disjoint
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact lt_asymm h1 h2
    have hunion : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2) =
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) ∪
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt
    have hsym : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1).card =
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    rw [hunion, Finset.card_union_of_disjoint hdisj, hsym, two_mul]
  have hne : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).card = n * (n - 1) := by
    have hcompl : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).card +
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card = n * n := by
      have hdisj : Disjoint
          (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
          (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) := by
        rw [Finset.disjoint_filter]
        intro _ _ h1 h2; exact h1 h2
      have hunion : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2) ∪
          (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) = Finset.univ := by
        ext p; simp [em']
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
    have hdiag : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card = n := by
      refine (Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_).trans
        (by rw [Finset.card_univ, Fintype.card_fin])
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        dsimp only at h
        exact Prod.ext h (h₁.symm.trans (h.trans h₂))
      · intro a _; exact ⟨(a, a), by simp, rfl⟩
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega
  omega

/-- **Lemma `lem:dbe-ss-g3-g4`** (`main.tex:1037-1072`): distinguishing `G_3` from `G_4` has
advantage at most `L (2L + 1) / p₂`. -/
theorem advantage_ssGame3_ssGame4_le (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    Game.advantage (ssGame3 BG hL H A) (ssGame4 BG hL H A) ≤
      ((L * (2 * L + 1) : ℕ) : ℝ≥0) / (BG.p₂ : ℝ≥0) := by
  rw [ssGame3_eq_ssHybrid0, ssHybrid0_eq_bind, ssGame4_eq_bind]
  refine Game.advantage_bind_le_nnreal BG.uniformZN _ _ fun α ↦ ?_
  refine Game.advantage_bind_le_nnreal BG.uniformGp₁ _ _ fun u ↦ ?_
  refine Game.advantage_bind_le_nnreal (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)) _ _
    fun Y ↦ ?_
  refine Game.advantage_bind_le_nnreal (PMF.uniformOfFintype H.Seed) _ _ fun seed ↦ ?_
  refine Game.advantage_bind_le_nnreal BG.uniformGp₁ _ _ fun X₁ ↦ ?_
  refine Game.advantage_bind_le_nnreal BG.uniformGp₂ _ _ fun R₁ ↦ ?_
  rw [PMF.bind_comm (sampleFin (fun _ : Fin (2 * L) ↦ PMF.uniformOfFintype (ZMod BG.p₂)))
    (sampleFin (fun _ : Fin (2 * L) ↦ PMF.uniformOfFintype (ZMod BG.p₂))),
    sampleFin_uniformOfFintype]
  have hrhs_const : ((PMF.uniformOfFintype (Fin (2 * L) → ZMod BG.p₂)).bind fun δ ↦
      let UL : Fin (2 * L) → BG.G := fun m ↦
        BG.gpow u (α ^ (m.val + 1)) * BG.g₂ ^ (δ m).val * Y m
      dbeSSSimCore BG hL H A α UL seed (X₁ * R₁)
        (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL)))))) =
      (PMF.uniformOfFintype (Fin (2 * L) → ZMod BG.p₂)).bind fun _ ↦
        (PMF.uniformOfFintype (Fin (2 * L) → ZMod BG.p₂)).bind fun δ ↦
          let UL : Fin (2 * L) → BG.G := fun m ↦
            BG.gpow u (α ^ (m.val + 1)) * BG.g₂ ^ (δ m).val * Y m
          dbeSSSimCore BG hL H A α UL seed (X₁ * R₁)
            (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL))))) :=
    (PMF.bind_const _ _).symm
  rw [hrhs_const]
  classical
  let good : (Fin (2 * L) → ZMod BG.p₂) → Prop := fun a ↦ (∀ j, a j ≠ 0) ∧ Function.Injective a
  refine (advantage_bind_le_bad_add (PMF.uniformOfFintype (Fin (2 * L) → ZMod BG.p₂))
    good _ _ 0 fun a ha ↦ ?_).trans ?_
  · have hbij := shiftedVandermondeMul_bijective BG.prime_p₂ ha.1 ha.2
    have heq := PMF.uniformOfFintype_bind_bijective hbij (k := fun δ ↦
      let UL : Fin (2 * L) → BG.G := fun m ↦
        BG.gpow u (α ^ (m.val + 1)) * BG.g₂ ^ (δ m).val * Y m
      dbeSSSimCore BG hL H A α UL seed (X₁ * R₁)
        (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL)))))) (fun _ ↦ rfl)
    dsimp only [shiftedVandermondeMul] at heq
    rw [heq, Game.advantage_self]
  · rw [add_zero, succProbability_uniform_decide]
    let Zset : Finset (Fin (2 * L) → ZMod BG.p₂) :=
      Finset.univ.biUnion fun j : Fin (2 * L) ↦ Finset.univ.filter fun a ↦ a j = 0
    let Cset : Finset (Fin (2 * L) → ZMod BG.p₂) :=
      (Finset.univ.filter fun p : Fin (2 * L) × Fin (2 * L) ↦ p.1 < p.2).biUnion
        fun p ↦ Finset.univ.filter fun a ↦ a p.1 = a p.2
    have hsub : (Finset.univ.filter fun a : Fin (2 * L) → ZMod BG.p₂ ↦ ¬ good a) ⊆
        Zset ∪ Cset := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, good, not_and_or, not_forall,
        Classical.not_not] at ha
      rw [Finset.mem_union]
      rcases ha with ⟨j, hj⟩ | hnotinj
      · left
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hj]⟩
      · right
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        obtain ⟨j, k, hjk_eq, hjk_ne⟩ := hnotinj
        rcases lt_or_gt_of_ne hjk_ne with hlt | hgt
        · exact Finset.mem_biUnion.mpr ⟨(j, k), by simp [hlt], by simp [hjk_eq]⟩
        · exact Finset.mem_biUnion.mpr ⟨(k, j), by simp [hgt], by simp [hjk_eq.symm]⟩
    have hZ_card : Zset.card ≤ (2 * L) * BG.p₂ ^ (2 * L - 1) := by
      calc
        Zset.card ≤ ∑ j : Fin (2 * L), (Finset.univ.filter fun a : Fin (2 * L) → ZMod BG.p₂ ↦
            a j = 0).card := Finset.card_biUnion_le
        _ = ∑ _j : Fin (2 * L), BG.p₂ ^ (2 * L - 1) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [card_filter_apply_eq_zero, ZMod.card]
        _ = (2 * L) * BG.p₂ ^ (2 * L - 1) := by simp
    have hC_card : Cset.card ≤ (L * (2 * L - 1)) * BG.p₂ ^ (2 * L - 1) := by
      calc
        Cset.card ≤ ∑ p ∈ (Finset.univ.filter fun p : Fin (2 * L) × Fin (2 * L) ↦ p.1 < p.2),
            (Finset.univ.filter fun a : Fin (2 * L) → ZMod BG.p₂ ↦ a p.1 = a p.2).card :=
          Finset.card_biUnion_le
        _ = ∑ _p ∈ (Finset.univ.filter fun p : Fin (2 * L) × Fin (2 * L) ↦ p.1 < p.2),
            BG.p₂ ^ (2 * L - 1) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [card_filter_apply_eq_apply (ZMod BG.p₂) (ne_of_lt hp), ZMod.card]
        _ = (2 * L * (2 * L - 1) / 2) * BG.p₂ ^ (2 * L - 1) := by
          rw [Finset.sum_const, smul_eq_mul, card_fin_lt_pairs]
        _ = (L * (2 * L - 1)) * BG.p₂ ^ (2 * L - 1) := by
          have hdiv : 2 * L * (2 * L - 1) / 2 = L * (2 * L - 1) := by
            rw [mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]
          rw [hdiv]
    have hcard_le : (Finset.univ.filter fun a : Fin (2 * L) → ZMod BG.p₂ ↦ ¬ good a).card ≤
        (L * (2 * L + 1)) * BG.p₂ ^ (2 * L - 1) := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le Zset Cset)
      have h2 := h1.trans (Nat.add_le_add hZ_card hC_card)
      have h3 : (2 * L) * BG.p₂ ^ (2 * L - 1) + (L * (2 * L - 1)) * BG.p₂ ^ (2 * L - 1) =
          (L * (2 * L + 1)) * BG.p₂ ^ (2 * L - 1) := by
        rw [← add_mul]
        congr 1
        have h2L : 1 ≤ 2 * L := by omega
        zify [h2L]
        ring
      omega
    have htot : Fintype.card (Fin (2 * L) → ZMod BG.p₂) = BG.p₂ * BG.p₂ ^ (2 * L - 1) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [htot]
    have hpow_pos : (0 : ℝ≥0) < (BG.p₂ ^ (2 * L - 1) : ℝ≥0) := by
      exact_mod_cast pow_pos BG.prime_p₂.pos (2 * L - 1)
    have hpow_ne : (BG.p₂ ^ (2 * L - 1) : ℝ≥0) ≠ 0 := ne_of_gt hpow_pos
    rw [Nat.cast_mul, Nat.cast_pow]
    calc
      ((Finset.univ.filter fun a : Fin (2 * L) → ZMod BG.p₂ ↦ ¬ good a).card : ℝ≥0) /
          ((BG.p₂ : ℝ≥0) * (BG.p₂ : ℝ≥0) ^ (2 * L - 1))
        ≤ (((L * (2 * L + 1)) * BG.p₂ ^ (2 * L - 1) : ℕ) : ℝ≥0) /
            ((BG.p₂ : ℝ≥0) * (BG.p₂ : ℝ≥0) ^ (2 * L - 1)) := by
          gcongr
      _ = (((L * (2 * L + 1) : ℕ) : ℝ≥0) * (BG.p₂ : ℝ≥0) ^ (2 * L - 1)) /
            ((BG.p₂ : ℝ≥0) * (BG.p₂ : ℝ≥0) ^ (2 * L - 1)) := by push_cast; rfl
      _ = ((L * (2 * L + 1) : ℕ) : ℝ≥0) / (BG.p₂ : ℝ≥0) :=
          mul_div_mul_right _ _ hpow_ne

/-! ### Lemma `lem:dbe-ss-g4-g5`: Leftover Hash Lemma & Final Game (`main.tex:1074-1095`) -/

/-- In Game `G_5`, `CK₀*` and `CK₁*` are both independent uniform keys, so `G_5` outputs a fair
coin (`main.tex:862-864`). -/
theorem ssGame5_eq_uniform (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    ssGame5 BG hL H A = PMF.uniformOfFintype Bool := by
  simp_rw [ssGame5_eq_bind, dbeSSSimCore_eq_bind]
  have hinner : ∀ (st₂ : A.State₂) (ch : DBESSCiphertextHeader BG),
      ((PMF.uniformOfFintype (BitString secParam)).bind fun ck₀ ↦
        (PMF.uniformOfFintype (BitString secParam)).bind fun ck₁ ↦
        (PMF.uniformOfFintype Bool).bind fun μ ↦
        (A.guess st₂ ch (if μ then ck₁ else ck₀)).map fun μ' ↦ (μ == μ')) =
      PMF.uniformOfFintype Bool := by
    intro st₂ ch
    have hcomm :
        ((PMF.uniformOfFintype (BitString secParam)).bind fun ck₀ ↦
          (PMF.uniformOfFintype (BitString secParam)).bind fun ck₁ ↦
          (PMF.uniformOfFintype Bool).bind fun μ ↦
          (A.guess st₂ ch (if μ then ck₁ else ck₀)).map fun μ' ↦ (μ == μ')) =
        (PMF.uniformOfFintype Bool).bind fun μ ↦
          ((PMF.uniformOfFintype (BitString secParam)).bind fun ck ↦
            A.guess st₂ ch ck).map fun μ' ↦ (μ' == μ) := by
      conv_lhs =>
        arg 2; ext ck₀
        rw [PMF.bind_comm (PMF.uniformOfFintype (BitString secParam)) (PMF.uniformOfFintype Bool)]
      rw [PMF.bind_comm (PMF.uniformOfFintype (BitString secParam)) (PMF.uniformOfFintype Bool)]
      congr 1; funext μ
      cases μ
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_const, PMF.map_bind]
        congr 1; funext ck₀; congr 1; funext μ'; exact Bool.beq_comm
      · simp only [↓reduceIte, PMF.bind_const, PMF.map_bind]
        congr 1; funext ck₁; congr 1; funext μ'; exact Bool.beq_comm
    rw [hcomm]
    exact Game.uniform_bool_bind_map_beq_const _
  simp_rw [hinner, ite_self, PMF.bind_const]

/-- Adversary `A` has zero guessing advantage in Game `G_5` (`main.tex:868-869`). -/
theorem guessingAdvantage_ssGame5 (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    Game.guessingAdvantage (ssGame5 BG hL H A) = 0 := by
  rw [ssGame5_eq_uniform, Game.guessingAdvantage, Game.advantage_self]

/-- **Lemma `lem:dbe-ss-g4-g5`** (`main.tex:1074-1095`): distinguishing `G_4` from `G_5` has
advantage at most `1 / p₂ + √(2^λ / p₂) / 2` via the Leftover Hash Lemma. -/
theorem advantage_ssGame4_ssGame5_le (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    Game.advantage (ssGame4 BG hL H A) (ssGame5 BG hL H A) ≤
      (BG.p₂ : ℝ≥0)⁻¹ + NNReal.sqrt ((2 ^ secParam : ℝ≥0) / (BG.p₂ : ℝ≥0)) / 2 := by
  rw [ssGame4_eq_bind, ssGame5_eq_bind]
  refine Game.advantage_bind_le_nnreal BG.uniformZN _ _ fun α ↦ ?_
  refine Game.advantage_bind_le_of_support BG.uniformGp₁ _ _ fun u hu ↦ ?_
  have hu₁ : u ∈ BG.Gp₁ := BG.mem_Gp₁_of_mem_support_uniformGp₁ hu
  refine Game.advantage_bind_le_of_support
    (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)) _ _ fun Y hYsupp ↦ ?_
  have hY : ∀ m, Y m ∈ BG.Gp₃ := fun m ↦
    BG.mem_Gp₃_of_mem_support_uniformGp₃ ((mem_support_sampleFin_iff _ _).mp hYsupp m)
  have hcomm_seed : ∀ (f : H.Seed → BG.G → BG.G → (Fin (2 * L) → ZMod BG.p₂) → Game),
      ((PMF.uniformOfFintype H.Seed).bind fun seed ↦
        BG.uniformGp₁.bind fun X₁ ↦ BG.uniformGp₂.bind fun R₁ ↦
        (sampleFin (fun _ : Fin (2 * L) ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun δ ↦
          f seed X₁ R₁ δ) =
      BG.uniformGp₁.bind fun X₁ ↦
      (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun c₂ ↦
      (sampleFin (fun _ : Fin (2 * L) ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun δbase ↦
      (PMF.uniformOfFintype H.Seed).bind fun seed ↦
      (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun δL ↦
        f seed X₁ (BG.g₂ ^ c₂.val) (Function.update δbase (omittedIdx hL) δL) := by
    intro f
    calc
      _ = BG.uniformGp₁.bind fun X₁ ↦ (PMF.uniformOfFintype H.Seed).bind fun seed ↦
            BG.uniformGp₂.bind fun R₁ ↦
            (sampleFin (fun _ : Fin (2 * L) ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun δ ↦
              f seed X₁ R₁ δ := PMF.bind_comm (PMF.uniformOfFintype H.Seed) BG.uniformGp₁ _
      _ = BG.uniformGp₁.bind fun X₁ ↦ (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun c₂ ↦
            (PMF.uniformOfFintype H.Seed).bind fun seed ↦
            (sampleFin (fun _ : Fin (2 * L) ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun δ ↦
              f seed X₁ (BG.g₂ ^ c₂.val) δ := by
        congr 1; funext X₁
        conv_lhs =>
          arg 2; ext seed
          rw [BG.uniformGp₂_eq_map_pow]
          simp only [PMF.bind_map, Function.comp_def]
        exact PMF.bind_comm (PMF.uniformOfFintype H.Seed) (PMF.uniformOfFintype (ZMod BG.p₂)) _
      _ = _ := by
        congr 1; funext X₁; congr 1; funext c₂
        conv_lhs =>
          arg 2; ext seed
          rw [← sampleFin_bind_update (fun _ : Fin (2 * L) ↦ PMF.uniformOfFintype (ZMod BG.p₂))
            (omittedIdx hL), PMF.bind_bind]
          simp only [PMF.bind_map, Function.comp_def]
        exact PMF.bind_comm (PMF.uniformOfFintype H.Seed)
          (sampleFin (fun _ : Fin (2 * L) ↦ PMF.uniformOfFintype (ZMod BG.p₂))) _
  rw [hcomm_seed, hcomm_seed]
  refine Game.advantage_bind_le_of_support BG.uniformGp₁ _ _ fun X₁ hX₁ ↦ ?_
  have hX₁₁ : X₁ ∈ BG.Gp₁ := BG.mem_Gp₁_of_mem_support_uniformGp₁ hX₁
  refine (advantage_bind_le_bad_add (PMF.uniformOfFintype (ZMod BG.p₂))
    (fun c₂ ↦ c₂ ≠ 0) _ _ (NNReal.sqrt ((2 ^ secParam : ℝ≥0) / (BG.p₂ : ℝ≥0)) / 2)
    fun c₂ hc₂ ↦ ?_).trans ?_
  · refine Game.advantage_bind_le_nnreal
      (sampleFin (fun _ : Fin (2 * L) ↦ PMF.uniformOfFintype (ZMod BG.p₂))) _ _ fun δbase ↦ ?_
    let UL₀ : Fin (2 * L) → BG.G := fun m ↦
      BG.gpow u (α ^ (m.val + 1)) *
        BG.g₂ ^ (if m = omittedIdx hL then (0 : ZMod BG.p₂) else δbase m).val * Y m
    let K : H.Seed × BitString secParam → Game := fun p ↦
      dbeSSSimCore BG hL H A α UL₀ p.1 (X₁ * BG.g₂ ^ c₂.val) (PMF.pure p.2)
    let φ : ZMod BG.p₂ → BG.GT := fun δL ↦
      BG.e X₁ (BG.gpow u (α ^ ((omittedIdx hL).val + 1))) * BG.e BG.g₂ BG.g₂ ^ (c₂ * δL).val
    let src : PMF BG.GT := (PMF.uniformOfFintype (ZMod BG.p₂)).map φ
    have hUL_congr : ∀ (seed : H.Seed) (δL : ZMod BG.p₂) (dist : PMF (BitString secParam)),
        dbeSSSimCore BG hL H A α
          (fun m ↦ BG.gpow u (α ^ (m.val + 1)) *
            BG.g₂ ^ (Function.update δbase (omittedIdx hL) δL m).val * Y m)
          seed (X₁ * BG.g₂ ^ c₂.val) dist =
        dbeSSSimCore BG hL H A α UL₀ seed (X₁ * BG.g₂ ^ c₂.val) dist := by
      intro seed δL dist
      refine dbeSSSimCore_congr BG hL H A rfl ?_ ?_ seed _ dist
      · intro m hm
        have hm' : m ≠ omittedIdx hL := fun heq ↦ hm (by rw [heq]; rfl)
        simp only [UL₀, Function.update_of_ne hm', hm', ↓reduceIte]
      · have hpair_g₁ : ∀ d₂ : ZMod BG.p₂,
            BG.e BG.g₁ (BG.gpow u (α ^ ((omittedIdx hL).val + 1)) * BG.g₂ ^ d₂.val *
              Y (omittedIdx hL)) = BG.e BG.g₁ (BG.gpow u (α ^ ((omittedIdx hL).val + 1))) := by
          intro d₂
          have hd₂ : BG.g₂ ^ d₂.val ∈ BG.Gp₂ := Subgroup.pow_mem BG.Gp₂ BG.g₂_mem_Gp₂ _
          simp only [map_mul, BG.pairing_orthogonal_p₁_p₂ BG.g₁_mem_Gp₁ hd₂,
            BG.pairing_orthogonal_p₁_p₃ BG.g₁_mem_Gp₁ (hY _), mul_one]
        dsimp only [UL₀]
        simp only [↓reduceIte, Function.update_self]
        rw [hpair_g₁ δL, hpair_g₁ 0]
    have hpair_eq : ∀ δL : ZMod BG.p₂,
        BG.e (X₁ * BG.g₂ ^ c₂.val)
          (BG.gpow u (α ^ ((omittedIdx hL).val + 1)) *
            BG.g₂ ^ (Function.update δbase (omittedIdx hL) δL (omittedIdx hL)).val *
            Y (omittedIdx hL)) = φ δL := by
      intro δL
      simp only [Function.update_self]
      exact pairing_g₁_g₂_g₃ BG hX₁₁ (BG.gpow_mem_Gp₁ hu₁ _) (hY _) c₂ δL
    have hlhs_eq :
        ((PMF.uniformOfFintype H.Seed).bind fun seed ↦
          (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun δL ↦
          let UL : Fin (2 * L) → BG.G := fun m ↦
            BG.gpow u (α ^ (m.val + 1)) *
              BG.g₂ ^ (Function.update δbase (omittedIdx hL) δL m).val * Y m
          dbeSSSimCore BG hL H A α UL seed (X₁ * BG.g₂ ^ c₂.val)
            (PMF.pure (H.hash seed (BG.e (X₁ * BG.g₂ ^ c₂.val) (UL (omittedIdx hL)))))) =
        (seededHash (PMF.uniformOfFintype H.Seed) src H.hash).bind K := by
      simp only [seededHash, src, PMF.bind_bind, PMF.map_comp, PMF.bind_map, Function.comp_def, K]
      congr 1; funext seed; congr 1; funext δL
      rw [hUL_congr, hpair_eq]
    have hrhs_eq :
        ((PMF.uniformOfFintype H.Seed).bind fun seed ↦
          (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun δL ↦
          let UL : Fin (2 * L) → BG.G := fun m ↦
            BG.gpow u (α ^ (m.val + 1)) *
              BG.g₂ ^ (Function.update δbase (omittedIdx hL) δL m).val * Y m
          dbeSSSimCore BG hL H A α UL seed (X₁ * BG.g₂ ^ c₂.val)
            (PMF.uniformOfFintype (BitString secParam))) =
        ((PMF.uniformOfFintype H.Seed).bind fun seed ↦
          (PMF.uniformOfFintype (BitString secParam)).map (seed, ·)).bind K := by
      simp_rw [hUL_congr, PMF.bind_const]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, K]
      congr 1; funext seed
      simp_rw [dbeSSSimCore_eq_bind]
      rw [PMF.bind_comm (PMF.uniformOfFintype (BitString secParam)) A.init]
      congr 1; funext ⟨Stilde, st₁⟩
      rw [PMF.bind_comm (PMF.uniformOfFintype (BitString secParam))
        (sampleFin (fun _ : Fin L ↦ BG.uniformZN))]
      congr 1; funext γ'
      rw [PMF.bind_comm (PMF.uniformOfFintype (BitString secParam))
        (sampleFin (fun _ : Fin L ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃)))]
      congr 1; funext Y'
      rw [PMF.bind_comm (PMF.uniformOfFintype (BitString secParam)) (A.challenge st₁ _ _)]
      congr 1; funext ⟨Sstar, st₂⟩
      by_cases hsub : Sstar ⊆ Stilde
      · simp only [hsub, ↓reduceIte, PMF.pure_bind]
      · simp only [hsub, ↓reduceIte, PMF.bind_const]
    rw [hlhs_eq, hrhs_eq]
    have : Fact BG.p₂.Prime := ⟨BG.prime_p₂⟩
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      dsimp only [φ] at hxy
      exact mul_left_cancel₀ hc₂ (BG.pow_e_g₂_injective (mul_left_cancel hxy))
    have hmass : ∀ x : BG.GT, (src x).toReal ≤ (BG.p₂ : ℝ)⁻¹ := by
      classical
      intro x
      dsimp only [src]
      rw [PMF.map_apply]
      by_cases hx : ∃ d : ZMod BG.p₂, φ d = x
      · obtain ⟨d, rfl⟩ := hx
        rw [tsum_eq_single d]
        · simp [PMF.uniformOfFintype_apply, ZMod.card]
        · intro d' hd'
          rw [ite_eq_right]
          intro heq
          exact hd' (hφ_inj heq.symm)
      · push Not at hx
        simp only [show ∀ d : ZMod BG.p₂, x ≠ φ d from fun d heq ↦ hx d heq.symm, ↓reduceIte,
          tsum_zero, ENNReal.toReal_zero]
        positivity
    have hlhl := H.isTwoUniversal.leftover_hash_of_mass_le src hmass
    rw [← NNReal.coe_le_coe, Game.advantage_eq_nndist, coe_nndist]
    calc
      dist ((seededHash (PMF.uniformOfFintype H.Seed) src H.hash).bind K)
          (((PMF.uniformOfFintype H.Seed).bind fun s ↦
            (PMF.uniformOfFintype (BitString secParam)).map (s, ·)).bind K)
        ≤ dist (seededHash (PMF.uniformOfFintype H.Seed) src H.hash)
            ((PMF.uniformOfFintype H.Seed).bind fun s ↦
              (PMF.uniformOfFintype (BitString secParam)).map (s, ·)) :=
          Cslib.Probability.PMF.dist_bind_le _ _ K
      _ ≤ Real.sqrt ((Fintype.card (BitString secParam) : ℝ) * (BG.p₂ : ℝ)⁻¹) / 2 := hlhl
      _ = ((NNReal.sqrt ((2 ^ secParam : ℝ≥0) / (BG.p₂ : ℝ≥0)) / 2 : ℝ≥0) : ℝ) := by
          have hcard : Fintype.card (BitString secParam) = 2 ^ secParam := by
            change Fintype.card (Fin secParam → Bool) = 2 ^ secParam
            rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          rw [hcard, ← div_eq_mul_inv]
          push_cast
          rfl
  · rw [succProbability_uniform_decide]
    have hcard : (Finset.univ.filter fun c₂ : ZMod BG.p₂ ↦ ¬ c₂ ≠ 0).card = 1 := by
      simp [Finset.filter_eq']
    rw [hcard, ZMod.card, Nat.cast_one, one_div]

/-! ### Theorem `thm:dbe-ss-sec`: Semi-Static Security of `DBE_SS` (`main.tex:788-879`) -/

/-- **Theorem `thm:dbe-ss-sec` (Concrete Security Bound)** (`main.tex:788-879`): the semi-static
advantage of any adversary `A` against `DBE_SS` is bounded by
`Adv^{SD}(B_SD) + 2L · Adv^{GSD}(B_GSD) + (2L^2 + 5L + 1) / p₂ + √(2^λ / p₂) / 2`. -/
theorem dbeSS_semiStaticAdvantage_le (BG : CompositeBilinearGroup) (L : ℕ) (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    semiStaticAdvantage (dbeSS BG L hL H) A ≤
      sdAdvantage BG (sdReduction BG hL H A) +
      (2 * L : ℝ≥0) * gsdAdvantage BG (gsdAvgReduction BG hL H A) +
      ((2 * L ^ 2 + 5 * L + 1 : ℕ) : ℝ≥0) / (BG.p₂ : ℝ≥0) +
      NNReal.sqrt ((2 ^ secParam : ℝ≥0) / (BG.p₂ : ℝ≥0)) / 2 := by
  have h01 : ssGame0 BG hL H A = ssGame1 BG hL H A := ssGame0_eq_ssGame1 BG hL H A
  have h12 : Game.advantage (ssGame1 BG hL H A) (ssGame2 BG hL H A) =
      sdAdvantage BG (sdReduction BG hL H A) := advantage_ssGame1_ssGame2_eq_sdAdvantage BG hL H A
  have h23 := advantage_ssGame2_ssGame3_le_gsdAvg BG hL H A
  have h34 := advantage_ssGame3_ssGame4_le BG hL H A
  have h45 := advantage_ssGame4_ssGame5_le BG hL H A
  have h5 := ssGame5_eq_uniform BG hL H A
  have htri : semiStaticAdvantage (dbeSS BG L hL H) A ≤
      Game.advantage (ssGame1 BG hL H A) (ssGame2 BG hL H A) +
      Game.advantage (ssGame2 BG hL H A) (ssGame3 BG hL H A) +
      Game.advantage (ssGame3 BG hL H A) (ssGame4 BG hL H A) +
      Game.advantage (ssGame4 BG hL H A) (ssGame5 BG hL H A) := by
    change Game.advantage (ssGame0 BG hL H A) (PMF.uniformOfFintype Bool) ≤ _
    rw [h01, ← h5]
    have t1 := Game.advantage_triangle (ssGame1 BG hL H A) (ssGame2 BG hL H A) (ssGame5 BG hL H A)
    have t2 := Game.advantage_triangle (ssGame2 BG hL H A) (ssGame3 BG hL H A) (ssGame5 BG hL H A)
    have t3 := Game.advantage_triangle (ssGame3 BG hL H A) (ssGame4 BG hL H A) (ssGame5 BG hL H A)
    calc
      Game.advantage (ssGame1 BG hL H A) (ssGame5 BG hL H A)
        ≤ Game.advantage (ssGame1 BG hL H A) (ssGame2 BG hL H A) +
          Game.advantage (ssGame2 BG hL H A) (ssGame5 BG hL H A) := t1
      _ ≤ Game.advantage (ssGame1 BG hL H A) (ssGame2 BG hL H A) +
          (Game.advantage (ssGame2 BG hL H A) (ssGame3 BG hL H A) +
            Game.advantage (ssGame3 BG hL H A) (ssGame5 BG hL H A)) :=
          add_le_add le_rfl t2
      _ ≤ Game.advantage (ssGame1 BG hL H A) (ssGame2 BG hL H A) +
          (Game.advantage (ssGame2 BG hL H A) (ssGame3 BG hL H A) +
            (Game.advantage (ssGame3 BG hL H A) (ssGame4 BG hL H A) +
              Game.advantage (ssGame4 BG hL H A) (ssGame5 BG hL H A))) :=
          add_le_add le_rfl (add_le_add le_rfl t3)
      _ = _ := by ring
  calc
    semiStaticAdvantage (dbeSS BG L hL H) A
      ≤ sdAdvantage BG (sdReduction BG hL H A) +
        ((2 * L : ℝ≥0) * gsdAdvantage BG (gsdAvgReduction BG hL H A) +
          (4 * L : ℝ≥0) / (BG.p₂ : ℝ≥0)) +
        ((L * (2 * L + 1) : ℕ) : ℝ≥0) / (BG.p₂ : ℝ≥0) +
        ((BG.p₂ : ℝ≥0)⁻¹ + NNReal.sqrt ((2 ^ secParam : ℝ≥0) / (BG.p₂ : ℝ≥0)) / 2) := by
        rw [← h12]
        exact htri.trans (add_le_add (add_le_add (add_le_add le_rfl h23) h34) h45)
    _ = sdAdvantage BG (sdReduction BG hL H A) +
        (2 * L : ℝ≥0) * gsdAdvantage BG (gsdAvgReduction BG hL H A) +
        ((2 * L ^ 2 + 5 * L + 1 : ℕ) : ℝ≥0) / (BG.p₂ : ℝ≥0) +
        NNReal.sqrt ((2 ^ secParam : ℝ≥0) / (BG.p₂ : ℝ≥0)) / 2 := by
        rw [← one_div (BG.p₂ : ℝ≥0)]
        push_cast
        ring

/-- Asymptotic parameter family for `DBE_SS`: a sequence of composite-order bilinear groups `BG λ`,
polynomially bounded user counts `L λ > 0`, pairwise independent hash families `H λ`, and the
min-entropy / prime-size condition that `2^λ / p₂(λ)` is negligible (so `log₂ p₂(λ) - λ = ω(log λ)`
as required by the Leftover Hash Lemma in `lem:dbe-ss-g4-g5`). -/
structure AsymptoticDBEParams where
  /-- Composite-order bilinear group family indexed by security parameter `λ`. -/
  BG : ℕ → CompositeBilinearGroup
  /-- Number of users `L(λ)`. -/
  L : ℕ → ℕ
  /-- Positivity `0 < L(λ)` for every `λ`. -/
  hL : ∀ n, 0 < L n
  /-- Polynomial bound on the number of users `L(λ)`. -/
  hL_poly : PolynomiallyBounded L
  /-- Pairwise independent hash family `H_λ : G_T → {0, 1}^λ`. -/
  H : ∀ n, PairwiseIndependentHashFamily (BG n).GT (BitString n)
  /-- Negligibility of `2^λ / p₂(λ)` (leftover-hash extraction error). -/
  hEntropy : Negligible (fun n ↦ (2 ^ n : ℝ≥0) / ((BG n).p₂ : ℝ≥0))

/-- **Theorem `thm:dbe-ss-sec` (Asymptotic Semi-Static Security)** (`main.tex:788-791`): if the SD
and GSD assumptions hold for `P.BG` (with respect to adversary classes closed under the explicit
reductions `sdReduction` and `gsdAvgReduction`), then `DBE_SS` is semi-statically secure. -/
theorem dbeSS_semiStaticallySecure (P : AsymptoticDBEParams)
    (AdmissibleSD : (∀ n, SDDistinguisher (P.BG n)) → Prop)
    (AdmissibleGSD : (∀ n, GSDDistinguisher (P.BG n)) → Prop)
    (AdmissibleSS : (∀ n, SemiStaticAdversary (dbeSS (P.BG n) (P.L n) (P.hL n) (P.H n))) → Prop)
    (hSD : SDAssumption P.BG AdmissibleSD)
    (hGSD : GSDAssumption P.BG AdmissibleGSD)
    (hRedSD : ∀ A, AdmissibleSS A →
      AdmissibleSD (fun n ↦ sdReduction (P.BG n) (P.hL n) (P.H n) (A n)))
    (hRedGSD : ∀ A, AdmissibleSS A →
      AdmissibleGSD (fun n ↦ gsdAvgReduction (P.BG n) (P.hL n) (P.H n) (A n))) :
    SemiStaticallySecure P.L (fun n ↦ dbeSS (P.BG n) (P.L n) (P.hL n) (P.H n)) AdmissibleSS := by
  intro A hA
  have hSD_neg : Negligible (fun n ↦
      sdAdvantage (P.BG n) (sdReduction (P.BG n) (P.hL n) (P.H n) (A n))) :=
    hSD _ (hRedSD A hA)
  have hGSD_neg : Negligible (fun n ↦
      gsdAdvantage (P.BG n) (gsdAvgReduction (P.BG n) (P.hL n) (P.H n) (A n))) :=
    hGSD _ (hRedGSD A hA)
  have hinv_p2 : Negligible (fun n ↦ (1 : ℝ≥0) / ((P.BG n).p₂ : ℝ≥0)) := by
    refine negligible_of_le P.hEntropy fun n ↦ ?_
    gcongr
    exact_mod_cast Nat.one_le_two_pow
  have hpoly_2L : PolynomiallyBounded (fun n ↦ 2 * P.L n) := by
    obtain ⟨c, d, hL⟩ := polynomiallyBounded_iff_le.mp P.hL_poly
    refine polynomiallyBounded_iff_le.mpr ⟨2 * c, d, fun n ↦ ?_⟩
    calc
      2 * P.L n ≤ 2 * (c * (n + 1) ^ d) := Nat.mul_le_mul_left 2 (hL n)
      _ = 2 * c * (n + 1) ^ d := by ring
  have hpoly_err : PolynomiallyBounded (fun n ↦ 2 * P.L n ^ 2 + 5 * P.L n + 1) := by
    obtain ⟨c, d, hL⟩ := polynomiallyBounded_iff_le.mp P.hL_poly
    refine polynomiallyBounded_iff_le.mpr ⟨2 * c ^ 2 + 5 * c + 1, 2 * d, fun n ↦ ?_⟩
    have hpow1 : 1 ≤ (n + 1) ^ (2 * d) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hpowd : (n + 1) ^ d ≤ (n + 1) ^ (2 * d) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    have hsq : P.L n ^ 2 ≤ c ^ 2 * (n + 1) ^ (2 * d) := by
      calc
        P.L n ^ 2 ≤ (c * (n + 1) ^ d) ^ 2 := Nat.pow_le_pow_left (hL n) 2
        _ = c ^ 2 * (n + 1) ^ (2 * d) := by rw [mul_pow, ← pow_mul, mul_comm d 2]
    have hlin : P.L n ≤ c * (n + 1) ^ (2 * d) :=
      (hL n).trans (Nat.mul_le_mul_left c hpowd)
    calc
      2 * P.L n ^ 2 + 5 * P.L n + 1
        ≤ 2 * (c ^ 2 * (n + 1) ^ (2 * d)) + 5 * (c * (n + 1) ^ (2 * d)) +
            1 * (n + 1) ^ (2 * d) := by
          omega
      _ = (2 * c ^ 2 + 5 * c + 1) * (n + 1) ^ (2 * d) := by ring
  have hterm2 : Negligible (fun n ↦
      (2 * P.L n : ℝ≥0) *
        gsdAdvantage (P.BG n) (gsdAvgReduction (P.BG n) (P.hL n) (P.H n) (A n))) := by
    have h := hGSD_neg.polynomiallyBounded_mul hpoly_2L
    refine h.congr fun n ↦ ?_
    push_cast; rfl
  have hterm3 : Negligible (fun n ↦
      ((2 * P.L n ^ 2 + 5 * P.L n + 1 : ℕ) : ℝ≥0) / ((P.BG n).p₂ : ℝ≥0)) := by
    have h := hinv_p2.polynomiallyBounded_mul hpoly_err
    refine h.congr fun n ↦ ?_
    rw [mul_one_div]
  have hterm4 : Negligible (fun n ↦
      NNReal.sqrt ((2 ^ n : ℝ≥0) / ((P.BG n).p₂ : ℝ≥0)) / 2) := by
    refine negligible_of_le P.hEntropy.sqrt fun n ↦ ?_
    exact div_le_self zero_le (by norm_num)
  have hsum : Negligible (fun n ↦
      sdAdvantage (P.BG n) (sdReduction (P.BG n) (P.hL n) (P.H n) (A n)) +
      (2 * P.L n : ℝ≥0) *
        gsdAdvantage (P.BG n) (gsdAvgReduction (P.BG n) (P.hL n) (P.H n) (A n)) +
      ((2 * P.L n ^ 2 + 5 * P.L n + 1 : ℕ) : ℝ≥0) / ((P.BG n).p₂ : ℝ≥0) +
      NNReal.sqrt ((2 ^ n : ℝ≥0) / ((P.BG n).p₂ : ℝ≥0)) / 2) :=
    ((hSD_neg.add hterm2).add hterm3).add hterm4
  exact negligible_of_le hsum fun n ↦
    dbeSS_semiStaticAdvantage_le (P.BG n) (P.L n) (P.hL n) (P.H n) (A n)

end Papers.arxiv_2505_17527
