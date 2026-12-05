module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Lower Bounds for Linear
   Operators", arXiv:2509.02730, https://arxiv.org/abs/2509.02730. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2509_02730.Defs
public import Papers.arxiv_2509_02730.InfoTheory
public import Papers.arxiv_2509_02730.MinEntropy
public import Papers.arxiv_2509_02730.RandomProcess
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2509_02730.CombinatorialLemma

/-!
# Low Correlation (`lem:corr`)

This module formalizes Lemma `lem:corr` (`main_proof.tex:203-249`) of *Lower Bounds for Linear
Operators* (`arXiv:2509.02730`), proving that conditioned on `(Z_Alice, Z_{ρ_j}, B_{ρ_j}, E = 1)`,
the conditional mutual information between the target row `M_{ρ_j}` and the input `X` is at most
`2 log₂ |U_ty| / ℓ`.

## Main results

* `lemma_corr` (`lem:corr`, `main_proof.tex:203-249`):
  `I(M_{ρ_j}; X | Z_Alice, Z_{ρ_j}, B_{ρ_j}, E = 1) ≤ 2 log₂ |U_ty| / ℓ`.
-/

public section

namespace Papers.arxiv_2509_02730

open Cslib.Probability.PMF
open scoped ENNReal

section Process

variable {n m ℓ : ℕ} {S : Finset (Fin n → ZMod 2)} {G : Finset (Fin m → S)}
variable {U_ty Msg : Type}

/-! ### Lemma `lem:corr` (Low Correlation, `main_proof.tex:203-249`) -/

/-- **Lemma (`lem:corr`, `main_proof.tex:203-249`)**: Conditioned on `E = true`,
`I(M_{ρ_j}; X | Z_Alice, Z_{ρ_j}, B_{ρ_j}, E = 1) ≤ 2 · log₂ |U_ty| / ℓ`. -/
public theorem lemma_corr
    [Fintype U_ty] [Finite Msg]
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < m) (hS : S.Nonempty) (hG : G.Nonempty)
    (P : CompressedProcess n m S G U_ty Msg) {beta : ℝ} (hbeta : 1 < beta) :
    let ν := basePMF hℓ_pos hℓ_lt hG
    let evE : Set (Sample n m ℓ S G) := {ω | eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω = true}
    have hevE : ∃ ω ∈ evE, ω ∈ ν.support :=
      (toOuterMeasure_toReal_pos_iff _ _).mp
        (lt_of_lt_of_le (by norm_num) (eventE_prob_ge hℓ_pos hℓ_lt hS hG P hbeta))
    let νE := ν.filter evE hevE
    condMutualInformation
        (νE.map fun ω ↦ ((zAlice P ω, bobPair P ω), targetM ω, sampleX ω)) ≤
      2 * Real.logb 2 (Fintype.card U_ty) / (ℓ : ℝ) := by
  classical
  dsimp only
  let _ : Fintype Msg := Fintype.ofFinite Msg
  let _ := sampleNonempty hℓ_pos hℓ_lt hG
  let _ : Nonempty G := hG.to_subtype
  let _ : Nonempty (Fin ℓ ↪ Fin m) := ⟨Fin.castLEEmb (Nat.le_of_lt hℓ_lt)⟩
  let _ : Nonempty (Fin ℓ) := ⟨⟨0, hℓ_pos⟩⟩
  set ν := basePMF hℓ_pos hℓ_lt hG
  set evE : Set (Sample n m ℓ S G) := {ω | eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω = true}
  have hevE : ∃ ω ∈ evE, ω ∈ ν.support :=
    (toOuterMeasure_toReal_pos_iff _ _).mp
      (lt_of_lt_of_le (by norm_num) (eventE_prob_ge hℓ_pos hℓ_lt hS hG P hbeta))
  set νE := ν.filter evE hevE
  -- Step 1: Pointwise bound for every fixed `z` supported under `νE`:
  -- `I_{νE}(M_t; X | z, Z_t, B_t) ≤ (1 / Pr[E=1|z]) * I_ν(M_t; (U, X) | z)`.
  have hpointwise (z : ZAliceTy n m ℓ S Msg) (hzE : z ∈ (νE.map (zAlice P)).support) :
      let μz := conditionalSnd (ν.map fun ω ↦ (zAlice P ω, ω)) z
      let μzE := conditionalSnd (νE.map fun ω ↦ (zAlice P ω, ω)) z
      (μz.toOuterMeasure evE).toReal *
          condMutualInformation (μzE.map fun ω ↦ (bobPair P ω, targetM ω, sampleX ω)) ≤
        mutualInformation (μz.map fun ω ↦ (targetM ω, (targetU P ω, sampleX ω))) := by
    set μz := conditionalSnd (ν.map fun ω ↦ (zAlice P ω, ω)) z
    set μzE := conditionalSnd (νE.map fun ω ↦ (zAlice P ω, ω)) z
    have hzE_ne : (νE.map (zAlice P)) z ≠ 0 := (PMF.mem_support_iff _ _).mp hzE
    have hz_supp : z ∈ (ν.map (zAlice P)).support := by
      obtain ⟨ω, hω, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hzE
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, ((PMF.mem_support_filter_iff _).mp hω).2, rfl⟩
    have hz_ne : (ν.map (zAlice P)) z ≠ 0 := (PMF.mem_support_iff _ _).mp hz_supp
    -- (1a) `I_{μzE}(M_t; X | B, Z) ≤ I_{μzE}(M_t; (U, X) | B, Z)`.
    have h1a :
        condMutualInformation (μzE.map fun ω ↦ (bobPair P ω, targetM ω, sampleX ω)) ≤
          condMutualInformation (μzE.map fun ω ↦
            (bobPair P ω, targetM ω, (targetU P ω, sampleX ω))) := by
      rw [condMutualInformation_swap μzE (bobPair P) targetM sampleX,
        condMutualInformation_swap μzE (bobPair P) targetM (fun ω ↦ (targetU P ω, sampleX ω)),
        condMutualInformation_chain_rule]
      linarith [condMutualInfo_nonneg (μzE.map fun ω ↦
        ((bobPair P ω, sampleX ω), targetU P ω, targetM ω))]
    -- (1b) `I_{μzE}(M_t; (U, X) | B, Z) ≤ I_{μzE}(M_t; (U, X))` using `fact:chainrule2`:
    -- Given `(U, X)` on `μzE` (where `zAlice = z` is fixed!), `(Z, B)` is independent of `M_t`!
    have h1b :
        condMutualInformation (μzE.map fun ω ↦
            (bobPair P ω, targetM ω, (targetU P ω, sampleX ω))) ≤
          mutualInformation (μzE.map fun ω ↦ (targetM ω, (targetU P ω, sampleX ω))) := by
      -- Express `μzE` as filtering `ν` by `(zAlice = z ∧ E = true)`, so `sampleR` is independent of
      -- `(M, X, ρ, j)`!
      let predZ : G × (Fin ℓ ↪ Fin m) × Fin ℓ → Prop := fun a ↦
        let ω₀ : Sample n m ℓ S G := (a.1, fun _ ↦ 0, a.2.1, a.2.2, false)
        zAlice P ω₀ = z ∧ eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω₀ = true
      have hpredZ_supp :
          ∃ ω ∈ {ω | predZ (sampleM ω, sampleRho ω, sampleJ ω)}, ω ∈ ν.support := by
        obtain ⟨ω, hω⟩ := μzE.support_nonempty
        have hωz := eq_of_mem_support_conditionalSnd_map νE (zAlice P) hzE_ne hω
        have hω_νE : ω ∈ νE.support := by
          rw [PMF.mem_support_iff]; intro h0
          have := conditionalSnd_map_prodMk_apply νE (zAlice P) hzE_ne ω
          rw [h0, ite_self, ENNReal.zero_div] at this
          exact (PMF.mem_support_iff _ _).mp hω this
        obtain ⟨hω_E, hω_ν⟩ := (PMF.mem_support_filter_iff _).mp hω_νE
        exact ⟨ω, ⟨hωz, hω_E⟩, hω_ν⟩
      have hμzE_eq : μzE = ν.filter {ω | predZ (sampleM ω, sampleRho ω, sampleJ ω)}
          hpredZ_supp := by
        ext ω
        rw [conditionalSnd_map_prodMk_apply νE (zAlice P) hzE_ne ω]
        have hνE_z : (νE.map (zAlice P)) z =
            ν.toOuterMeasure {ω | predZ (sampleM ω, sampleRho ω, sampleJ ω)} /
              ν.toOuterMeasure evE := by
          rw [PMF.map_apply, tsum_fintype, PMF.toOuterMeasure_apply, tsum_fintype,
            ENNReal.div_eq_inv_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω' _ ↦ ?_
          rw [show νE ω' = ν.filter evE hevE ω' from rfl, PMF.filter_apply,
            ← PMF.toOuterMeasure_apply]
          by_cases h1 : z = zAlice P ω' <;> by_cases h2 : ω' ∈ evE
          · have hp : ω' ∈ {ω | predZ (sampleM ω, sampleRho ω, sampleJ ω)} := ⟨h1.symm, h2⟩
            simp only [ite_eq_left h1, Set.indicator_of_mem h2, Set.indicator_of_mem hp]
            ring
          · have hnp : ω' ∉ {ω | predZ (sampleM ω, sampleRho ω, sampleJ ω)} := fun h ↦ h2 h.2
            simp [h1, h2, hnp]
          · have hnp : ω' ∉ {ω | predZ (sampleM ω, sampleRho ω, sampleJ ω)} := fun h ↦ h1 h.1.symm
            simp [h1, hnp]
          · have hnp : ω' ∉ {ω | predZ (sampleM ω, sampleRho ω, sampleJ ω)} := fun h ↦ h2 h.2
            simp [h1, hnp]
        have hE_ne : ν.toOuterMeasure evE ≠ 0 := by
          have hpos : 0 < (ν.toOuterMeasure evE).toReal :=
            lt_of_lt_of_le (by norm_num) (eventE_prob_ge hℓ_pos hℓ_lt hS hG P hbeta)
          exact (ENNReal.toReal_pos_iff.mp hpos).1.ne'
        have hE_top : ν.toOuterMeasure evE ≠ ⊤ := toOuterMeasure_ne_top _ _
        have hPZ_ne : ν.toOuterMeasure {ω | predZ (sampleM ω, sampleRho ω, sampleJ ω)} ≠ 0 := by
          intro h0; rw [h0, ENNReal.zero_div] at hνE_z; exact hzE_ne hνE_z
        have hPZ_top : ν.toOuterMeasure {ω | predZ (sampleM ω, sampleRho ω, sampleJ ω)} ≠ ⊤ :=
          toOuterMeasure_ne_top _ _
        rw [hνE_z]
        by_cases h1 : zAlice P ω = z <;> by_cases h2 : ω ∈ evE
        · have hp : ω ∈ {ω | predZ (sampleM ω, sampleRho ω, sampleJ ω)} := ⟨h1, h2⟩
          rw [ite_eq_left h1, show νE ω = ν.filter evE hevE ω from rfl,
            PMF.filter_apply, PMF.filter_apply, ← PMF.toOuterMeasure_apply,
            ← PMF.toOuterMeasure_apply, Set.indicator_of_mem h2, Set.indicator_of_mem hp,
            ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hE_top))
              (Or.inl (ENNReal.inv_ne_top.mpr hE_ne)),
            inv_inv]
          calc (ν.toOuterMeasure evE *
                  (ν.toOuterMeasure {ω | predZ (sampleM ω, sampleRho ω, sampleJ ω)})⁻¹) *
                (ν ω * (ν.toOuterMeasure evE)⁻¹)
              = ν ω * (ν.toOuterMeasure {ω | predZ (sampleM ω, sampleRho ω, sampleJ ω)})⁻¹ *
                  (ν.toOuterMeasure evE * (ν.toOuterMeasure evE)⁻¹) := by ring
            _ = _ := by rw [ENNReal.mul_inv_cancel hE_ne hE_top, mul_one]
        · have hnp : ω ∉ {ω | predZ (sampleM ω, sampleRho ω, sampleJ ω)} := fun h ↦ h2 h.2
          rw [ite_eq_left h1, show νE ω = ν.filter evE hevE ω from rfl,
            PMF.filter_apply, PMF.filter_apply, Set.indicator_of_notMem h2,
            Set.indicator_of_notMem hnp, zero_mul, ENNReal.zero_div, zero_mul]
        · have hnp : ω ∉ {ω | predZ (sampleM ω, sampleRho ω, sampleJ ω)} := fun h ↦ h1 h.1
          rw [ite_eq_right h1, PMF.filter_apply, Set.indicator_of_notMem hnp,
            ENNReal.zero_div, zero_mul]
        · have hnp : ω ∉ {ω | predZ (sampleM ω, sampleRho ω, sampleJ ω)} := fun h ↦ h2 h.2
          rw [ite_eq_right h1, PMF.filter_apply, Set.indicator_of_notMem hnp,
            ENNReal.zero_div, zero_mul]
      -- In `μzE`, `sampleR` is independent of `(M, X, ρ, j)` and uniform on `Bool`!
      have hR_indep : ∀ (ω : Sample n m ℓ S G),
          μzE ω = μzE (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, !ω.2.2.2.2) := by
        intro ω
        rw [hμzE_eq, PMF.filter_apply, PMF.filter_apply]
        by_cases hp : predZ (sampleM ω, sampleRho ω, sampleJ ω)
        · have hp1 : ω ∈ {ω | predZ (sampleM ω, sampleRho ω, sampleJ ω)} := hp
          have hp2 : (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, !ω.2.2.2.2) ∈
              {ω | predZ (sampleM ω, sampleRho ω, sampleJ ω)} := hp
          rw [Set.indicator_of_mem hp1, Set.indicator_of_mem hp2]
          simp [ν, basePMF_apply]
        · have hnp1 : ω ∉ {ω | predZ (sampleM ω, sampleRho ω, sampleJ ω)} := hp
          have hnp2 : (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, !ω.2.2.2.2) ∉
              {ω | predZ (sampleM ω, sampleRho ω, sampleJ ω)} := hp
          rw [Set.indicator_of_notMem hnp1, Set.indicator_of_notMem hnp2]
      -- Therefore `I_{μzE}(M_t; (Z, B) | (U, X)) = 0` via `condMutualInfo_eq_zero_of_apply_eq_mul`!
      have hmi_zb :
          condMutualInformation (μzE.map fun ω ↦
            ((targetU P ω, sampleX ω), targetM ω, bobPair P ω)) = 0 := by
        let i₀ : Fin m := z.1 z.2.1
        let p₀ : Msg := z.2.2.2
        let f : (U_ty × (Fin n → ZMod 2)) → (Fin n → ZMod 2) → ℝ≥0∞ :=
          fun ux a ↦ (μzE.map fun ω ↦ ((targetU P ω, sampleX ω), targetM ω)) (ux, a)
        let g : (U_ty × (Fin n → ZMod 2)) → Bool × Bool → ℝ≥0∞ := fun ux zb ↦
          if P.bobFlag i₀ p₀ ux.1 ux.2 then
            if zb = (P.bobDetOut i₀ p₀ ux.1 ux.2, true) then 1 else 0
          else
            if zb.2 = false then (2 : ℝ≥0∞)⁻¹ else 0
        refine condMutualInfo_eq_zero_of_apply_eq_mul _ f g fun ux a zb ↦ ?_
        -- Compute LHS by pairing `r = false` and `r = true` via `hR_indep`.
        have hpair_eq (ω : Sample n m ℓ S G) (hω : ω ∈ μzE.support) :
            targetIdx ω = i₀ ∧ targetP P ω = p₀ := by
          have hzω := eq_of_mem_support_conditionalSnd_map νE (zAlice P) hzE_ne hω
          have h1 : sampleRho ω = z.1 := (Prod.mk.inj hzω).1
          have h2 : sampleJ ω = z.2.1 := (Prod.mk.inj (Prod.mk.inj hzω).2).1
          have h3 : targetP P ω = p₀ := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hzω).2).2).2
          exact ⟨by rw [targetIdx_eq, h1, h2], h3⟩
        rw [PMF.map_apply, tsum_fintype]
        simp only [f, g, PMF.map_apply, tsum_fintype]
        by_cases hflag : P.bobFlag i₀ p₀ ux.1 ux.2 = true
        · rw [ite_eq_left hflag]
          by_cases hzb : zb = (P.bobDetOut i₀ p₀ ux.1 ux.2, true)
          · rw [ite_eq_left hzb, mul_one]
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            by_cases hω : ω ∈ μzE.support
            · obtain ⟨hi, hp⟩ := hpair_eq ω hω
              by_cases huxa : (ux, a) = ((targetU P ω, sampleX ω), targetM ω)
              · have hu : targetU P ω = ux.1 := (Prod.mk.inj (Prod.mk.inj huxa).1).1.symm
                have hx : sampleX ω = ux.2 := (Prod.mk.inj (Prod.mk.inj huxa).1).2.symm
                have hzb_eq : bobPair P ω = zb := by
                  have hfl : P.bobFlag (targetIdx ω) (targetP P ω) (targetU P ω) (sampleX ω) =
                      true := by rw [hi, hp, hu, hx]; exact hflag
                  rw [bobPair_eq_of_bobFlag_true P ω hfl, hi, hp, hu, hx, hzb]
                have hux_eq : ux = (targetU P ω, sampleX ω) := (Prod.mk.inj huxa).1
                have ha_eq : a = targetM ω := (Prod.mk.inj huxa).2
                simp [hux_eq, ha_eq, hzb_eq]
              · rw [ite_eq_right huxa]
                exact ite_eq_right fun h ↦
                  huxa (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
            · have h0 : μzE ω = 0 := (PMF.apply_eq_zero_iff _ _).mpr hω
              simp [h0]
          · rw [ite_eq_right hzb, mul_zero]
            refine Finset.sum_eq_zero fun ω _ ↦ ?_
            by_cases hω : ω ∈ μzE.support
            · obtain ⟨hi, hp⟩ := hpair_eq ω hω
              refine ite_eq_right fun hEq ↦ hzb ?_
              have hux : (targetU P ω, sampleX ω) = ux := (Prod.mk.inj hEq).1.symm
              have hzb' : bobPair P ω = zb := (Prod.mk.inj (Prod.mk.inj hEq).2).2.symm
              have hu : targetU P ω = ux.1 := (Prod.mk.inj hux).1
              have hx : sampleX ω = ux.2 := (Prod.mk.inj hux).2
              have hfl : P.bobFlag (targetIdx ω) (targetP P ω) (targetU P ω) (sampleX ω) =
                  true := by rw [hi, hp, hu, hx]; exact hflag
              rw [← hzb', bobPair_eq_of_bobFlag_true P ω hfl, hi, hp, hu, hx]
            · have h0 : μzE ω = 0 := (PMF.apply_eq_zero_iff _ _).mpr hω
              simp [h0]
        · rw [ite_eq_right hflag]
          have hflag_f : P.bobFlag i₀ p₀ ux.1 ux.2 = false := Bool.eq_false_iff.mpr hflag
          by_cases hzb2 : zb.2 = false
          · rw [ite_eq_left hzb2]
            -- Split the LHS sum into `sampleR ω = zb.1` and `sampleR ω = !zb.1`; they are equal!
            refine Eq.trans (b := ∑ ω : Sample n m ℓ S G,
                if (ux, a) = ((targetU P ω, sampleX ω), targetM ω) ∧ sampleR ω = zb.1
                then μzE ω else 0) (Finset.sum_congr rfl fun ω _ ↦ ?_) ?_
            · by_cases hω : ω ∈ μzE.support
              · obtain ⟨hi, hp⟩ := hpair_eq ω hω
                by_cases huxa : (ux, a) = ((targetU P ω, sampleX ω), targetM ω)
                · have hux_eq : ux = (targetU P ω, sampleX ω) := (Prod.mk.inj huxa).1
                  have ha_eq : a = targetM ω := (Prod.mk.inj huxa).2
                  have hu : targetU P ω = ux.1 := (Prod.mk.inj hux_eq).1.symm
                  have hx : sampleX ω = ux.2 := (Prod.mk.inj hux_eq).2.symm
                  have hbp : bobPair P ω = (sampleR ω, false) := by
                    have hfl : P.bobFlag (targetIdx ω) (targetP P ω) (targetU P ω) (sampleX ω) =
                        false := by rw [hi, hp, hu, hx]; exact hflag_f
                    exact bobPair_eq_of_bobFlag_false P ω hfl
                  have hiff : (zb = bobPair P ω) ↔ (sampleR ω = zb.1) := by
                    rw [hbp, Prod.ext_iff, hzb2]
                    simp [eq_comm]
                  by_cases hr : sampleR ω = zb.1
                  · simp [hux_eq, ha_eq, hr, hiff.mpr hr]
                  · simp [hux_eq, ha_eq, hr, mt hiff.mp hr]
                · rw [ite_eq_right fun h ↦
                      huxa (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1),
                    ite_eq_right fun h ↦ huxa h.1]
              · have h0 : μzE ω = 0 := (PMF.apply_eq_zero_iff _ _).mpr hω
                simp [h0]
            -- Use involution flipping `r` to show `∑_{r = zb.1} = ∑_{r = !zb.1} = (1/2) ∑_all`.
            let flipR : Sample n m ℓ S G → Sample n m ℓ S G :=
              fun ω ↦ (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, !ω.2.2.2.2)
            have hflip_inv : Function.Involutive flipR := fun ⟨_, _, _, _, r⟩ ↦ by
              simp [flipR]
            have hhalf_eq :
                (∑ ω : Sample n m ℓ S G,
                  if (ux, a) = ((targetU P ω, sampleX ω), targetM ω) ∧ sampleR ω = zb.1
                  then μzE ω else 0) =
                (∑ ω : Sample n m ℓ S G,
                  if (ux, a) = ((targetU P ω, sampleX ω), targetM ω) ∧ sampleR ω = !zb.1
                  then μzE ω else 0) := by
              let eFlip : Equiv.Perm (Sample n m ℓ S G) := ⟨flipR, flipR, hflip_inv, hflip_inv⟩
              refine Fintype.sum_equiv eFlip _ _ fun ω ↦ ?_
              have hperm : eFlip ω = flipR ω := rfl
              rw [hperm]
              have hsame : ((targetU P (flipR ω), sampleX (flipR ω)), targetM (flipR ω)) =
                  ((targetU P ω, sampleX ω), targetM ω) := rfl
              rw [hsame, ← hR_indep ω]
              have hfr : sampleR (flipR ω) = !sampleR ω := rfl
              rw [hfr]
              have hnot : ((!sampleR ω) = !zb.1) ↔ (sampleR ω = zb.1) := by
                cases h1 : sampleR ω <;> cases h2 : zb.1 <;> decide
              simp only [hnot]
            have hsum_add :
                (∑ ω : Sample n m ℓ S G,
                  if (ux, a) = ((targetU P ω, sampleX ω), targetM ω) then μzE ω else 0) =
                (∑ ω : Sample n m ℓ S G,
                  if (ux, a) = ((targetU P ω, sampleX ω), targetM ω) ∧ sampleR ω = zb.1
                  then μzE ω else 0) +
                (∑ ω : Sample n m ℓ S G,
                  if (ux, a) = ((targetU P ω, sampleX ω), targetM ω) ∧ sampleR ω = !zb.1
                  then μzE ω else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ω _ ↦ ?_
              by_cases h1 : (ux, a) = ((targetU P ω, sampleX ω), targetM ω)
              · cases hr : sampleR ω <;> cases hzb1 : zb.1 <;> simp [h1]
              · simp [h1]
            symm
            calc _ = (∑ ω : Sample n m ℓ S G,
                    if (ux, a) = ((targetU P ω, sampleX ω),
                      targetM ω) then μzE ω else 0) * 2⁻¹ := by
                  congr 1
                  refine Finset.sum_congr rfl fun ω _ ↦ ?_
                  by_cases h1 : (ux, a) = ((targetU P ω, sampleX ω), targetM ω) <;> simp [h1]
              _ = _ := by
                  rw [hsum_add, ← hhalf_eq, ← two_mul, mul_comm (2 : ℝ≥0∞), mul_assoc,
                    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
          · rw [ite_eq_right hzb2, mul_zero]
            refine Finset.sum_eq_zero fun ω _ ↦ ?_
            by_cases hω : ω ∈ μzE.support
            · obtain ⟨hi, hp⟩ := hpair_eq ω hω
              refine ite_eq_right fun hEq ↦ hzb2 ?_
              have hux : (targetU P ω, sampleX ω) = ux := (Prod.mk.inj hEq).1.symm
              have hzb' : bobPair P ω = zb := (Prod.mk.inj (Prod.mk.inj hEq).2).2.symm
              have hu : targetU P ω = ux.1 := (Prod.mk.inj hux).1
              have hx : sampleX ω = ux.2 := (Prod.mk.inj hux).2
              have hfl : P.bobFlag (targetIdx ω) (targetP P ω) (targetU P ω) (sampleX ω) =
                  false := by rw [hi, hp, hu, hx]; exact hflag_f
              rw [← hzb', bobPair_eq_of_bobFlag_false P ω hfl]
            · have h0 : μzE ω = 0 := (PMF.apply_eq_zero_iff _ _).mpr hω
              simp [h0]
      -- Apply `fact:chainrule2` with dummy constant `C := fun _ ↦ ()`!
      have hcr := condMutualInformation_ge_of_cond_indep μzE (fun _ ↦ ())
        (fun ω ↦ (targetU P ω, sampleX ω)) targetM (bobPair P) (by
          have heq :
              condMutualInformation (μzE.map fun ω ↦
                (((), (targetU P ω, sampleX ω)), targetM ω, bobPair P ω)) =
              condMutualInformation (μzE.map fun ω ↦
                ((targetU P ω, sampleX ω), targetM ω, bobPair P ω)) := by
            simp only [condMutualInfo_map]
            have hinj : Function.Injective (fun p : U_ty × (Fin n → ZMod 2) ↦ ((), p)) :=
              fun _ _ h ↦ congrArg Prod.snd h
            have e1 := entropy_map_eq_of_comp μzE (F := fun ω ↦ (targetU P ω, sampleX ω))
              (e := fun p ↦ ((), p)) hinj (fun _ _ ↦ rfl)
            have e2 := entropy_map_eq_of_comp μzE
              (F := fun ω ↦ ((targetU P ω, sampleX ω), targetM ω))
              (e := Prod.map (fun p ↦ ((), p)) id)
              (hinj.prodMap Function.injective_id) (fun _ _ ↦ rfl)
            have e3 := entropy_map_eq_of_comp μzE
              (F := fun ω ↦ ((targetU P ω, sampleX ω), bobPair P ω))
              (e := Prod.map (fun p ↦ ((), p)) id)
              (hinj.prodMap Function.injective_id) (fun _ _ ↦ rfl)
            have e4 := entropy_map_eq_of_comp μzE
              (F := fun ω ↦ ((targetU P ω, sampleX ω), targetM ω, bobPair P ω))
              (e := Prod.map (fun p ↦ ((), p)) id)
              (hinj.prodMap Function.injective_id) (fun _ _ ↦ rfl)
            dsimp only [Prod.map, id_eq] at e2 e3 e4
            linarith
          rw [heq]; exact hmi_zb)
      have hcr_lhs :
          condMutualInformation (μzE.map fun ω ↦
            (((), bobPair P ω), (targetU P ω, sampleX ω), targetM ω)) =
          condMutualInformation (μzE.map fun ω ↦
            (bobPair P ω, targetM ω, (targetU P ω, sampleX ω))) := by
        rw [condMutualInformation_swap μzE (fun ω ↦ ((), bobPair P ω))]
        simp only [condMutualInfo_map]
        have hinj : Function.Injective (fun b : Bool × Bool ↦ ((), b)) :=
          fun _ _ h ↦ congrArg Prod.snd h
        have e1 := entropy_map_eq_of_comp μzE (F := bobPair P)
          (e := fun b ↦ ((), b)) hinj (fun _ _ ↦ rfl)
        have e2 := entropy_map_eq_of_comp μzE (F := fun ω ↦ (bobPair P ω, targetM ω))
          (e := Prod.map (fun b ↦ ((), b)) id)
          (hinj.prodMap Function.injective_id) (fun _ _ ↦ rfl)
        have e3 := entropy_map_eq_of_comp μzE
          (F := fun ω ↦ (bobPair P ω, (targetU P ω, sampleX ω)))
          (e := Prod.map (fun b ↦ ((), b)) id)
          (hinj.prodMap Function.injective_id) (fun _ _ ↦ rfl)
        have e4 := entropy_map_eq_of_comp μzE
          (F := fun ω ↦ (bobPair P ω, targetM ω, (targetU P ω, sampleX ω)))
          (e := Prod.map (fun b ↦ ((), b)) id)
          (hinj.prodMap Function.injective_id) (fun _ _ ↦ rfl)
        dsimp only [Prod.map, id_eq] at e2 e3 e4
        linarith
      have hcr_rhs :
          condMutualInformation (μzE.map fun ω ↦
            ((), (targetU P ω, sampleX ω), targetM ω)) =
          mutualInformation (μzE.map fun ω ↦ (targetM ω, (targetU P ω, sampleX ω))) := by
        rw [condMutualInformation_swap, condMutualInformation_map_eq, mutualInformation_map_eq]
        have e0 : entropy (μzE.map fun _ ↦ ()) = 0 := by
          rw [PMF.map_const]; exact entropy_pure ()
        have e1 := entropy_map_eq_of_comp μzE (F := targetM)
          (e := fun a ↦ ((), a)) (fun _ _ h ↦ congrArg Prod.snd h) (fun _ _ ↦ rfl)
        have e2 := entropy_map_eq_of_comp μzE (F := fun ω ↦ (targetU P ω, sampleX ω))
          (e := fun b ↦ ((), b)) (fun _ _ h ↦ congrArg Prod.snd h) (fun _ _ ↦ rfl)
        have e3 := entropy_map_eq_of_comp μzE
          (F := fun ω ↦ (targetM ω, (targetU P ω, sampleX ω)))
          (e := fun p ↦ ((), p)) (fun _ _ h ↦ congrArg Prod.snd h) (fun _ _ ↦ rfl)
        linarith
      linarith
    -- (1c) `Pr_{μz}[E = true] * I_{μzE}(M_t; (U, X)) ≤ I_{μz}(M_t; (U, X) | E) ≤ I_{μz}(M_t; (U,
    -- X))`.
    have hμzE_is_condE :
        μzE = conditionalSnd (μz.map fun ω ↦ (eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω,
          ω)) true := by
      have hμz_E_ne : (μz.map (eventE hℓ_pos hℓ_lt hS hG P beta hbeta)) true ≠ 0 := by
        have hpos := eventE_prob_given_zAlice_ge hℓ_pos hℓ_lt hS hG P hbeta z hz_supp
        have hEq : ((μz.map (eventE hℓ_pos hℓ_lt hS hG P beta hbeta)) true).toReal =
            (μz.toOuterMeasure evE).toReal := by
          rw [map_apply_toReal, toOuterMeasure_apply_toReal]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          by_cases h : eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω = true
          · rw [ite_eq_left h.symm, ite_eq_left (show ω ∈ evE from h)]
          · rw [ite_eq_right (Ne.symm h), ite_eq_right (show ω ∉ evE from h)]
        exact (ENNReal.toReal_pos_iff.mp (hEq.symm ▸ lt_of_lt_of_le (by norm_num) hpos)).1.ne'
      ext ω
      rw [conditionalSnd_map_prodMk_apply νE (zAlice P) hzE_ne ω,
        conditionalSnd_map_prodMk_apply μz (eventE hℓ_pos hℓ_lt hS hG P beta hbeta) hμz_E_ne ω]
      have hZ_top : (ν.map (zAlice P)) z ≠ ⊤ := PMF.apply_ne_top _ _
      have hE_ne : ν.toOuterMeasure evE ≠ 0 := by
        have hpos : 0 < (ν.toOuterMeasure evE).toReal :=
          lt_of_lt_of_le (by norm_num) (eventE_prob_ge hℓ_pos hℓ_lt hS hG P hbeta)
        exact (ENNReal.toReal_pos_iff.mp hpos).1.ne'
      have hE_top : ν.toOuterMeasure evE ≠ ⊤ := toOuterMeasure_ne_top _ _
      have hrel :
          (νE.map (zAlice P)) z * ν.toOuterMeasure evE =
            (ν.map (zAlice P)) z * (μz.map (eventE hℓ_pos hℓ_lt hS hG P beta hbeta)) true := by
        rw [PMF.map_apply (zAlice P) νE z,
          PMF.map_apply (eventE hℓ_pos hℓ_lt hS hG P beta hbeta) μz true,
          tsum_fintype, tsum_fintype, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω' _ ↦ ?_
        rw [show νE ω' = ν.filter evE hevE ω' from rfl, PMF.filter_apply,
          ← PMF.toOuterMeasure_apply, conditionalSnd_map_prodMk_apply ν (zAlice P) hz_ne ω']
        by_cases h1 : z = zAlice P ω' <;> by_cases h2 : eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω' =
          true
        · have hm2 : ω' ∈ evE := h2
          rw [ite_eq_left h1, ite_eq_left h2.symm, Set.indicator_of_mem hm2, ite_eq_left h1.symm,
            mul_assoc, ENNReal.inv_mul_cancel hE_ne hE_top, mul_one,
            ENNReal.mul_div_cancel hz_ne hZ_top]
        · have hnm2 : ω' ∉ evE := h2
          rw [ite_eq_left h1, ite_eq_right (Ne.symm h2), Set.indicator_of_notMem hnm2,
            zero_mul, zero_mul, mul_zero]
        · rw [ite_eq_right h1, ite_eq_left h2.symm, ite_eq_right (Ne.symm h1), ENNReal.zero_div,
            zero_mul, mul_zero]
        · rw [ite_eq_right h1, ite_eq_right (Ne.symm h2), zero_mul, mul_zero]
      by_cases h1 : zAlice P ω = z <;> by_cases h2 : eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω = true
      · have hm2 : ω ∈ evE := h2
        rw [ite_eq_left h1, ite_eq_left h2, show νE ω = ν.filter evE hevE ω from rfl,
          PMF.filter_apply, ← PMF.toOuterMeasure_apply, Set.indicator_of_mem hm2,
          conditionalSnd_map_prodMk_apply ν (zAlice P) hz_ne ω, ite_eq_left h1]
        have hLHS_ne : (νE.map (zAlice P)) z * ν.toOuterMeasure evE ≠ 0 := mul_ne_zero hzE_ne hE_ne
        have hLHS_top : (νE.map (zAlice P)) z * ν.toOuterMeasure evE ≠ ⊤ :=
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) hE_top
        have h1' : (ν ω * (ν.toOuterMeasure evE)⁻¹) / (νE.map (zAlice P)) z =
            ν ω / ((νE.map (zAlice P)) z * ν.toOuterMeasure evE) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inl hzE_ne) (Or.inl (PMF.apply_ne_top _ _))]
          ring
        have h2' : (ν ω / (ν.map (zAlice P)) z) /
              (μz.map (eventE hℓ_pos hℓ_lt hS hG P beta hbeta)) true =
            ν ω / ((ν.map (zAlice P)) z *
              (μz.map (eventE hℓ_pos hℓ_lt hS hG P beta hbeta)) true) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inl hz_ne) (Or.inl hZ_top)]
          ring
        rw [h1', h2', hrel]
      · have hnm2 : ω ∉ evE := h2
        rw [ite_eq_left h1, ite_eq_right h2, show νE ω = ν.filter evE hevE ω from rfl,
          PMF.filter_apply, Set.indicator_of_notMem hnm2, zero_mul, ENNReal.zero_div,
          ENNReal.zero_div]
      · rw [ite_eq_right h1, ENNReal.zero_div,
          conditionalSnd_map_prodMk_apply ν (zAlice P) hz_ne ω, ite_eq_right h1,
          ENNReal.zero_div, ite_self, ENNReal.zero_div]
      · rw [ite_eq_right h1, ite_eq_right h2, ENNReal.zero_div, ENNReal.zero_div]
    have h1c :
        (μz.toOuterMeasure evE).toReal *
            mutualInformation (μzE.map fun ω ↦ (targetM ω, (targetU P ω, sampleX ω))) ≤
          condMutualInformation (μz.map fun ω ↦
            (eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω, targetM ω, (targetU P ω, sampleX ω))) := by
      rw [condMutualInformation_map_eq_sum_mutualInformation, Fintype.sum_bool]
      have hprob_eq : ((μz.map (eventE hℓ_pos hℓ_lt hS hG P beta hbeta)) true).toReal =
          (μz.toOuterMeasure evE).toReal := by
        rw [map_apply_toReal, toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases h : eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω = true
        · rw [ite_eq_left h.symm, ite_eq_left (show ω ∈ evE from h)]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right (show ω ∉ evE from h)]
      rw [hprob_eq, ← hμzE_is_condE]
      have hnn : 0 ≤ ((μz.map (eventE hℓ_pos hℓ_lt hS hG P beta hbeta)) false).toReal *
          mutualInformation
            ((conditionalSnd (μz.map fun ω ↦
              (eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω, ω)) false).map
              fun ω ↦ (targetM ω, (targetU P ω, sampleX ω))) :=
        mul_nonneg ENNReal.toReal_nonneg (mutualInfo_nonneg _)
      linarith
    -- (1d) Drop `E` via `fact:chainrule2` since `E` is determined by `targetM` on `μz`!
    have h1d :
        condMutualInformation (μz.map fun ω ↦
            (eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω, targetM ω, (targetU P ω, sampleX ω))) ≤
          mutualInformation (μz.map fun ω ↦ (targetM ω, (targetU P ω, sampleX ω))) := by
      let kE : (Fin n → ZMod 2) → Bool := fun a ↦
        if hs : a ∈ S then goodEventPred hℓ_pos hℓ_lt hS hG P beta hbeta z ⟨a, hs⟩ else true
      have hdet : ∀ ω ∈ μz.support,
          eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω = kE (targetM ω) := by
        intro ω hω
        have hzω := eq_of_mem_support_conditionalSnd_map ν (zAlice P) hz_ne hω
        rw [eventE_eq_goodEventPred, targetM_eq_val]
        simp [kE, hzω, (targetMS ω).2]
      have hcr := condMutualInformation_ge_of_cond_indep μz (fun _ ↦ ())
        targetM (fun ω ↦ (targetU P ω, sampleX ω)) (eventE hℓ_pos hℓ_lt hS hG P beta hbeta)
        (condMutualInfo_map_eq_zero_of_determined μz (fun ω ↦ ((), targetM ω))
          (fun ω ↦ (targetU P ω, sampleX ω)) (eventE hℓ_pos hℓ_lt hS hG P beta hbeta)
          (fun p ↦ kE p.2) hdet)
      have hcr_l :
          condMutualInformation (μz.map fun ω ↦
            (((), eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω), targetM ω,
              (targetU P ω, sampleX ω))) =
          condMutualInformation (μz.map fun ω ↦
            (eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω, targetM ω, (targetU P ω, sampleX ω))) := by
        simp only [condMutualInfo_map]
        have hinj : Function.Injective (fun b : Bool ↦ ((), b)) := fun _ _ h ↦ congrArg Prod.snd h
        have e1 := entropy_map_eq_of_comp μz (F := eventE hℓ_pos hℓ_lt hS hG P beta hbeta)
          (e := fun b ↦ ((), b)) hinj (fun _ _ ↦ rfl)
        have e2 := entropy_map_eq_of_comp μz
          (F := fun ω ↦ (eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω, targetM ω))
          (e := Prod.map (fun b ↦ ((), b)) id)
          (hinj.prodMap Function.injective_id) (fun _ _ ↦ rfl)
        have e3 := entropy_map_eq_of_comp μz
          (F := fun ω ↦ (eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω, (targetU P ω, sampleX ω)))
          (e := Prod.map (fun b ↦ ((), b)) id)
          (hinj.prodMap Function.injective_id) (fun _ _ ↦ rfl)
        have e4 := entropy_map_eq_of_comp μz
          (F := fun ω ↦ (eventE hℓ_pos hℓ_lt hS hG P beta hbeta ω, targetM ω,
            (targetU P ω, sampleX ω)))
          (e := Prod.map (fun b ↦ ((), b)) id)
          (hinj.prodMap Function.injective_id) (fun _ _ ↦ rfl)
        dsimp only [Prod.map, id_eq] at e2 e3 e4
        linarith
      have hcr_r :
          condMutualInformation (μz.map fun ω ↦ ((), targetM ω, (targetU P ω, sampleX ω))) =
          mutualInformation (μz.map fun ω ↦ (targetM ω, (targetU P ω, sampleX ω))) := by
        rw [condMutualInformation_map_eq, mutualInformation_map_eq]
        have e0 : entropy (μz.map fun _ ↦ ()) = 0 := by rw [PMF.map_const]; exact entropy_pure ()
        have e1 := entropy_map_eq_of_comp μz (F := targetM)
          (e := fun a ↦ ((), a)) (fun _ _ h ↦ congrArg Prod.snd h) (fun _ _ ↦ rfl)
        have e2 := entropy_map_eq_of_comp μz (F := fun ω ↦ (targetU P ω, sampleX ω))
          (e := fun b ↦ ((), b)) (fun _ _ h ↦ congrArg Prod.snd h) (fun _ _ ↦ rfl)
        have e3 := entropy_map_eq_of_comp μz (F := fun ω ↦ (targetM ω, (targetU P ω, sampleX ω)))
          (e := fun p ↦ ((), p)) (fun _ _ h ↦ congrArg Prod.snd h) (fun _ _ ↦ rfl)
        linarith
      linarith
    have hprob_nn : 0 ≤ (μz.toOuterMeasure evE).toReal := ENNReal.toReal_nonneg
    have hmul := mul_le_mul_of_nonneg_left (h1a.trans h1b) hprob_nn
    linarith
  -- Step 2: Average `hpointwise` over `z ~ νE.map (zAlice P)` using Bayes cancellation!
  have hbayes :
      condMutualInformation
          (νE.map fun ω ↦ ((zAlice P ω, bobPair P ω), targetM ω, sampleX ω)) ≤
        (1 / (ν.toOuterMeasure evE).toReal) *
          condMutualInformation (ν.map fun ω ↦ (zAlice P ω, targetM ω, (targetU P ω,
            sampleX ω))) := by
    have hLHS_decomp :
        condMutualInformation
            (νE.map fun ω ↦ ((zAlice P ω, bobPair P ω), targetM ω, sampleX ω)) =
          ∑ z, ((νE.map (zAlice P)) z).toReal *
            condMutualInformation ((conditionalSnd (νE.map fun ω ↦ (zAlice P ω, ω)) z).map
              fun ω ↦ (bobPair P ω, targetM ω, sampleX ω)) := by
      -- Expand `I(M_t; X | (zAlice, bobPair))` via `condEntropy_pair_eq_sum`.
      rw [condMutualInformation_eq_condEntropy_sub,
        condEntropy_pair_eq_sum νE (zAlice P) (bobPair P) targetM]
      have hreassoc :
          condEntropy (νE.map fun ω ↦ (((zAlice P ω, bobPair P ω), sampleX ω), targetM ω)) =
            condEntropy (νE.map fun ω ↦ ((zAlice P ω, (bobPair P ω, sampleX ω)), targetM ω)) := by
        simp only [conditionalEntropy, PMF.map_comp]
        have e1 := entropy_map_eq_of_comp νE
          (F := fun ω ↦ (zAlice P ω, (bobPair P ω, sampleX ω)))
          (e := (Equiv.prodAssoc _ _ _).symm) (Equiv.prodAssoc _ _ _).symm.injective (fun _ _ ↦ rfl)
        have e2 := entropy_map_eq_of_comp νE
          (F := fun ω ↦ ((zAlice P ω, (bobPair P ω, sampleX ω)), targetM ω))
          (e := Prod.map (Equiv.prodAssoc _ _ _).symm id)
          ((Equiv.prodAssoc _ _ _).symm.injective.prodMap Function.injective_id) (fun _ _ ↦ rfl)
        dsimp only [Prod.map, Equiv.prodAssoc, id_eq, Equiv.coe_fn_symm_mk] at e1 e2
        change entropy (νE.map fun ω ↦ (((zAlice P ω, bobPair P ω), sampleX ω), targetM ω)) -
            entropy (νE.map fun ω ↦ ((zAlice P ω, bobPair P ω), sampleX ω)) =
          entropy (νE.map fun ω ↦ ((zAlice P ω, (bobPair P ω, sampleX ω)), targetM ω)) -
            entropy (νE.map fun ω ↦ (zAlice P ω, (bobPair P ω, sampleX ω)))
        linarith
      rw [hreassoc, condEntropy_pair_eq_sum νE (zAlice P) (fun ω ↦ (bobPair P ω,
        sampleX ω)) targetM,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← mul_sub, ← condMutualInformation_eq_condEntropy_sub]
    rw [hLHS_decomp, condMutualInformation_map_eq_sum_mutualInformation, Finset.mul_sum]
    have hE_pos : 0 < (ν.toOuterMeasure evE).toReal :=
      lt_of_lt_of_le (by norm_num) (eventE_prob_ge hℓ_pos hℓ_lt hS hG P hbeta)
    refine Finset.sum_le_sum fun z _ ↦ ?_
    by_cases hzE : z ∈ (νE.map (zAlice P)).support
    · have hz_supp : z ∈ (ν.map (zAlice P)).support := by
        obtain ⟨ω, hω, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hzE
        exact (PMF.mem_support_map_iff _ _ _).mpr
          ⟨ω, ((PMF.mem_support_filter_iff _).mp hω).2, rfl⟩
      have hz_ne : (ν.map (zAlice P)) z ≠ 0 := (PMF.mem_support_iff _ _).mp hz_supp
      have hZ_top : (ν.map (zAlice P)) z ≠ ⊤ := PMF.apply_ne_top _ _
      set μz := conditionalSnd (ν.map fun ω ↦ (zAlice P ω, ω)) z
      -- Bayes' rule: `(νE.map zAlice) z = (ν.map zAlice) z * μz(evE) / ν(evE)`.
      have hbayes_z :
          ((νE.map (zAlice P)) z).toReal =
            ((ν.map (zAlice P)) z).toReal * (μz.toOuterMeasure evE).toReal /
              (ν.toOuterMeasure evE).toReal := by
        have hE_ne : ν.toOuterMeasure evE ≠ 0 := (ENNReal.toReal_pos_iff.mp hE_pos).1.ne'
        have hE_top : ν.toOuterMeasure evE ≠ ⊤ := toOuterMeasure_ne_top _ _
        have henn :
            (νE.map (zAlice P)) z =
              (ν.map (zAlice P)) z * μz.toOuterMeasure evE / ν.toOuterMeasure evE := by
          rw [PMF.map_apply, tsum_fintype, PMF.toOuterMeasure_apply, tsum_fintype,
            Finset.mul_sum, ENNReal.div_eq_inv_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [show νE ω = ν.filter evE hevE ω from rfl, PMF.filter_apply,
            ← PMF.toOuterMeasure_apply]
          by_cases h1 : z = zAlice P ω <;> by_cases h2 : ω ∈ evE
          · rw [ite_eq_left h1, Set.indicator_of_mem h2, Set.indicator_of_mem h2,
              conditionalSnd_map_prodMk_apply ν (zAlice P) hz_ne ω, ite_eq_left h1.symm,
              ENNReal.mul_div_cancel hz_ne hZ_top]
            ring
          · rw [ite_eq_left h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h2,
              zero_mul, mul_zero, mul_zero]
          · rw [ite_eq_right h1, Set.indicator_of_mem h2,
              conditionalSnd_map_prodMk_apply ν (zAlice P) hz_ne ω, ite_eq_right (Ne.symm h1),
              ENNReal.zero_div, mul_zero, mul_zero]
          · rw [ite_eq_right h1, Set.indicator_of_notMem h2, mul_zero, mul_zero]
        rw [henn, ENNReal.toReal_div, ENNReal.toReal_mul]
      rw [hbayes_z]
      have hpt := hpointwise z hzE
      calc (((ν.map (zAlice P)) z).toReal * (μz.toOuterMeasure evE).toReal /
              (ν.toOuterMeasure evE).toReal) *
              condMutualInformation ((conditionalSnd (νE.map fun ω ↦ (zAlice P ω, ω)) z).map
                fun ω ↦ (bobPair P ω, targetM ω, sampleX ω))
          = (((ν.map (zAlice P)) z).toReal / (ν.toOuterMeasure evE).toReal) *
              ((μz.toOuterMeasure evE).toReal *
                condMutualInformation ((conditionalSnd (νE.map fun ω ↦ (zAlice P ω, ω)) z).map
                  fun ω ↦ (bobPair P ω, targetM ω, sampleX ω))) := by ring
        _ ≤ (((ν.map (zAlice P)) z).toReal / (ν.toOuterMeasure evE).toReal) *
              mutualInformation (μz.map fun ω ↦ (targetM ω, (targetU P ω, sampleX ω))) :=
            mul_le_mul_of_nonneg_left hpt (div_nonneg ENNReal.toReal_nonneg hE_pos.le)
        _ = 1 / (ν.toOuterMeasure evE).toReal *
              (((ν.map (zAlice P)) z).toReal *
                mutualInformation (μz.map fun ω ↦ (targetM ω, (targetU P ω, sampleX ω)))) := by
            ring
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hzE, ENNReal.toReal_zero, zero_mul]
      exact mul_nonneg (div_nonneg zero_le_one hE_pos.le)
        (mul_nonneg ENNReal.toReal_nonneg (mutualInfo_nonneg _))
  -- Step 3: Bound `I_ν(M_t; (U, X) | zAlice) ≤ log₂ |U_ty| / ℓ` via direct-sum telescoping!
  have hdirect_sum :
      condMutualInformation (ν.map fun ω ↦ (zAlice P ω, targetM ω, (targetU P ω, sampleX ω))) ≤
        Real.logb 2 (Fintype.card U_ty) / (ℓ : ℝ) := by
    -- Split `(U, X)`: `I(M_t; X | zAlice) = 0` since `X` is independent of `(M, ρ, j)`.
    have hsplit_UX :
        condMutualInformation (ν.map fun ω ↦ (zAlice P ω, targetM ω, (targetU P ω, sampleX ω))) =
          condMutualInformation (ν.map fun ω ↦ (zAlice P ω, sampleX ω, targetM ω)) +
          condMutualInformation (ν.map fun ω ↦ ((zAlice P ω, sampleX ω), targetU P ω,
            targetM ω)) := by
      rw [condMutualInformation_swap ν (zAlice P) targetM (fun ω ↦ (targetU P ω, sampleX ω)),
        condMutualInformation_chain_rule]
    have hX_indep0 :
        condMutualInformation (ν.map fun ω ↦ (zAlice P ω, sampleX ω, targetM ω)) = 0 := by
      -- `(zAlice, targetM)` depends only on `(M, ρ, j)`, independent of `X`!
      let A := G × (Fin ℓ ↪ Fin m) × Fin ℓ
      let B := (Fin n → ZMod 2) × Bool
      let e : Sample n m ℓ S G ≃ A × B :=
        { toFun := fun ω ↦ ((sampleM ω, sampleRho ω, sampleJ ω), (sampleX ω, sampleR ω))
          invFun := fun p ↦ (p.1.1, p.2.1, p.1.2.1, p.1.2.2, p.2.2)
          left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ ↦ rfl }
      let fA : A → ZAliceTy n m ℓ S Msg × (Fin n → ZMod 2) := fun a ↦
        let ω₀ : Sample n m ℓ S G := (a.1, fun _ ↦ 0, a.2.1, a.2.2, false)
        (zAlice P ω₀, targetM ω₀)
      have hmi_prod0 :
          mutualInformation (ν.map fun ω ↦ ((zAlice P ω, targetM ω), sampleX ω)) = 0 := by
        have hlaw : (ν.map fun ω ↦ ((zAlice P ω, targetM ω), sampleX ω)) =
            ((uniformOfFintype A).map fA).bind fun p ↦
              (uniformOfFintype (Fin n → ZMod 2)).map (p, ·) := by
          have h1 : (ν.map fun ω ↦ ((zAlice P ω, targetM ω), sampleX ω)) =
              (ν.map e).map (fun ab ↦ (fA ab.1, ab.2.1)) := by rw [PMF.map_comp]; rfl
          rw [h1, show ν = uniformOfFintype (Sample n m ℓ S G) from rfl,
            uniformOfFintype_map_equiv e, ← uniformOfFintype_prod, PMF.map_bind, PMF.bind_map]
          congr 1 with a : 1
          dsimp only [Function.comp_def]
          rw [← uniformOfFintype_prod_map_fst (α := Fin n → ZMod 2) (β := Bool), PMF.map_comp,
            PMF.map_comp]
          rfl
        rw [hlaw]
        exact mutualInfo_bind_map_prodMk _ _
      have hle := condMutualInfo_map_le_mutualInfo ν (zAlice P) targetM sampleX
      rw [condMutualInformation_swap]
      have hnn : 0 ≤ condMutualInformation (ν.map fun ω ↦ (zAlice P ω, targetM ω, sampleX ω)) :=
        condMutualInfo_nonneg _
      linarith
    -- Pull `targetP` out of conditioning: `I(M_t; U | (zPrefix, P_t, X)) ≤ I((P_t, M_t); U |
    -- (zPrefix, X))`.
    have hpull_P :
        condMutualInformation (ν.map fun ω ↦ ((zAlice P ω, sampleX ω), targetU P ω, targetM ω)) ≤
          condMutualInformation (ν.map fun ω ↦
            ((zPrefix P ω, sampleX ω), (targetP P ω, targetM ω), targetU P ω)) := by
      rw [condMutualInformation_swap ν (fun ω ↦ (zAlice P ω, sampleX ω)) (targetU P) targetM]
      have hreassoc :
          condMutualInformation (ν.map fun ω ↦ ((zAlice P ω, sampleX ω), targetM ω, targetU P ω)) =
            condMutualInformation (ν.map fun ω ↦
              (((zPrefix P ω, sampleX ω), targetP P ω), targetM ω, targetU P ω)) := by
        let eqv : ZAliceTy n m ℓ S Msg × (Fin n → ZMod 2) →
            (((Fin ℓ ↪ Fin m) × Fin ℓ × (Fin ℓ → Option (Msg × S))) × (Fin n → ZMod 2)) × Msg :=
          fun p ↦ (((p.1.1, p.1.2.1, p.1.2.2.1), p.2), p.1.2.2.2)
        have heqv_inj : Function.Injective eqv := by
          intro ⟨⟨r₁, j₁, f₁, m₁⟩, x₁⟩ ⟨⟨r₂, j₂, f₂, m₂⟩, x₂⟩ h
          simp only [eqv, Prod.mk.injEq] at h
          exact Prod.ext (Prod.ext h.1.1.1 (Prod.ext h.1.1.2.1 (Prod.ext h.1.1.2.2 h.2))) h.1.2
        simp only [condMutualInfo_map]
        have e1 : entropy (ν.map fun ω ↦ ((zPrefix P ω, sampleX ω), targetP P ω)) =
            entropy (ν.map fun ω ↦ (zAlice P ω, sampleX ω)) :=
          entropy_map_eq_of_comp ν (F := fun ω ↦ (zAlice P ω, sampleX ω))
            (e := eqv) heqv_inj (fun _ _ ↦ rfl)
        have e2 : entropy (ν.map fun ω ↦ (((zPrefix P ω, sampleX ω), targetP P ω), targetM ω)) =
            entropy (ν.map fun ω ↦ ((zAlice P ω, sampleX ω), targetM ω)) :=
          entropy_map_eq_of_comp ν (F := fun ω ↦ ((zAlice P ω, sampleX ω), targetM ω))
            (e := Prod.map eqv id) (heqv_inj.prodMap Function.injective_id) (fun _ _ ↦ rfl)
        have e3 : entropy (ν.map fun ω ↦ (((zPrefix P ω, sampleX ω), targetP P ω), targetU P ω)) =
            entropy (ν.map fun ω ↦ ((zAlice P ω, sampleX ω), targetU P ω)) :=
          entropy_map_eq_of_comp ν (F := fun ω ↦ ((zAlice P ω, sampleX ω), targetU P ω))
            (e := Prod.map eqv id) (heqv_inj.prodMap Function.injective_id) (fun _ _ ↦ rfl)
        have e4 : entropy (ν.map fun ω ↦
              (((zPrefix P ω, sampleX ω), targetP P ω), targetM ω, targetU P ω)) =
            entropy (ν.map fun ω ↦ ((zAlice P ω, sampleX ω), targetM ω, targetU P ω)) :=
          entropy_map_eq_of_comp ν
            (F := fun ω ↦ ((zAlice P ω, sampleX ω), targetM ω, targetU P ω))
            (e := Prod.map eqv id) (heqv_inj.prodMap Function.injective_id) (fun _ _ ↦ rfl)
        linarith
      have hcr := condMutualInformation_chain_rule ν (fun ω ↦ (zPrefix P ω, sampleX ω))
        targetM (targetP P) (targetU P)
      have hswapPM :
          condMutualInformation (ν.map fun ω ↦
            ((zPrefix P ω, sampleX ω), (targetM ω, targetP P ω), targetU P ω)) =
          condMutualInformation (ν.map fun ω ↦
            ((zPrefix P ω, sampleX ω), (targetP P ω, targetM ω), targetU P ω)) := by
        simp only [condMutualInfo_map]
        have e1 := entropy_map_eq_of_comp ν
          (F := fun ω ↦ ((zPrefix P ω, sampleX ω), (targetM ω, targetP P ω)))
          (e := Prod.map id Prod.swap) (Function.injective_id.prodMap Prod.swap_injective)
          (fun _ _ ↦ rfl)
        have e2 := entropy_map_eq_of_comp ν
          (F := fun ω ↦ ((zPrefix P ω, sampleX ω), (targetM ω, targetP P ω), targetU P ω))
          (e := Prod.map id (Prod.map Prod.swap id))
          (Function.injective_id.prodMap (Prod.swap_injective.prodMap Function.injective_id))
          (fun _ _ ↦ rfl)
        dsimp only [Prod.map, id_eq, Prod.swap] at e1 e2
        linarith
      have hnn : 0 ≤ condMutualInformation (ν.map fun ω ↦
          ((zPrefix P ω, sampleX ω), targetP P ω, targetU P ω)) := condMutualInfo_nonneg _
      linarith
    -- Telescope over `j : Fin ℓ` for each fixed `(ρ, X)`!
    have htel :
        condMutualInformation (ν.map fun ω ↦
            ((zPrefix P ω, sampleX ω), (targetP P ω, targetM ω), targetU P ω)) ≤
          Real.logb 2 (Fintype.card U_ty) / (ℓ : ℝ) := by
      -- Re-encode `targetM` as `targetMS` (injective!) and condition on `((ρ, X), j)`.
      let K := (Fin ℓ ↪ Fin m) × (Fin n → ZMod 2)
      let eK : Sample n m ℓ S G ≃ (K × Fin ℓ) × (G × Bool) :=
        { toFun := fun ω ↦ (((sampleRho ω, sampleX ω), sampleJ ω), (sampleM ω, sampleR ω))
          invFun := fun p ↦ (p.2.1, p.1.1.2, p.1.1.1, p.1.2, p.2.2)
          left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
          right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ ↦ rfl }
      -- Decompose `I((P_t, M_t); U | (ρ, j, prefixPM, X))` by conditioning on `((ρ, X), j)`.
      have hdecomp_K :
          condMutualInformation (ν.map fun ω ↦
              ((zPrefix P ω, sampleX ω), (targetP P ω, targetM ω), targetU P ω)) =
            ∑ rxj : K × Fin ℓ, ((ν.map fun ω ↦ ((sampleRho ω, sampleX ω), sampleJ ω)) rxj).toReal *
              condMutualInformation
                ((conditionalSnd (ν.map fun ω ↦ (((sampleRho ω, sampleX ω), sampleJ ω), ω)) rxj).map
                  fun ω ↦ (prefixPM P ω, (targetP P ω, targetMS ω), targetU P ω)) := by
        -- First replace `targetM` by `targetMS` via `Subtype.val_injective`.
        have hMS :
            condMutualInformation (ν.map fun ω ↦
                ((zPrefix P ω, sampleX ω), (targetP P ω, targetM ω), targetU P ω)) =
            condMutualInformation (ν.map fun ω ↦
                ((((sampleRho ω, sampleX ω), sampleJ ω), prefixPM P ω),
                  (targetP P ω, targetMS ω), targetU P ω)) := by
          let reC : ((Fin ℓ ↪ Fin m) × Fin ℓ × (Fin ℓ → Option (Msg × S))) × (Fin n → ZMod 2) →
              (((Fin ℓ ↪ Fin m) × (Fin n → ZMod 2)) × Fin ℓ) × (Fin ℓ → Option (Msg × S)) :=
            fun p ↦ (((p.1.1, p.2), p.1.2.1), p.1.2.2)
          have hreC_inj : Function.Injective reC := by
            intro ⟨⟨r₁, j₁, f₁⟩, x₁⟩ ⟨⟨r₂, j₂, f₂⟩, x₂⟩ h
            simp only [reC, Prod.mk.injEq] at h
            exact Prod.ext (Prod.ext h.1.1.1 (Prod.ext h.1.2 h.2)) h.1.1.2
          let reA : Msg × S → Msg × (Fin n → ZMod 2) := Prod.map id Subtype.val
          have hreA_inj : Function.Injective reA :=
            Function.injective_id.prodMap Subtype.val_injective
          simp only [condMutualInfo_map]
          have e0 : entropy (ν.map fun ω ↦ (((sampleRho ω, sampleX ω), sampleJ ω), prefixPM P ω)) =
              entropy (ν.map fun ω ↦ (zPrefix P ω, sampleX ω)) :=
            entropy_map_eq_of_comp ν (F := fun ω ↦ (zPrefix P ω, sampleX ω))
              (e := reC) hreC_inj (fun _ _ ↦ rfl)
          have e1 : entropy (ν.map fun ω ↦ ((zPrefix P ω, sampleX ω), (targetP P ω, targetM ω))) =
              entropy (ν.map fun ω ↦ ((((sampleRho ω, sampleX ω), sampleJ ω), prefixPM P ω),
                (targetP P ω, targetMS ω))) := by
            have ea : entropy (ν.map fun ω ↦ ((zPrefix P ω, sampleX ω), (targetP P ω, targetM ω))) =
                entropy (ν.map fun ω ↦ ((zPrefix P ω, sampleX ω), (targetP P ω, targetMS ω))) :=
              entropy_map_eq_of_comp ν
                (F := fun ω ↦ ((zPrefix P ω, sampleX ω), (targetP P ω, targetMS ω)))
                (e := Prod.map id reA) (Function.injective_id.prodMap hreA_inj) (fun _ _ ↦ rfl)
            have eb : entropy (ν.map fun ω ↦
                  ((((sampleRho ω, sampleX ω), sampleJ ω), prefixPM P ω),
                    (targetP P ω, targetMS ω))) =
                entropy (ν.map fun ω ↦ ((zPrefix P ω, sampleX ω), (targetP P ω, targetMS ω))) :=
              entropy_map_eq_of_comp ν
                (F := fun ω ↦ ((zPrefix P ω, sampleX ω), (targetP P ω, targetMS ω)))
                (e := Prod.map reC id) (hreC_inj.prodMap Function.injective_id) (fun _ _ ↦ rfl)
            linarith
          have e2 : entropy (ν.map fun ω ↦
                ((((sampleRho ω, sampleX ω), sampleJ ω), prefixPM P ω), targetU P ω)) =
              entropy (ν.map fun ω ↦ ((zPrefix P ω, sampleX ω), targetU P ω)) :=
            entropy_map_eq_of_comp ν
              (F := fun ω ↦ ((zPrefix P ω, sampleX ω), targetU P ω))
              (e := Prod.map reC id) (hreC_inj.prodMap Function.injective_id) (fun _ _ ↦ rfl)
          have e3 :
              entropy (ν.map fun ω ↦
                ((zPrefix P ω, sampleX ω), (targetP P ω, targetM ω), targetU P ω)) =
              entropy (ν.map fun ω ↦
                ((((sampleRho ω, sampleX ω), sampleJ ω), prefixPM P ω),
                  (targetP P ω, targetMS ω), targetU P ω)) := by
            have ea : entropy (ν.map fun ω ↦
                  ((zPrefix P ω, sampleX ω), (targetP P ω, targetM ω), targetU P ω)) =
                entropy (ν.map fun ω ↦
                  ((zPrefix P ω, sampleX ω), (targetP P ω, targetMS ω), targetU P ω)) :=
              entropy_map_eq_of_comp ν
                (F := fun ω ↦ ((zPrefix P ω, sampleX ω), (targetP P ω, targetMS ω), targetU P ω))
                (e := Prod.map id (Prod.map reA id))
                (Function.injective_id.prodMap (hreA_inj.prodMap Function.injective_id))
                (fun _ _ ↦ rfl)
            have eb : entropy (ν.map fun ω ↦
                  ((((sampleRho ω, sampleX ω), sampleJ ω), prefixPM P ω),
                    (targetP P ω, targetMS ω), targetU P ω)) =
                entropy (ν.map fun ω ↦
                  ((zPrefix P ω, sampleX ω), (targetP P ω, targetMS ω), targetU P ω)) :=
              entropy_map_eq_of_comp ν
                (F := fun ω ↦ ((zPrefix P ω, sampleX ω), (targetP P ω, targetMS ω), targetU P ω))
                (e := Prod.map reC id) (hreC_inj.prodMap Function.injective_id) (fun _ _ ↦ rfl)
            linarith
          linarith
        rw [hMS, condMutualInformation_eq_condEntropy_sub,
          condEntropy_pair_eq_sum ν (fun ω ↦ ((sampleRho ω, sampleX ω), sampleJ ω)) (prefixPM P)
            (fun ω ↦ (targetP P ω, targetMS ω))]
        have hr :
            condEntropy (ν.map fun ω ↦
                (((((sampleRho ω, sampleX ω), sampleJ ω), prefixPM P ω), targetU P ω),
                  (targetP P ω, targetMS ω))) =
            condEntropy (ν.map fun ω ↦
                ((((sampleRho ω, sampleX ω), sampleJ ω), (prefixPM P ω, targetU P ω)),
                  (targetP P ω, targetMS ω))) := by
          simp only [conditionalEntropy, PMF.map_comp]
          have e1 := entropy_map_eq_of_comp ν
            (F := fun ω ↦ (((sampleRho ω, sampleX ω), sampleJ ω), (prefixPM P ω, targetU P ω)))
            (e := (Equiv.prodAssoc _ _ _).symm) (Equiv.prodAssoc _ _ _).symm.injective
            (fun _ _ ↦ rfl)
          have e2 := entropy_map_eq_of_comp ν
            (F := fun ω ↦ ((((sampleRho ω, sampleX ω), sampleJ ω), (prefixPM P ω, targetU P ω)),
              (targetP P ω, targetMS ω)))
            (e := Prod.map (Equiv.prodAssoc _ _ _).symm id)
            ((Equiv.prodAssoc _ _ _).symm.injective.prodMap Function.injective_id)
            (fun _ _ ↦ rfl)
          dsimp only [Prod.map, Equiv.prodAssoc, id_eq, Equiv.coe_fn_symm_mk] at e1 e2
          change entropy (ν.map fun ω ↦ (((((sampleRho ω, sampleX ω), sampleJ ω), prefixPM P ω),
              targetU P ω), (targetP P ω, targetMS ω))) -
            entropy (ν.map fun ω ↦ ((((sampleRho ω, sampleX ω), sampleJ ω), prefixPM P ω),
              targetU P ω)) =
            entropy (ν.map fun ω ↦ ((((sampleRho ω, sampleX ω), sampleJ ω),
              (prefixPM P ω, targetU P ω)), (targetP P ω, targetMS ω))) -
            entropy (ν.map fun ω ↦ (((sampleRho ω, sampleX ω), sampleJ ω),
              (prefixPM P ω, targetU P ω)))
          linarith
        rw [hr, condEntropy_pair_eq_sum ν (fun ω ↦ ((sampleRho ω, sampleX ω), sampleJ ω))
            (fun ω ↦ (prefixPM P ω, targetU P ω)) (fun ω ↦ (targetP P ω, targetMS ω)),
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun rxj _ ↦ ?_
        rw [← mul_sub, ← condMutualInformation_eq_condEntropy_sub]
      rw [hdecomp_K]
      -- On the fiber `((ρ, X), j)`, `M` is uniform on `G`!
      have hmarg_unif :
          (ν.map fun ω ↦ ((sampleRho ω, sampleX ω), sampleJ ω)) =
            uniformOfFintype (K × Fin ℓ) := by
        have hcomp : (ν.map fun ω ↦ ((sampleRho ω, sampleX ω), sampleJ ω)) =
            (ν.map eK).map Prod.fst := by rw [PMF.map_comp]; rfl
        rw [hcomp, show ν = uniformOfFintype (Sample n m ℓ S G) from rfl,
          uniformOfFintype_map_equiv eK, uniformOfFintype_prod_map_fst]
      have hcond_G (rxj : K × Fin ℓ) :
          (conditionalSnd (ν.map fun ω ↦ (((sampleRho ω, sampleX ω), sampleJ ω), ω)) rxj).map
            sampleM = uniformOfFintype G := by
        have hrxj_supp : rxj ∈ (ν.map fun ω ↦ ((sampleRho ω, sampleX ω), sampleJ ω)).support := by
          rw [hmarg_unif]
          exact mem_support_uniformOfFintype rxj
        have hstep1 :
            (conditionalSnd (ν.map fun ω ↦ (((sampleRho ω, sampleX ω), sampleJ ω), ω)) rxj).map
              eK = conditionalSnd ((uniformOfFintype ((K × Fin ℓ) × (G × Bool))).map
                fun p ↦ (p.1, p)) rxj := by
          rw [map_conditionalSnd_eq_conditionalSnd_map ν _ eK hrxj_supp]
          congr 1
          rw [show ν = uniformOfFintype (Sample n m ℓ S G) from rfl,
            ← uniformOfFintype_map_equiv eK, PMF.map_comp]
          rfl
        have hstep2 :
            (conditionalSnd (ν.map fun ω ↦ (((sampleRho ω, sampleX ω), sampleJ ω), ω)) rxj).map
              (fun ω ↦ (sampleM ω, sampleR ω)) = uniformOfFintype (G × Bool) := by
          have hc :
              (conditionalSnd (ν.map fun ω ↦ (((sampleRho ω, sampleX ω), sampleJ ω), ω)) rxj).map
                (fun ω ↦ (sampleM ω, sampleR ω)) =
              ((conditionalSnd (ν.map fun ω ↦ (((sampleRho ω, sampleX ω), sampleJ ω), ω)) rxj).map
                eK).map Prod.snd := by
            rw [PMF.map_comp]; rfl
          rw [hc, hstep1]
          exact conditionalSnd_uniform_prod rxj
        have hcomp :
            (conditionalSnd (ν.map fun ω ↦ (((sampleRho ω, sampleX ω), sampleJ ω), ω)) rxj).map
              sampleM =
            ((conditionalSnd (ν.map fun ω ↦ (((sampleRho ω, sampleX ω), sampleJ ω), ω)) rxj).map
              (fun ω ↦ (sampleM ω, sampleR ω))).map Prod.fst := by
          rw [PMF.map_comp]; rfl
        rw [hcomp, hstep2, uniformOfFintype_prod_map_fst]
      -- Simplify each summand `(rx, j)` using `hcond_G` and telescope over `j : Fin ℓ`!
      rw [hmarg_unif, Fintype.sum_prod_type]
      have hK_card_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
      have hℓ_pos_r : (0 : ℝ) < ℓ := by exact_mod_cast hℓ_pos
      have hsum_rx (rx : K) :
          ∑ j : Fin ℓ,
              ((uniformOfFintype (K × Fin ℓ)) (rx, j)).toReal *
                condMutualInformation
                  ((conditionalSnd (ν.map fun ω ↦ (((sampleRho ω, sampleX ω), sampleJ ω), ω))
                    (rx, j)).map fun ω ↦ (prefixPM P ω, (targetP P ω, targetMS ω), targetU P ω)) ≤
            ((Fintype.card K : ℝ)⁻¹ * (ℓ : ℝ)⁻¹) * Real.logb 2 (Fintype.card U_ty) := by
        have hwt (j : Fin ℓ) :
            ((uniformOfFintype (K × Fin ℓ)) (rx, j)).toReal =
              (Fintype.card K : ℝ)⁻¹ * (ℓ : ℝ)⁻¹ := by
          rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_inv_rev, mul_comm]
        simp_rw [hwt, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hterm_eq (j : Fin ℓ) :
            condMutualInformation
                ((conditionalSnd (ν.map fun ω ↦ (((sampleRho ω, sampleX ω), sampleJ ω), ω))
                  (rx, j)).map fun ω ↦ (prefixPM P ω, (targetP P ω, targetMS ω), targetU P ω)) =
            condMutualInformation ((uniformOfFintype G).map fun M ↦
              ((fun k : Fin ℓ ↦ if k < j then some (P.alice M (rx.1 k), M.1 (rx.1 k)) else none),
                (P.alice M (rx.1 j), M.1 (rx.1 j)), P.merlin M rx.2)) := by
          have hrxj_ne : (ν.map fun ω ↦ ((sampleRho ω, sampleX ω), sampleJ ω)) (rx, j) ≠ 0 := by
            rw [hmarg_unif]
            exact (PMF.mem_support_iff _ _).mp (mem_support_uniformOfFintype (rx, j))
          set q := conditionalSnd (ν.map fun ω ↦ (((sampleRho ω, sampleX ω), sampleJ ω), ω)) (rx, j)
          congr 1
          rw [← hcond_G (rx, j), PMF.map_comp]
          refine map_congr_on_support q _ _ fun ω hω ↦ ?_
          have hEq := eq_of_mem_support_conditionalSnd_map ν
            (fun ω ↦ ((sampleRho ω, sampleX ω), sampleJ ω)) hrxj_ne hω
          have hr : sampleRho ω = rx.1 := (Prod.mk.inj (Prod.mk.inj hEq).1).1
          have hx : sampleX ω = rx.2 := (Prod.mk.inj (Prod.mk.inj hEq).1).2
          have hj : sampleJ ω = j := (Prod.mk.inj hEq).2
          refine Prod.ext (funext fun k ↦ ?_) (Prod.ext ?_ ?_)
          · dsimp only [Function.comp_apply]; rw [prefixPM_apply, hr, hj]
          · exact Prod.ext
              (by dsimp only [Function.comp_apply]; rw [targetP_eq, hr, hj])
              (by dsimp only [Function.comp_apply]; rw [targetMS_eq, hr, hj])
          · dsimp only [Function.comp_apply]; rw [targetU_eq, hx]
        simp_rw [hterm_eq]
        rw [sum_condMutualInformation_prefix_eq (uniformOfFintype G)
          (fun M k ↦ (P.alice M (rx.1 k), M.1 (rx.1 k))) (fun M ↦ P.merlin M rx.2)]
        exact (mutualInfo_le_entropy_map_snd _).trans (entropy_le_log_card _)
      calc ∑ rx : K, ∑ j : Fin ℓ, _
          ≤ ∑ _rx : K, ((Fintype.card K : ℝ)⁻¹ * (ℓ : ℝ)⁻¹) * Real.logb 2 (Fintype.card U_ty) :=
            Finset.sum_le_sum fun rx _ ↦ hsum_rx rx
        _ = (Fintype.card K : ℝ) * (((Fintype.card K : ℝ)⁻¹ * (ℓ : ℝ)⁻¹) *
              Real.logb 2 (Fintype.card U_ty)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = Real.logb 2 (Fintype.card U_ty) / (ℓ : ℝ) := by
            field_simp [hK_card_pos.ne', hℓ_pos_r.ne']
    linarith
  -- Step 4: Combine `hbayes`, `Pr[E = true] ≥ 3/4` (so `1 / Pr[E = true] ≤ 4/3 ≤ 2`), and
  -- `hdirect_sum`!
  have hE_ge : (3 / 4 : ℝ) ≤ (ν.toOuterMeasure evE).toReal :=
    eventE_prob_ge hℓ_pos hℓ_lt hS hG P hbeta
  have hinv_le : 1 / (ν.toOuterMeasure evE).toReal ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hmi_nn : 0 ≤ condMutualInformation
      (ν.map fun ω ↦ (zAlice P ω, targetM ω, (targetU P ω, sampleX ω))) := condMutualInfo_nonneg _
  have h1 : (1 / (ν.toOuterMeasure evE).toReal) *
      condMutualInformation (ν.map fun ω ↦ (zAlice P ω, targetM ω, (targetU P ω, sampleX ω))) ≤
      2 * condMutualInformation (ν.map fun ω ↦ (zAlice P ω, targetM ω, (targetU P ω, sampleX ω))) :=
    mul_le_mul_of_nonneg_right hinv_le hmi_nn
  have h2 : 2 * condMutualInformation
      (ν.map fun ω ↦ (zAlice P ω, targetM ω, (targetU P ω, sampleX ω))) ≤
      2 * (Real.logb 2 (Fintype.card U_ty) / (ℓ : ℝ)) :=
    mul_le_mul_of_nonneg_left hdirect_sum (by norm_num)
  linarith [mul_div_assoc (2 : ℝ) (Real.logb 2 (Fintype.card U_ty)) (ℓ : ℝ)]

end Process

end Papers.arxiv_2509_02730
