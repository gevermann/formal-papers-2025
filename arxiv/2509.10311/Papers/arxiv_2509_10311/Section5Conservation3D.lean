module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Oswald Knoth, Peter
   Spichtinger, Hendrik Ranocha, "Structure-Preserving High-Order Methods for the Compressible
   Euler Equations in Potential Temperature Formulation for Atmospheric Flows",
   arXiv:2509.10311, https://arxiv.org/abs/2509.10311, DOI:
   https://doi.org/10.1016/j.jcp.2026.115221. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10311.Section5Curvilinear3D

/-!
# Section 5: 3D Curvilinear Total-Energy Conservation in `(ρ, ρu, ρv, ρw, ρθ)`

Formalization of **Theorem 5.1** (`section5.tex`, lines 121–171)
on top of `Papers.arxiv_2509_10311.Section5Curvilinear3D`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): `dgsem3d_tec_theta_volume`, `dgsem3d_tec_theta`,
`dgsem3d_tec_etec`, `dgsem3d_periodic_totalEnergy_conserved_theta`, and
`dgsem3d_periodic_totalEnergy_conserved_etec`.
-/

@[expose] public section

open scoped Matrix
open NumericalAnalysis.SummationByParts

namespace Papers.arxiv_2509_10311

/-! ### 1. 3D Periodic Face-Pairing and Algebraic Contraction Helpers -/

section Helpers

private lemma pPrev_pNext3D {M : Fin 3 → ℕ} (hM : ∀ α : Fin 3, 1 ≤ M α) (α : Fin 3)
    (e : ∀ β : Fin 3, Fin (M β)) :
    Function.update (Function.update e α ⟨((e α).1 + 1) % M α, Nat.mod_lt _ (hM α)⟩) α
        ⟨(((Function.update e α ⟨((e α).1 + 1) % M α, Nat.mod_lt _ (hM α)⟩) α).1 + M α - 1) %
          M α, Nat.mod_lt _ (hM α)⟩ = e := by
  have hMα := hM α; ext β; by_cases hβ : β = α
  · subst hβ; simp only [Function.update_self]
    rw [show ((e β).1 + 1) % M β + M β - 1 = ((e β).1 + 1) % M β + (M β - 1) by omega,
      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show (e β).1 + 1 + (M β - 1) = (e β).1 + M β
      by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (e β).2]
  · simp [hβ]

private lemma pNext_bijective3D {M : Fin 3 → ℕ} (hM : ∀ α : Fin 3, 1 ≤ M α) (α : Fin 3) :
    Function.Bijective (fun e : ∀ β : Fin 3, Fin (M β) ↦
      Function.update e α ⟨((e α).1 + 1) % M α, Nat.mod_lt _ (hM α)⟩) := by
  refine ⟨fun a b h ↦ by rw [← pPrev_pNext3D hM α a, ← pPrev_pNext3D hM α b]; simp_rw [h],
    fun e ↦ ⟨Function.update e α ⟨((e α).1 + M α - 1) % M α, Nat.mod_lt _ (hM α)⟩, ?_⟩⟩
  have hMα := hM α; ext β; by_cases hβ : β = α
  · subst hβ; simp only [Function.update_self, Nat.mod_add_mod, show (e β).1 + M β - 1 + 1 =
      (e β).1 + M β by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (e β).2]
  · simp [hβ]

private lemma periodic_interface_relabel3D {E : Type*} [Fintype E] {N : ℕ} (i0 iN : Fin N)
    (next : Fin 3 → E → E) (hbij : ∀ α, Function.Bijective (next α))
    (FL FR : E → Fin 3 → (Fin 3 → Fin N) → ℝ) :
    (∑ e : E, ∑ α : Fin 3, ∑ idx : Fin 3 → Fin N,
        ((if (idx α).1 = i0.1 then FL e α idx else 0) -
          (if (idx α).1 = iN.1 then FR e α idx else 0))) =
      ∑ α : Fin 3, ∑ e : E,
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin 3 → Fin N ↦ (idx α).1 = iN.1),
          (FL (next α e) α (Function.update idx α i0) - FR e α idx) := by
  have hidx α (idx : Fin 3 → Fin N) :
      ((idx α).1 = i0.1 ↔ idx α = i0) ∧ ((idx α).1 = iN.1 ↔ idx α = iN) := by
    simp only [Fin.ext_iff, and_self]
  simp_rw [hidx]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hsh : (∑ e : E, ∑ idx : Fin 3 → Fin N, if idx α = i0 then FL e α idx else 0) =
      ∑ e : E, ∑ idx : Fin 3 → Fin N, if idx α = i0 then FL (next α e) α idx else 0 :=
    (Fintype.sum_bijective (next α) (hbij α) _ _ fun _ ↦ rfl).symm
  simp_rw [Finset.sum_sub_distrib]; rw [hsh, ← Finset.sum_sub_distrib]
  have haxis : ∀ e : E,
      ((∑ idx : Fin 3 → Fin N, if idx α = i0 then FL (next α e) α idx else 0) -
        ∑ idx : Fin 3 → Fin N, if idx α = iN then FR e α idx else 0) =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin 3 → Fin N ↦ idx α = iN),
        (FL (next α e) α (Function.update idx α i0) - FR e α idx) := fun e ↦ by
    let sp := (Equiv.funSplitAt α (Fin N)).symm
    have hs s j : sp (s, j) α = s := by simp [sp, Equiv.funSplitAt, Equiv.piSplitAt]
    have hu s r j : Function.update (sp (s, j)) α r = sp (r, j) := by
      ext β; by_cases hβ : β = α <;> simp [sp, Equiv.funSplitAt, Equiv.piSplitAt, hβ]
    have hsum : ∀ (k : Fin N) (h : (Fin 3 → Fin N) → ℝ),
        (∑ idx : Fin 3 → Fin N, if idx α = k then h idx else 0) =
          ∑ j : {β : Fin 3 // β ≠ α} → Fin N, h (sp (k, j)) := fun k h ↦ by
      rw [← sp.sum_comp, Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_eq_single k (fun s _ h' ↦ by simp [hs, h'])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp [hs])
    have hF := hsum iN (fun idx ↦ FL (next α e) α (Function.update idx α i0) - FR e α idx)
    simp only [hu] at hF; rw [hsum i0, hsum iN, Finset.sum_filter, hF, Finset.sum_sub_distrib]
  simp_rw [haxis, Finset.sum_sub_distrib]

private lemma totalEntropyVarEnergyTheta3D_split_dot (K γ : ℝ) (U : Fin 5 → ℝ) (phi : ℝ)
    (v : Fin 5 → ℝ) :
    totalEntropyVarEnergyTheta3D K γ U phi ⬝ᵥ v =
      entropyVarEnergyTheta3D K γ U ⬝ᵥ v + phi * v 0 := by
  simp only [dotProduct_fin5, totalEntropyVarEnergyTheta3D_zero, totalEntropyVarEnergyTheta3D_one,
    totalEntropyVarEnergyTheta3D_two, totalEntropyVarEnergyTheta3D_three,
    totalEntropyVarEnergyTheta3D_four, entropyVarEnergyTheta3D_zero, entropyVarEnergyTheta3D_one,
    entropyVarEnergyTheta3D_two, entropyVarEnergyTheta3D_three, entropyVarEnergyTheta3D_four]; ring

private lemma totalEntropyVarEnergyTheta3D_dot_geopotential
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (a b : Fin 5 → ℝ) (phiA phiB : ℝ) (l : Fin 3)
    (K γ : ℝ) :
    totalEntropyVarEnergyTheta3D K γ a phiA ⬝ᵥ
        geopotentialBlockFlux3D rhoMean l a b phiA phiB =
      rhoMean a b * velocityComp3D a l * (phiB - phiA) := by
  fin_cases l <;>
    · simp only [dotProduct_fin5, totalEntropyVarEnergyTheta3D_zero,
        totalEntropyVarEnergyTheta3D_one, totalEntropyVarEnergyTheta3D_two,
        totalEntropyVarEnergyTheta3D_three, totalEntropyVarEnergyTheta3D_four,
        geopotentialBlockFlux3D_zero, geopotentialBlockFlux3D_one, geopotentialBlockFlux3D_two,
        geopotentialBlockFlux3D_three, geopotentialBlockFlux3D_four, jump_apply,
        velocityComp3D_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one,
        one_ne_zero, Nat.reduceEqDiff, ↓reduceIte]; ring

private lemma tecBlockFluxTheta3D_fluxPotential_eq {K γ : ℝ} (hγ : 1 < γ)
    {U : Fin 5 → ℝ} (hU : U ∈ admissibleSetTheta3D) (l : Fin 3) :
    fluxPotential (eulerFluxTheta3D K γ l)
      (fun U ↦ (totalEnergyTheta3D K γ U + pressureTheta3D K γ U) * velocityComp3D U l)
      (entropyVarEnergyTheta3D K γ) U = fluxPotentialEnergyTheta3D K γ U l := by
  have hdot := dot5_totalEntropyVarEnergyTheta3D_eulerFluxTheta3D (K := K) hγ hU 0 l
  rw [totalEntropyVarEnergyTheta3D_split_dot, zero_mul, add_zero] at hdot
  rw [fluxPotential_apply, hdot]; ring

private noncomputable def tecPhiPotential3D (K γ : ℝ) (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (a b : Fin 5 → ℝ) (phiA phiB : ℝ) (l : Fin 3) : ℝ :=
  (2⁻¹ : ℝ) * ((entropyVarEnergyTheta3D K γ a + entropyVarEnergyTheta3D K γ b) ⬝ᵥ
      tecBlockFluxTheta3D K γ rhoMean l a b) +
    arithMean phiA phiB * tecBlockFluxTheta3D K γ rhoMean l a b 0 -
    (4⁻¹ : ℝ) * rhoMean a b * (phiB - phiA) * (velocityComp3D b l - velocityComp3D a l)

private lemma tecPhiPotential3D_symm_diag {K γ : ℝ} (hγ : 1 < γ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (hrhoCons : ∀ U ∈ admissibleSetTheta3D, rhoMean U U = U 0)
    (hrhoSym : ∀ a b, rhoMean a b = rhoMean b a) :
    (∀ a b phiA phiB l,
      tecPhiPotential3D K γ rhoMean a b phiA phiB l =
        tecPhiPotential3D K γ rhoMean b a phiB phiA l) ∧
    (∀ U ∈ admissibleSetTheta3D, ∀ phi l,
      tecPhiPotential3D K γ rhoMean U U phi phi l =
        totalEntropyVarEnergyTheta3D K γ U phi ⬝ᵥ eulerFluxTheta3D K γ l U) := by
  refine ⟨fun a b phiA phiB l ↦ ?_, fun U hU phi l ↦ ?_⟩
  · have hsym : tecBlockFluxTheta3D K γ rhoMean l a b = tecBlockFluxTheta3D K γ rhoMean l b a := by
      ext c; fin_cases c <;>
        simp [hrhoSym a b, Real.stolarskyDiffMean_comm, arithMean_apply, mul_comm, add_comm]
    dsimp only [tecPhiPotential3D]
    rw [hsym, add_comm (entropyVarEnergyTheta3D K γ a), arithMean_comm phiA phiB, hrhoSym a b]; ring
  · have hcons := (tecBlockFluxTheta3D_isEC (K := K) hγ hrhoCons hrhoSym l).isConsistent.apply hU
    dsimp only [tecPhiPotential3D]; rw [hcons, totalEntropyVarEnergyTheta3D_split_dot,
      arithMean_self]
    rw [show (entropyVarEnergyTheta3D K γ U + entropyVarEnergyTheta3D K γ U) ⬝ᵥ
        eulerFluxTheta3D K γ l U = 2 * (entropyVarEnergyTheta3D K γ U ⬝ᵥ
        eulerFluxTheta3D K γ l U) by simp only [dotProduct_fin5, Pi.add_apply]; ring]; ring

private lemma free_stream_weighted_sum3D {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x ω : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} (hFSBP : IsFSBPOperator F x ω D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) {Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ}
    (hmetric : SatisfiesMetricIdentities D Ja) (idx : Fin 3 → Fin N) (g : Fin 3 → ℝ) :
    (∑ α : Fin 3, ∑ m : Fin N, D (idx α) m *
        ∑ l : Fin 3, arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) * g l) = 0 := by
  have hf := (satisfiesFreeStreamPreservation_iff D Ja).mp
    (satisfiesFreeStreamPreservation_of_metricIdentities hFSBP h1 hmetric)
  have hf0 := hf 0 idx; have hf1 := hf 1 idx; have hf2 := hf 2 idx
  simp only [sum_fin3_eq] at hf0 hf1 hf2
  simp only [sum_fin3_eq, mul_add, ← mul_assoc, ← Finset.sum_mul, Finset.sum_add_distrib]
  linear_combination g 0 * hf0 + g 1 * hf1 + g 2 * hf2

private lemma interface_tec_theta_cancellation {K γ : ℝ} (hγ : 1 < γ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (hrhoCons : ∀ U ∈ admissibleSetTheta3D, rhoMean U U = U 0)
    (hrhoSym : ∀ a b, rhoMean a b = rhoMean b a)
    {uL uR : Fin 5 → ℝ} (huL : uL ∈ admissibleSetTheta3D) (huR : uR ∈ admissibleSetTheta3D)
    (phiL phiR : ℝ) (l : Fin 3) :
    ((totalEntropyVarEnergyTheta3D K γ uR phiR ⬝ᵥ tecBlockFluxTheta3D K γ rhoMean l uL uR -
        fluxPotentialEnergyTheta3D K γ uR l) +
      (2⁻¹ : ℝ) * (totalEntropyVarEnergyTheta3D K γ uR phiR ⬝ᵥ
        geopotentialBlockFlux3D rhoMean l uR uL phiR phiL)) -
    ((totalEntropyVarEnergyTheta3D K γ uL phiL ⬝ᵥ tecBlockFluxTheta3D K γ rhoMean l uL uR -
        fluxPotentialEnergyTheta3D K γ uL l) +
      (2⁻¹ : ℝ) * (totalEntropyVarEnergyTheta3D K γ uL phiL ⬝ᵥ
        geopotentialBlockFlux3D rhoMean l uL uR phiL phiR)) = 0 := by
  have hTadmor := (tecBlockFluxTheta3D_isEC (K := K) hγ hrhoCons hrhoSym l).tadmor_eq huL huR
  rw [tecBlockFluxTheta3D_fluxPotential_eq hγ huL l,
    tecBlockFluxTheta3D_fluxPotential_eq hγ huR l] at hTadmor
  rw [totalEntropyVarEnergyTheta3D_dot_geopotential rhoMean uR uL phiR phiL l K γ,
    totalEntropyVarEnergyTheta3D_dot_geopotential rhoMean uL uR phiL phiR l K γ,
    totalEntropyVarEnergyTheta3D_split_dot, totalEntropyVarEnergyTheta3D_split_dot,
    hrhoSym uR uL, tecBlockFluxTheta3D_zero]
  have hdot_sub :
      (entropyVarEnergyTheta3D K γ uL - entropyVarEnergyTheta3D K γ uR) ⬝ᵥ
          tecBlockFluxTheta3D K γ rhoMean l uL uR =
        entropyVarEnergyTheta3D K γ uL ⬝ᵥ tecBlockFluxTheta3D K γ rhoMean l uL uR -
          entropyVarEnergyTheta3D K γ uR ⬝ᵥ tecBlockFluxTheta3D K γ rhoMean l uL uR := by
    simp only [dotProduct_fin5, Pi.sub_apply]; ring
  simp only [arithMean_apply]; linear_combination hdot_sub - hTadmor

private lemma vol_line_theta_identity {K γ : ℝ} (hγ : 1 < γ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (hrhoCons : ∀ U ∈ admissibleSetTheta3D, rhoMean U U = U 0)
    (hrhoSym : ∀ a b, rhoMean a b = rhoMean b a)
    (d : ℝ) (JaL JaR : Fin 3 → ℝ) {uL uR : Fin 5 → ℝ}
    (huL : uL ∈ admissibleSetTheta3D) (huR : uR ∈ admissibleSetTheta3D) (phiL phiR : ℝ) :
    d * (totalEntropyVarEnergyTheta3D K γ uL phiL ⬝ᵥ (fun c ↦
        -(∑ l : Fin 3, (JaL l + JaR l) * tecBlockFluxTheta3D K γ rhoMean l uL uR c) -
          ∑ l : Fin 3, arithMean (JaL l) (JaR l) *
            geopotentialBlockFlux3D rhoMean l uL uR phiL phiR c)) =
      d * (∑ l : Fin 3, arithMean (JaL l) (JaR l) *
          (fluxPotentialEnergyTheta3D K γ uL l + fluxPotentialEnergyTheta3D K γ uR l)) -
        2 * (d * ∑ l : Fin 3, arithMean (JaL l) (JaR l) * fluxPotentialEnergyTheta3D K γ uL l) -
        2 * (d * ∑ l : Fin 3, arithMean (JaL l) (JaR l) *
          tecPhiPotential3D K γ rhoMean uL uR phiL phiR l) := by
  have hl : ∀ l : Fin 3,
      (JaL l + JaR l) * (totalEntropyVarEnergyTheta3D K γ uL phiL ⬝ᵥ
          tecBlockFluxTheta3D K γ rhoMean l uL uR) +
        arithMean (JaL l) (JaR l) * (totalEntropyVarEnergyTheta3D K γ uL phiL ⬝ᵥ
          geopotentialBlockFlux3D rhoMean l uL uR phiL phiR) =
        arithMean (JaL l) (JaR l) *
            (fluxPotentialEnergyTheta3D K γ uL l - fluxPotentialEnergyTheta3D K γ uR l) +
          2 * (arithMean (JaL l) (JaR l) * tecPhiPotential3D K γ rhoMean uL uR phiL phiR l) := by
    intro l
    have hTadmor := (tecBlockFluxTheta3D_isEC (K := K) hγ hrhoCons hrhoSym l).tadmor_eq huL huR
    rw [tecBlockFluxTheta3D_fluxPotential_eq hγ huL l,
      tecBlockFluxTheta3D_fluxPotential_eq hγ huR l] at hTadmor
    have hdot_add :
        (entropyVarEnergyTheta3D K γ uL + entropyVarEnergyTheta3D K γ uR) ⬝ᵥ
            tecBlockFluxTheta3D K γ rhoMean l uL uR =
          entropyVarEnergyTheta3D K γ uL ⬝ᵥ tecBlockFluxTheta3D K γ rhoMean l uL uR +
            entropyVarEnergyTheta3D K γ uR ⬝ᵥ tecBlockFluxTheta3D K γ rhoMean l uL uR := by
      simp only [dotProduct_fin5, Pi.add_apply]; ring
    have hdot_sub :
        (entropyVarEnergyTheta3D K γ uL - entropyVarEnergyTheta3D K γ uR) ⬝ᵥ
            tecBlockFluxTheta3D K γ rhoMean l uL uR =
          entropyVarEnergyTheta3D K γ uL ⬝ᵥ tecBlockFluxTheta3D K γ rhoMean l uL uR -
            entropyVarEnergyTheta3D K γ uR ⬝ᵥ tecBlockFluxTheta3D K γ rhoMean l uL uR := by
      simp only [dotProduct_fin5, Pi.sub_apply]; ring
    dsimp only [tecPhiPotential3D]
    rw [totalEntropyVarEnergyTheta3D_split_dot,
      totalEntropyVarEnergyTheta3D_dot_geopotential rhoMean uL uR phiL phiR l K γ,
      hdot_add, ← hTadmor, hdot_sub, tecBlockFluxTheta3D_zero]
    simp only [arithMean_apply]; ring
  rw [show totalEntropyVarEnergyTheta3D K γ uL phiL ⬝ᵥ (fun c ↦
        -(∑ l : Fin 3, (JaL l + JaR l) * tecBlockFluxTheta3D K γ rhoMean l uL uR c) -
          ∑ l : Fin 3, arithMean (JaL l) (JaR l) *
            geopotentialBlockFlux3D rhoMean l uL uR phiL phiR c) =
      -∑ l : Fin 3, ((JaL l + JaR l) * (totalEntropyVarEnergyTheta3D K γ uL phiL ⬝ᵥ
          tecBlockFluxTheta3D K γ rhoMean l uL uR) +
        arithMean (JaL l) (JaR l) * (totalEntropyVarEnergyTheta3D K γ uL phiL ⬝ᵥ
          geopotentialBlockFlux3D rhoMean l uL uR phiL phiR)) by
      simp only [dotProduct_fin5, sum_fin3_eq]; ring]
  simp only [sum_fin3_eq]; linear_combination -d * hl 0 - d * hl 1 - d * hl 2

end Helpers

/-! ### 2. Theorem 5.1: Total-Energy Conservation in `(ρ, ρu, ρv, ρw, ρθ)` -/

section Theorem51

/-- **Theorem 5.1 (Volume SBP contraction, `section5.tex:121-171`)**: for 3D potential-temperature
states `u idx ∈ admissibleSetTheta3D`, diagonal-norm FSBP operator `(F, x, ω, D)` with `1 ∈ F`,
and discrete metric identities `SatisfiesMetricIdentities D Ja`, contracting
`curvilinearNonconsVolRHS3D` against `totalEntropyVarEnergyTheta3D` collapses to the SBP boundary
operator. -/
theorem dgsem3d_tec_theta_volume {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x ω : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {K γ : ℝ} (hγ : 1 < γ) (hN : 2 ≤ N)
    (hFSBP : IsFSBPOperator F x ω D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (hrhoCons : ∀ U ∈ admissibleSetTheta3D, rhoMean U U = U 0)
    (hrhoSym : ∀ a b, rhoMean a b = rhoMean b a)
    (hmetric : SatisfiesMetricIdentities D Ja)
    {u : (Fin 3 → Fin N) → (Fin 5 → ℝ)} (hu : ∀ idx, u idx ∈ admissibleSetTheta3D)
    (phi : (Fin 3 → Fin N) → ℝ) :
    let gBlock l i j := geopotentialBlockFlux3D rhoMean l (u i) (u j) (phi i) (phi j)
    let w idx := totalEntropyVarEnergyTheta3D K γ (u idx) (phi idx)
    (∑ idx : Fin 3 → Fin N, tensorWeight ω idx *
        (w idx ⬝ᵥ curvilinearNonconsVolRHS3D D Ja
          (tecBlockFluxTheta3D K γ rhoMean) gBlock u idx)) =
      -∑ α : Fin 3, ∑ idx : Fin 3 → Fin N,
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) * sbpBoundaryOp N (idx α) (idx α) *
          ∑ l : Fin 3, Ja α l idx *
            (w idx ⬝ᵥ eulerFluxTheta3D K γ l (u idx) -
              fluxPotentialEnergyTheta3D K γ (u idx) l) := by
  dsimp only
  obtain ⟨hΦ_sym, hΦ_diag⟩ := tecPhiPotential3D_symm_diag (K := K) hγ rhoMean hrhoCons hrhoSym
  have hpt idx :
      totalEntropyVarEnergyTheta3D K γ (u idx) (phi idx) ⬝ᵥ
          curvilinearNonconsVolRHS3D D Ja (tecBlockFluxTheta3D K γ rhoMean)
            (fun l i j ↦ geopotentialBlockFlux3D rhoMean l (u i) (u j) (phi i) (phi j)) u idx =
        (∑ α : Fin 3, ∑ m : Fin N, D (idx α) m *
          ∑ l : Fin 3, arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) *
            (fluxPotentialEnergyTheta3D K γ (u idx) l +
              fluxPotentialEnergyTheta3D K γ (u (Function.update idx α m)) l)) -
        2 * ∑ α : Fin 3, ∑ m : Fin N, D (idx α) m *
          ∑ l : Fin 3, arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) *
            tecPhiPotential3D K γ rhoMean (u idx) (u (Function.update idx α m))
              (phi idx) (phi (Function.update idx α m)) l := by
    rw [curvilinearNonconsVolRHS3D_eq_sub_double_sum, dot5_sub_double_sum]
    have hline :
        (∑ α : Fin 3, ∑ m : Fin N, D (idx α) m *
          (totalEntropyVarEnergyTheta3D K γ (u idx) (phi idx) ⬝ᵥ (fun c ↦
            -(∑ l : Fin 3, (Ja α l idx + Ja α l (Function.update idx α m)) *
                tecBlockFluxTheta3D K γ rhoMean l (u idx) (u (Function.update idx α m)) c) -
              ∑ l : Fin 3, arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) *
                geopotentialBlockFlux3D rhoMean l (u idx) (u (Function.update idx α m))
                  (phi idx) (phi (Function.update idx α m)) c))) =
          (∑ α : Fin 3, ∑ m : Fin N, D (idx α) m * (∑ l : Fin 3,
              arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) *
              (fluxPotentialEnergyTheta3D K γ (u idx) l +
                fluxPotentialEnergyTheta3D K γ (u (Function.update idx α m)) l))) -
            2 * (∑ α : Fin 3, ∑ m : Fin N, D (idx α) m * ∑ l : Fin 3,
              arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) *
              fluxPotentialEnergyTheta3D K γ (u idx) l) -
            2 * (∑ α : Fin 3, ∑ m : Fin N, D (idx α) m * ∑ l : Fin 3,
              arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) *
              tecPhiPotential3D K γ rhoMean (u idx) (u (Function.update idx α m))
                (phi idx) (phi (Function.update idx α m)) l) := by
      rw [Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun m _ ↦
        vol_line_theta_identity (K := K) hγ rhoMean hrhoCons hrhoSym (D (idx α) m) (Ja α · idx)
          (Ja α · (Function.update idx α m)) (hu idx) (hu (Function.update idx α m))
          (phi idx) (phi (Function.update idx α m))]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hline, free_stream_weighted_sum3D hFSBP h1 hmetric idx
      (fun l ↦ fluxPotentialEnergyTheta3D K γ (u idx) l)]; ring
  rw [Finset.sum_congr rfl fun idx _ ↦ by rw [hpt idx, mul_sub], Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun idx _ ↦ mul_left_comm (tensorWeight ω idx) 2 _, ← Finset.mul_sum,
    curvilinear_symm_pair_boundary hN hFSBP.sbp_eq
      (fun l idx idx' ↦
        fluxPotentialEnergyTheta3D K γ (u idx) l + fluxPotentialEnergyTheta3D K γ (u idx') l)
      (fun _ _ _ ↦ add_comm _ _),
    curvilinear_symm_pair_boundary hN hFSBP.sbp_eq
      (fun l idx idx' ↦ tecPhiPotential3D K γ rhoMean (u idx) (u idx') (phi idx) (phi idx') l)
      (fun l idx idx' ↦ hΦ_sym (u idx) (u idx') (phi idx) (phi idx') l)]
  have houter : ∀ (X Y Z : Fin 3 → (Fin 3 → Fin N) → ℝ)
      (_ : ∀ α idx, (2⁻¹ : ℝ) * X α idx - 2 * ((2⁻¹ : ℝ) * Y α idx) = -Z α idx),
      (2⁻¹ : ℝ) * (∑ α : Fin 3, ∑ idx : Fin 3 → Fin N,
          (∏ β ∈ Finset.univ.erase α, ω (idx β)) * sbpBoundaryOp N (idx α) (idx α) * X α idx) -
        2 * ((2⁻¹ : ℝ) * ∑ α : Fin 3, ∑ idx : Fin 3 → Fin N,
          (∏ β ∈ Finset.univ.erase α, ω (idx β)) * sbpBoundaryOp N (idx α) (idx α) * Y α idx) =
        -∑ α : Fin 3, ∑ idx : Fin 3 → Fin N,
          (∏ β ∈ Finset.univ.erase α, ω (idx β)) * sbpBoundaryOp N (idx α) (idx α) * Z α idx :=
    fun X Y Z hXYZ ↦ by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun idx _ ↦ by
        linear_combination
          (∏ β ∈ Finset.univ.erase α, ω (idx β)) * sbpBoundaryOp N (idx α) (idx α) * hXYZ α idx
  refine houter _ _ _ fun α idx ↦ ?_
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by
    linear_combination Ja α l idx * (-hΦ_diag (u idx) (hu idx) (phi idx) l)

/-- **Theorem 5.1 (Single-element 3D DGSEM TEC, `section5.tex:121-171`)**: for 3D
potential-temperature states `(ρ, ρu, ρv, ρw, ρθ)`, contracting `curvilinearDGSEMRHS3D` against
`totalEntropyVarEnergyTheta3D` reduces the entire volume and physical boundary flux sum purely to
element-face surface flux terms. -/
theorem dgsem3d_tec_theta {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x ω : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {K γ : ℝ} (hγ : 1 < γ) (hN : 2 ≤ N)
    (hFSBP : IsFSBPOperator F x ω D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (hrhoCons : ∀ U ∈ admissibleSetTheta3D, rhoMean U U = U 0)
    (hrhoSym : ∀ a b, rhoMean a b = rhoMean b a)
    (hmetric : SatisfiesMetricIdentities D Ja)
    (fSurfL fSurfR gSurfL gSurfR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    {u : (Fin 3 → Fin N) → (Fin 5 → ℝ)} (hu : ∀ idx, u idx ∈ admissibleSetTheta3D)
    (phi : (Fin 3 → Fin N) → ℝ) :
    let gBlock l i j := geopotentialBlockFlux3D rhoMean l (u i) (u j) (phi i) (phi j)
    let w idx := totalEntropyVarEnergyTheta3D K γ (u idx) (phi idx)
    (∑ idx : Fin 3 → Fin N, tensorWeight ω idx *
        (w idx ⬝ᵥ curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ)
          (tecBlockFluxTheta3D K γ rhoMean) gBlock fSurfL fSurfR gSurfL gSurfR u idx)) =
      ∑ α : Fin 3, ∑ idx : Fin 3 → Fin N,
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) *
          ((if (idx α).1 = 0 then
              (w idx ⬝ᵥ fSurfL α idx -
                ∑ l : Fin 3, Ja α l idx * fluxPotentialEnergyTheta3D K γ (u idx) l) +
              (2⁻¹ : ℝ) * (w idx ⬝ᵥ gSurfL α idx) else 0) -
           (if (idx α).1 = N - 1 then
              (w idx ⬝ᵥ fSurfR α idx -
                ∑ l : Fin 3, Ja α l idx * fluxPotentialEnergyTheta3D K γ (u idx) l) +
              (2⁻¹ : ℝ) * (w idx ⬝ᵥ gSurfR α idx) else 0)) := by
  dsimp only
  let B α idx := ∑ l : Fin 3, Ja α l idx * (totalEntropyVarEnergyTheta3D K γ (u idx) (phi idx) ⬝ᵥ
    eulerFluxTheta3D K γ l (u idx) - fluxPotentialEnergyTheta3D K γ (u idx) l)
  have hvol := dgsem3d_tec_theta_volume (K := K) hγ hN hFSBP h1 Ja rhoMean hrhoCons hrhoSym
    hmetric hu phi
  dsimp only at hvol
  rw [curvilinearDGSEMRHS3D_split_contract hN hFSBP Ja (eulerFluxTheta3D K γ)
    (tecBlockFluxTheta3D K γ rhoMean) _ fSurfL fSurfR gSurfL gSurfR u _ B 0
    (by rw [add_zero]; exact hvol), add_zero]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
  have hB : B α idx - ∑ l : Fin 3, Ja α l idx *
      (totalEntropyVarEnergyTheta3D K γ (u idx) (phi idx) ⬝ᵥ eulerFluxTheta3D K γ l (u idx)) =
      -∑ l : Fin 3, Ja α l idx * fluxPotentialEnergyTheta3D K γ (u idx) l := by
    simp only [B, mul_sub, Finset.sum_sub_distrib]; ring
  rw [hB]; split_ifs <;> ring

/-- **Theorem 5.1 (ETEC specialization, `section5.tex:121-171`)**: specialization of
`dgsem3d_tec_theta` to `etecRhoMean3D γ`. -/
theorem dgsem3d_tec_etec {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x ω : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {K γ : ℝ} (hγ : 1 < γ) (hN : 2 ≤ N)
    (hFSBP : IsFSBPOperator F x ω D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (hmetric : SatisfiesMetricIdentities D Ja)
    (fSurfL fSurfR gSurfL gSurfR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    {u : (Fin 3 → Fin N) → (Fin 5 → ℝ)} (hu : ∀ idx, u idx ∈ admissibleSetTheta3D)
    (phi : (Fin 3 → Fin N) → ℝ) :
    let gBlock l i j := geopotentialBlockFlux3D (etecRhoMean3D γ) l (u i) (u j) (phi i) (phi j)
    let w idx := totalEntropyVarEnergyTheta3D K γ (u idx) (phi idx)
    (∑ idx : Fin 3 → Fin N, tensorWeight ω idx *
        (w idx ⬝ᵥ curvilinearDGSEMRHS3D ω D Ja (eulerFluxTheta3D K γ)
          (tecBlockFluxTheta3D K γ (etecRhoMean3D γ)) gBlock
          fSurfL fSurfR gSurfL gSurfR u idx)) =
      ∑ α : Fin 3, ∑ idx : Fin 3 → Fin N,
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) *
          ((if (idx α).1 = 0 then
              (w idx ⬝ᵥ fSurfL α idx -
                ∑ l : Fin 3, Ja α l idx * fluxPotentialEnergyTheta3D K γ (u idx) l) +
              (2⁻¹ : ℝ) * (w idx ⬝ᵥ gSurfL α idx) else 0) -
           (if (idx α).1 = N - 1 then
              (w idx ⬝ᵥ fSurfR α idx -
                ∑ l : Fin 3, Ja α l idx * fluxPotentialEnergyTheta3D K γ (u idx) l) +
              (2⁻¹ : ℝ) * (w idx ⬝ᵥ gSurfR α idx) else 0)) :=
  dgsem3d_tec_theta hγ hN hFSBP h1 Ja (etecRhoMean3D γ)
    (fun _ hu' ↦ etecRhoMean3D_consistent hγ hu') (etecRhoMean3D_symmetric γ)
    hmetric fSurfL fSurfR gSurfL gSurfR hu phi

/-- **Theorem 5.1 (3D periodic multi-element TEC, `section5.tex:121-171`)**: across a conforming
periodic 3D grid of `M 0 × M 1 × M 2` curvilinear elements (`∀ α, 1 ≤ M α`, `2 ≤ N`) with
continuous interface metrics `Ja (next α e) α l (idxL α idx) = Ja e α l idx` at `(idx α).1 = N - 1`,
all inter-element face terms cancel identically, conserving global total energy plus geopotential.
-/
theorem dgsem3d_periodic_totalEnergy_conserved_theta
    {M : Fin 3 → ℕ} (hM : ∀ α : Fin 3, 1 ≤ M α) {N : ℕ} (hN : 2 ≤ N)
    {F : Submodule ℝ (ℝ → ℝ)} {x ω : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {K γ : ℝ} (hγ : 1 < γ) (hFSBP : IsFSBPOperator F x ω D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (Ja : (∀ β : Fin 3, Fin (M β)) → Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (hmetric : ∀ e, SatisfiesMetricIdentities D (Ja e))
    (hJa : ∀ e (α l : Fin 3) (idx : Fin 3 → Fin N), (idx α).1 = N - 1 →
      Ja (Function.update e α ⟨((e α).1 + 1) % M α, Nat.mod_lt _ (hM α)⟩)
        α l (Function.update idx α ⟨0, by omega⟩) = Ja e α l idx)
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (hrhoCons : ∀ U ∈ admissibleSetTheta3D, rhoMean U U = U 0)
    (hrhoSym : ∀ a b, rhoMean a b = rhoMean b a)
    {u : (∀ β : Fin 3, Fin (M β)) → (Fin 3 → Fin N) → (Fin 5 → ℝ)}
    (hu : ∀ e idx, u e idx ∈ admissibleSetTheta3D)
    (phi : (∀ β : Fin 3, Fin (M β)) → (Fin 3 → Fin N) → ℝ) :
    let next α e := Function.update e α ⟨((e α).1 + 1) % M α, Nat.mod_lt _ (hM α)⟩
    let prev α e := Function.update e α ⟨((e α).1 + M α - 1) % M α, Nat.mod_lt _ (hM α)⟩
    let idxL (α : Fin 3) (idx : Fin 3 → Fin N) := Function.update idx α ⟨0, by omega⟩
    let idxR (α : Fin 3) (idx : Fin 3 → Fin N) := Function.update idx α ⟨N - 1, by omega⟩
    let JaL e α l idx := arithMean (Ja (prev α e) α l (idxR α idx)) (Ja e α l idx)
    let JaR e α l idx := arithMean (Ja e α l idx) (Ja (next α e) α l (idxL α idx))
    let fSurfL e α idx c :=
      ∑ l, JaL e α l idx * tecBlockFluxTheta3D K γ rhoMean l (u (prev α e) (idxR α idx)) (u e idx) c
    let fSurfR e α idx c :=
      ∑ l, JaR e α l idx * tecBlockFluxTheta3D K γ rhoMean l (u e idx) (u (next α e) (idxL α idx)) c
    let gSurfL e α idx c := ∑ l, JaL e α l idx * geopotentialBlockFlux3D rhoMean l
      (u e idx) (u (prev α e) (idxR α idx)) (phi e idx) (phi (prev α e) (idxR α idx)) c
    let gSurfR e α idx c := ∑ l, JaR e α l idx * geopotentialBlockFlux3D rhoMean l
      (u e idx) (u (next α e) (idxL α idx)) (phi e idx) (phi (next α e) (idxL α idx)) c
    let gBlock e l i j := geopotentialBlockFlux3D rhoMean l (u e i) (u e j) (phi e i) (phi e j)
    let w e idx := totalEntropyVarEnergyTheta3D K γ (u e idx) (phi e idx)
    ∑ e : (∀ β : Fin 3, Fin (M β)), ∑ idx : Fin 3 → Fin N,
      tensorWeight ω idx * (w e idx ⬝ᵥ
        curvilinearDGSEMRHS3D ω D (Ja e) (eulerFluxTheta3D K γ)
          (tecBlockFluxTheta3D K γ rhoMean) (gBlock e)
          (fSurfL e) (fSurfR e) (gSurfL e) (gSurfR e) (u e) idx) = 0 := by
  intro next prev idxL idxR JaL JaR fSurfL fSurfR gSurfL gSurfR gBlock w
  rw [Finset.sum_congr rfl fun e _ ↦
    dgsem3d_tec_theta hγ hN hFSBP h1 (Ja e) rhoMean hrhoCons hrhoSym (hmetric e)
      _ _ _ _ (hu e) (phi e)]
  simp_rw [mul_sub, mul_ite, mul_zero,
    periodic_interface_relabel3D (⟨0, by omega⟩ : Fin N) ⟨N - 1, by omega⟩ next
      (pNext_bijective3D hM)]
  refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun e _ ↦
    Finset.sum_eq_zero fun idx hidx ↦ ?_
  have hidxN : (idx α).1 = N - 1 := (Finset.mem_filter.mp hidx).2
  have hpn : prev α (next α e) = e := pPrev_pNext3D hM α e
  have hidxR_L : idxR α (idxL α idx) = idx := by
    dsimp [idxR, idxL]; rw [Function.update_idem]; ext β; by_cases hβ : β = α <;> simp [hβ, hidxN]
  have hprod : (∏ β ∈ Finset.univ.erase α, ω (idxL α idx β)) =
      ∏ β ∈ Finset.univ.erase α, ω (idx β) :=
    Finset.prod_congr rfl fun β hβ ↦ by simp [idxL, (Finset.mem_erase.mp hβ).1]
  have hJa_eq l : Ja (next α e) α l (idxL α idx) = Ja e α l idx := hJa e α l idx hidxN
  have hJaL_eq l : JaL (next α e) α l (idxL α idx) = Ja e α l idx := by
    simp only [JaL, hpn, hidxR_L, hJa_eq, arithMean_self]
  have hJaR_eq l : JaR e α l idx = Ja e α l idx := by simp only [JaR, hJa_eq, arithMean_self]
  rw [show Function.update idx α ⟨0, by omega⟩ = idxL α idx from rfl, hprod, ← mul_sub]
  refine mul_eq_zero_of_right _ ?_
  simp only [fSurfL, fSurfR, gSurfL, gSurfR, hpn, hidxR_L, hJaL_eq, hJaR_eq, hJa_eq]
  simp_rw [show ∀ (w' : Fin 5 → ℝ) (a : Fin 3 → ℝ) (v : Fin 3 → Fin 5 → ℝ),
      w' ⬝ᵥ (fun c ↦ ∑ l : Fin 3, a l * v l c) = ∑ l : Fin 3, a l * (w' ⬝ᵥ v l) from
    fun w' a v ↦ by simp only [dotProduct_fin5, sum_fin3_eq]; ring, sum_fin3_eq]
  linear_combination
    Ja e α 0 idx * interface_tec_theta_cancellation hγ rhoMean hrhoCons hrhoSym
      (hu e idx) (hu (next α e) (idxL α idx)) (phi e idx) (phi (next α e) (idxL α idx)) 0 +
    Ja e α 1 idx * interface_tec_theta_cancellation hγ rhoMean hrhoCons hrhoSym
      (hu e idx) (hu (next α e) (idxL α idx)) (phi e idx) (phi (next α e) (idxL α idx)) 1 +
    Ja e α 2 idx * interface_tec_theta_cancellation hγ rhoMean hrhoCons hrhoSym
      (hu e idx) (hu (next α e) (idxL α idx)) (phi e idx) (phi (next α e) (idxL α idx)) 2

/-- **Theorem 5.1 (3D periodic multi-element ETEC conservation, `section5.tex:121-171`)**:
specialization of `dgsem3d_periodic_totalEnergy_conserved_theta` to `etecRhoMean3D γ`. -/
theorem dgsem3d_periodic_totalEnergy_conserved_etec
    {M : Fin 3 → ℕ} (hM : ∀ α : Fin 3, 1 ≤ M α) {N : ℕ} (hN : 2 ≤ N)
    {F : Submodule ℝ (ℝ → ℝ)} {x ω : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    {K γ : ℝ} (hγ : 1 < γ) (hFSBP : IsFSBPOperator F x ω D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (Ja : (∀ β : Fin 3, Fin (M β)) → Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (hmetric : ∀ e, SatisfiesMetricIdentities D (Ja e))
    (hJa : ∀ e (α l : Fin 3) (idx : Fin 3 → Fin N), (idx α).1 = N - 1 →
      Ja (Function.update e α ⟨((e α).1 + 1) % M α, Nat.mod_lt _ (hM α)⟩)
        α l (Function.update idx α ⟨0, by omega⟩) = Ja e α l idx)
    {u : (∀ β : Fin 3, Fin (M β)) → (Fin 3 → Fin N) → (Fin 5 → ℝ)}
    (hu : ∀ e idx, u e idx ∈ admissibleSetTheta3D)
    (phi : (∀ β : Fin 3, Fin (M β)) → (Fin 3 → Fin N) → ℝ) :
    let next α e := Function.update e α ⟨((e α).1 + 1) % M α, Nat.mod_lt _ (hM α)⟩
    let prev α e := Function.update e α ⟨((e α).1 + M α - 1) % M α, Nat.mod_lt _ (hM α)⟩
    let idxL (α : Fin 3) (idx : Fin 3 → Fin N) := Function.update idx α ⟨0, by omega⟩
    let idxR (α : Fin 3) (idx : Fin 3 → Fin N) := Function.update idx α ⟨N - 1, by omega⟩
    let JaL e α l idx := arithMean (Ja (prev α e) α l (idxR α idx)) (Ja e α l idx)
    let JaR e α l idx := arithMean (Ja e α l idx) (Ja (next α e) α l (idxL α idx))
    let fSurfL e α idx c := ∑ l, JaL e α l idx *
      tecBlockFluxTheta3D K γ (etecRhoMean3D γ) l (u (prev α e) (idxR α idx)) (u e idx) c
    let fSurfR e α idx c := ∑ l, JaR e α l idx *
      tecBlockFluxTheta3D K γ (etecRhoMean3D γ) l (u e idx) (u (next α e) (idxL α idx)) c
    let gSurfL e α idx c := ∑ l, JaL e α l idx * geopotentialBlockFlux3D (etecRhoMean3D γ) l
      (u e idx) (u (prev α e) (idxR α idx)) (phi e idx) (phi (prev α e) (idxR α idx)) c
    let gSurfR e α idx c := ∑ l, JaR e α l idx * geopotentialBlockFlux3D (etecRhoMean3D γ) l
      (u e idx) (u (next α e) (idxL α idx)) (phi e idx) (phi (next α e) (idxL α idx)) c
    let gBlock e l i j :=
      geopotentialBlockFlux3D (etecRhoMean3D γ) l (u e i) (u e j) (phi e i) (phi e j)
    let w e idx := totalEntropyVarEnergyTheta3D K γ (u e idx) (phi e idx)
    ∑ e : (∀ β : Fin 3, Fin (M β)), ∑ idx : Fin 3 → Fin N,
      tensorWeight ω idx * (w e idx ⬝ᵥ
        curvilinearDGSEMRHS3D ω D (Ja e) (eulerFluxTheta3D K γ)
          (tecBlockFluxTheta3D K γ (etecRhoMean3D γ)) (gBlock e)
          (fSurfL e) (fSurfR e) (gSurfL e) (gSurfR e) (u e) idx) = 0 :=
  dgsem3d_periodic_totalEnergy_conserved_theta hM hN hγ hFSBP h1 Ja hmetric hJa
    (etecRhoMean3D γ) (fun _ hu' ↦ etecRhoMean3D_consistent hγ hu')
    (etecRhoMean3D_symmetric γ) hu phi

end Theorem51

end Papers.arxiv_2509_10311
