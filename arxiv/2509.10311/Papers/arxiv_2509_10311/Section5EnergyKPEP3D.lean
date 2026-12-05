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
# Section 5: 3D Curvilinear Total-Energy Conservation and KPEP

Formalization of **Theorem 5.2** and **Theorem 5.3** (`section5.tex`,
lines 172–190) on top of `Papers.arxiv_2509_10311.Section5Curvilinear3D`, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- **Theorem 5.2** (`(ρ, ρu, ρv, ρw, ρE)`): `dgsem3d_tec_energy_volume`, `dgsem3d_tec_energy`, and
  `dgsem3d_periodic_totalEnergy_conserved_energy`.
- **Theorem 5.3** (KPEP): `dgsem3d_kpep_volume`, `dgsem3d_kpep`, and `dgsem3d_kpep_periodic`.
-/

@[expose] public section

open scoped Matrix
open NumericalAnalysis.SummationByParts

namespace Papers.arxiv_2509_10311

/-! ### 1. 3D Periodic Multi-Element Face-Pairing Helpers -/

private lemma dot_delta_fin3 (v : Fin 3 → ℝ) (P : ℝ) (l : Fin 3) :
    v 0 * (if (0 : Fin 3) = l then P else 0) + v 1 * (if (1 : Fin 3) = l then P else 0) +
      v 2 * (if (2 : Fin 3) = l then P else 0) = P * v l := by
  fin_cases l <;> simp <;> ring

private lemma dot_geopotential_fin3 (v : Fin 3 → ℝ) (g : ℝ) (l : Fin 3) :
    v 0 * (if l = 0 then g else 0) + v 1 * (if l = 1 then g else 0) +
      v 2 * (if l = 2 then g else 0) = g * v l := by
  fin_cases l <;> simp <;> ring

private lemma dot5_sum_fin3 (w : Fin 5 → ℝ) (a : Fin 3 → ℝ) (v : Fin 3 → Fin 5 → ℝ) :
    w ⬝ᵥ (fun c ↦ ∑ l : Fin 3, a l * v l c) = ∑ l : Fin 3, a l * (w ⬝ᵥ v l) := by
  simp only [dotProduct_fin5, sum_fin3_eq]; ring

private lemma vel_sq_sum (U : Fin 5 → ℝ) :
    ((U 1) ^ 2 + (U 2) ^ 2 + (U 3) ^ 2) / (U 0) ^ 2 =
      (velocityComp3D U 0) ^ 2 + (velocityComp3D U 1) ^ 2 + (velocityComp3D U 2) ^ 2 := by
  simp only [velocityComp3D_zero, velocityComp3D_one, velocityComp3D_two]; ring

private lemma sum_mul_neg_two {N : ℕ} (ω : Fin N → ℝ) (T : (Fin 3 → Fin N) → ℝ) :
    (∑ idx : Fin 3 → Fin N, tensorWeight ω idx * (-2 * T idx)) =
      -2 * ∑ idx : Fin 3 → Fin N, tensorWeight ω idx * T idx := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma pPrev_pNext {M : Fin 3 → ℕ} (hM : ∀ α : Fin 3, 1 ≤ M α) (α : Fin 3)
    (e : ∀ β : Fin 3, Fin (M β)) :
    Function.update (Function.update e α ⟨((e α).1 + 1) % M α, Nat.mod_lt _ (hM α)⟩) α
        ⟨(((Function.update e α ⟨((e α).1 + 1) % M α, Nat.mod_lt _ (hM α)⟩) α).1 + M α - 1) %
          M α, Nat.mod_lt _ (hM α)⟩ = e := by
  have hMα := hM α; ext β; by_cases hβ : β = α
  · rw [hβ]; simp only [Function.update_self]
    rw [show ((e α).1 + 1) % M α + M α - 1 = ((e α).1 + 1) % M α + (M α - 1) by omega,
      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show (e α).1 + 1 + (M α - 1) = (e α).1 + M α
      by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (e α).2]
  · simp [hβ]

private lemma pNext_pPrev {M : Fin 3 → ℕ} (hM : ∀ α : Fin 3, 1 ≤ M α) (α : Fin 3)
    (e : ∀ β : Fin 3, Fin (M β)) :
    Function.update (Function.update e α ⟨((e α).1 + M α - 1) % M α, Nat.mod_lt _ (hM α)⟩) α
        ⟨(((Function.update e α ⟨((e α).1 + M α - 1) % M α, Nat.mod_lt _ (hM α)⟩) α).1 + 1) %
          M α, Nat.mod_lt _ (hM α)⟩ = e := by
  have hMα := hM α; ext β; by_cases hβ : β = α
  · rw [hβ]; simp only [Function.update_self]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show (e α).1 + M α - 1 + 1 = (e α).1 + M α
      by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (e α).2]
  · simp [hβ]

private lemma pNext_bijective {M : Fin 3 → ℕ} (hM : ∀ α : Fin 3, 1 ≤ M α) (α : Fin 3) :
    Function.Bijective (fun e : ∀ β : Fin 3, Fin (M β) ↦
      Function.update e α ⟨((e α).1 + 1) % M α, Nat.mod_lt _ (hM α)⟩) :=
  ⟨fun a b h ↦ by
      rw [← pPrev_pNext hM α a, ← pPrev_pNext hM α b,
        show Function.update a α ⟨((a α).1 + 1) % M α, _⟩ =
          Function.update b α ⟨((b α).1 + 1) % M α, _⟩ from h],
   fun e ↦ ⟨Function.update e α ⟨((e α).1 + M α - 1) % M α, Nat.mod_lt _ (hM α)⟩,
      pNext_pPrev hM α e⟩⟩

private lemma sum_face_pair_axis {N : ℕ} (i0 iN : Fin N) (α : Fin 3)
    (gL gR : (Fin 3 → Fin N) → ℝ) :
    ((∑ idx : Fin 3 → Fin N, if idx α = i0 then gL idx else 0) -
        ∑ idx : Fin 3 → Fin N, if idx α = iN then gR idx else 0) =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin 3 → Fin N ↦ idx α = iN),
        (gL (Function.update idx α i0) - gR idx) := by
  let sp := (Equiv.funSplitAt α (Fin N)).symm
  have hs s j : sp (s, j) α = s := by simp [sp, Equiv.funSplitAt, Equiv.piSplitAt]
  have hu s r j : Function.update (sp (s, j)) α r = sp (r, j) := by
    ext β; by_cases hβ : β = α <;> simp [sp, Equiv.funSplitAt, Equiv.piSplitAt, hβ]
  have hsum k (h : (Fin 3 → Fin N) → ℝ) :
      (∑ idx : Fin 3 → Fin N, if idx α = k then h idx else 0) =
        ∑ j : {β : Fin 3 // β ≠ α} → Fin N, h (sp (k, j)) := by
    rw [← sp.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_eq_single k
      (fun s _ h' ↦ by simp [hs, h']) (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp [hs])
  have hF := hsum iN (fun idx ↦ gL (Function.update idx α i0) - gR idx)
  simp only [hu] at hF; rw [hsum i0 gL, hsum iN gR, Finset.sum_filter, hF, Finset.sum_sub_distrib]

private lemma periodic_interface_relabel {E : Type*} [Fintype E] {N : ℕ} (i0 iN : Fin N)
    (next : Fin 3 → E → E) (hbij : ∀ α, Function.Bijective (next α))
    (FL FR : E → Fin 3 → (Fin 3 → Fin N) → ℝ) :
    (∑ e : E, ∑ α : Fin 3, ∑ idx : Fin 3 → Fin N,
        ((if (idx α).1 = i0.1 then FL e α idx else 0) -
          (if (idx α).1 = iN.1 then FR e α idx else 0))) =
      ∑ α : Fin 3, ∑ e : E,
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin 3 → Fin N ↦ (idx α).1 = iN.1),
          (FL (next α e) α (Function.update idx α i0) - FR e α idx) := by
  have hidx (α : Fin 3) (idx : Fin 3 → Fin N) :
      ((idx α).1 = i0.1 ↔ idx α = i0) ∧ ((idx α).1 = iN.1 ↔ idx α = iN) := by
    simp only [Fin.ext_iff, and_self]
  simp_rw [hidx]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp_rw [Finset.sum_sub_distrib]
  have hsh : (∑ e : E, ∑ idx : Fin 3 → Fin N, if idx α = i0 then FL e α idx else 0) =
      ∑ e : E, ∑ idx : Fin 3 → Fin N, if idx α = i0 then FL (next α e) α idx else 0 :=
    (Fintype.sum_bijective (next α) (hbij α) _ _ fun _ ↦ rfl).symm
  rw [hsh, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun e _ ↦ sum_face_pair_axis i0 iN α _ _]
  simp only [Finset.sum_sub_distrib]

private lemma periodic_dgsem3d_interface_sum
    {E : Type*} [Fintype E] {N : ℕ} (hN : 2 ≤ N) (ω : Fin N → ℝ) (next prev : Fin 3 → E → E)
    (hpn : ∀ α e, prev α (next α e) = e) (hbij : ∀ α, Function.Bijective (next α))
    (Ja : E → Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (gSB : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ → ℝ → (Fin 5 → ℝ))
    (u w : E → (Fin 3 → Fin N) → (Fin 5 → ℝ)) (phi : E → (Fin 3 → Fin N) → ℝ) :
    let idxL α (idx : Fin 3 → Fin N) := Function.update idx α ⟨0, by omega⟩
    let idxR α (idx : Fin 3 → Fin N) := Function.update idx α ⟨N - 1, by omega⟩
    let JaL e α l idx := arithMean (Ja (prev α e) α l (idxR α idx)) (Ja e α l idx)
    let JaR e α l idx := arithMean (Ja e α l idx) (Ja (next α e) α l (idxL α idx))
    (∑ e : E, ∑ α : Fin 3, ∑ idx : Fin 3 → Fin N,
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) *
          ((if (idx α).1 = 0 then
              w e idx ⬝ᵥ (fun c ↦ ∑ l : Fin 3, JaL e α l idx *
                fBlock l (u (prev α e) (idxR α idx)) (u e idx) c) +
              (2⁻¹ : ℝ) * (w e idx ⬝ᵥ (fun c ↦ ∑ l : Fin 3, JaL e α l idx *
                gSB l (u e idx) (u (prev α e) (idxR α idx))
                  (phi e idx) (phi (prev α e) (idxR α idx)) c)) else 0) -
           (if (idx α).1 = N - 1 then
              w e idx ⬝ᵥ (fun c ↦ ∑ l : Fin 3, JaR e α l idx *
                fBlock l (u e idx) (u (next α e) (idxL α idx)) c) +
              (2⁻¹ : ℝ) * (w e idx ⬝ᵥ (fun c ↦ ∑ l : Fin 3, JaR e α l idx *
                gSB l (u e idx) (u (next α e) (idxL α idx))
                  (phi e idx) (phi (next α e) (idxL α idx)) c)) else 0))) =
      ∑ α : Fin 3, ∑ e : E,
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin 3 → Fin N ↦ (idx α).1 = N - 1),
          (∏ β ∈ Finset.univ.erase α, ω (idx β)) * ∑ l : Fin 3, JaR e α l idx *
            ((w (next α e) (idxL α idx) ⬝ᵥ fBlock l (u e idx) (u (next α e) (idxL α idx)) +
              (2⁻¹ : ℝ) * (w (next α e) (idxL α idx) ⬝ᵥ gSB l (u (next α e) (idxL α idx))
                (u e idx) (phi (next α e) (idxL α idx)) (phi e idx))) -
             (w e idx ⬝ᵥ fBlock l (u e idx) (u (next α e) (idxL α idx)) +
              (2⁻¹ : ℝ) * (w e idx ⬝ᵥ gSB l (u e idx) (u (next α e) (idxL α idx))
                (phi e idx) (phi (next α e) (idxL α idx))))) := by
  intro idxL idxR JaL JaR
  simp_rw [mul_sub, mul_ite, mul_zero,
    periodic_interface_relabel (⟨0, by omega⟩ : Fin N) ⟨N - 1, by omega⟩ next hbij]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun e _ ↦
    Finset.sum_congr rfl fun idx hidx ↦ ?_
  have hidxN : (idx α).1 = N - 1 := (Finset.mem_filter.mp hidx).2
  have h0eq (h0 : 0 < N) : Function.update idx α ⟨0, h0⟩ = idxL α idx := rfl
  have hidxR_L : idxR α (idxL α idx) = idx := by
    dsimp [idxR, idxL]; rw [Function.update_idem]; ext β; by_cases hβ : β = α <;> simp [hβ, hidxN]
  have hprod : (∏ β ∈ Finset.univ.erase α, ω (idxL α idx β)) =
      ∏ β ∈ Finset.univ.erase α, ω (idx β) :=
    Finset.prod_congr rfl fun β hβ ↦ by simp [idxL, (Finset.mem_erase.mp hβ).1]
  have hJa l : JaL (next α e) α l (idxL α idx) = JaR e α l idx := by
    dsimp [JaL, JaR]; rw [hpn α e, hidxR_L]
  simp only [h0eq, hprod, ← mul_sub]; congr 1
  simp only [hJa, hpn α e, hidxR_L, dot5_sum_fin3, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-! ### 2. Theorem 5.2: Total-Energy Conservation in `(ρ, ρu, ρv, ρw, ρE)` -/

/-- **Theorem 5.2 (Volume SBP contraction, `section5.tex:172-177`)**: for 3D total-energy states
`(ρ, ρu, ρv, ρw, ρE)`, contracting `curvilinearNonconsVolRHS3D` (with
`geopotentialEnergyBlockFlux3D`) against `totalEntropyVarEnergy3D` collapses via
`curvilinear_symm_pair_boundary` to the SBP boundary operator. -/
theorem dgsem3d_tec_energy_volume {N : ℕ} (hN : 2 ≤ N)
    {ω : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hsbp : stiffnessMatrix ω D + (stiffnessMatrix ω D)ᵀ = sbpBoundaryOp N)
    (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ) (γ : ℝ) {Ω : Set (Fin 5 → ℝ)}
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (hcons : ∀ l : Fin 3, IsConsistentFlux Ω (eulerFluxEnergy3D γ l) (fBlock l))
    (hsym : ∀ l : Fin 3, IsSymmetricFlux Ω (fBlock l))
    {u : (Fin 3 → Fin N) → (Fin 5 → ℝ)} (hu : ∀ idx, u idx ∈ Ω) (phi : (Fin 3 → Fin N) → ℝ) :
    let gBlock l i j := geopotentialEnergyBlockFlux3D rhoMean fBlock l (u i) (u j) (phi i) (phi j)
    (∑ idx : Fin 3 → Fin N, tensorWeight ω idx *
        (totalEntropyVarEnergy3D (u idx) (phi idx) ⬝ᵥ
          curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx)) =
      -∑ α : Fin 3, ∑ idx : Fin 3 → Fin N,
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) * sbpBoundaryOp N (idx α) (idx α) *
          ∑ l : Fin 3, Ja α l idx *
            (totalEntropyVarEnergy3D (u idx) (phi idx) ⬝ᵥ eulerFluxEnergy3D γ l (u idx)) := by
  intro gBlock
  let Φ l idx idx' := fBlock l (u idx) (u idx') 4 +
    arithMean (phi idx) (phi idx') * fBlock l (u idx) (u idx') 0
  have hΦ_sym l idx idx' : Φ l idx idx' = Φ l idx' idx := by
    have hv := (hsym l).apply (hu idx) (hu idx')
    simp only [Φ, congr_fun hv 0, congr_fun hv 4, arithMean_apply]; ring
  have hpt idx : totalEntropyVarEnergy3D (u idx) (phi idx) ⬝ᵥ
        curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx =
      -2 * ∑ α : Fin 3, ∑ m : Fin N, D (idx α) m * ∑ l : Fin 3,
        arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) *
          Φ l idx (Function.update idx α m) := by
    rw [curvilinearNonconsVolRHS3D_eq_sub_double_sum, dot5_sub_double_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [dotProduct_fin5, totalEntropyVarEnergy3D_zero, totalEntropyVarEnergy3D_one,
      totalEntropyVarEnergy3D_two, totalEntropyVarEnergy3D_three, totalEntropyVarEnergy3D_four,
      gBlock, geopotentialEnergyBlockFlux3D_zero, geopotentialEnergyBlockFlux3D_four,
      jump_apply, arithMean_apply, Φ, sum_fin3_eq]; ring
  simp_rw [hpt]; rw [sum_mul_neg_two, curvilinear_symm_pair_boundary hN hsbp Φ hΦ_sym]
  have hdiag idx l :
      Φ l idx idx = totalEntropyVarEnergy3D (u idx) (phi idx) ⬝ᵥ eulerFluxEnergy3D γ l (u idx) := by
    have hcc := (hcons l).apply (hu idx)
    simp only [Φ, congr_fun hcc 0, congr_fun hcc 4, arithMean_apply, dotProduct_fin5,
      totalEntropyVarEnergy3D_zero, totalEntropyVarEnergy3D_one, totalEntropyVarEnergy3D_two,
      totalEntropyVarEnergy3D_three, totalEntropyVarEnergy3D_four]; ring
  simp_rw [hdiag]; ring

/-- **Theorem 5.2 (Single-element 3D DGSEM TEC, `section5.tex:172-177`)**: contracting the full
semi-discrete operator `curvilinearDGSEMRHS3D` for `(ρ, ρu, ρv, ρw, ρE)` against
`totalEntropyVarEnergy3D` via `curvilinearDGSEMRHS3D_split_contract` reduces purely to
element-face surface flux terms. -/
theorem dgsem3d_tec_energy {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x ω : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x ω D)
    (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ) (γ : ℝ) {Ω : Set (Fin 5 → ℝ)}
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (hcons : ∀ l : Fin 3, IsConsistentFlux Ω (eulerFluxEnergy3D γ l) (fBlock l))
    (hsym : ∀ l : Fin 3, IsSymmetricFlux Ω (fBlock l))
    (fSurfL fSurfR gSurfL gSurfR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    {u : (Fin 3 → Fin N) → (Fin 5 → ℝ)} (hu : ∀ idx, u idx ∈ Ω) (phi : (Fin 3 → Fin N) → ℝ) :
    let gBlock l i j := geopotentialEnergyBlockFlux3D rhoMean fBlock l (u i) (u j) (phi i) (phi j)
    let w idx := totalEntropyVarEnergy3D (u idx) (phi idx)
    (∑ idx : Fin 3 → Fin N, tensorWeight ω idx *
        (w idx ⬝ᵥ curvilinearDGSEMRHS3D ω D Ja (eulerFluxEnergy3D γ) fBlock gBlock
          fSurfL fSurfR gSurfL gSurfR u idx)) =
      ∑ α : Fin 3, ∑ idx : Fin 3 → Fin N,
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) *
          ((if (idx α).1 = 0 then
              w idx ⬝ᵥ fSurfL α idx + (2⁻¹ : ℝ) * (w idx ⬝ᵥ gSurfL α idx) else 0) -
           (if (idx α).1 = N - 1 then
              w idx ⬝ᵥ fSurfR α idx + (2⁻¹ : ℝ) * (w idx ⬝ᵥ gSurfR α idx) else 0)) := by
  dsimp only
  let B α idx := ∑ l : Fin 3, Ja α l idx *
    (totalEntropyVarEnergy3D (u idx) (phi idx) ⬝ᵥ eulerFluxEnergy3D γ l (u idx))
  have hvol := dgsem3d_tec_energy_volume hN hFSBP.sbp_eq Ja γ rhoMean fBlock hcons hsym hu phi
  dsimp only at hvol
  rw [curvilinearDGSEMRHS3D_split_contract hN hFSBP Ja (eulerFluxEnergy3D γ) fBlock _
    fSurfL fSurfR gSurfL gSurfR u _ B 0 (by rw [add_zero]; exact hvol), add_zero]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
  dsimp only [B]; simp only [sub_self, add_zero]

/-- **Theorem 5.2 (3D periodic multi-element TEC, `section5.tex:172-177`)**: across a periodic 3D
grid of `M 0 × M 1 × M 2` curvilinear elements (`∀ α, 1 ≤ M α`, `2 ≤ N`), inter-element face
terms cancel identically, conserving global total energy plus geopotential. -/
theorem dgsem3d_periodic_totalEnergy_conserved_energy
    {M : Fin 3 → ℕ} (hM : ∀ α : Fin 3, 1 ≤ M α) {N : ℕ} (hN : 2 ≤ N)
    {F : Submodule ℝ (ℝ → ℝ)} {x ω : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hFSBP : IsFSBPOperator F x ω D)
    (Ja : (∀ β : Fin 3, Fin (M β)) → Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ) (γ : ℝ)
    {Ω : Set (Fin 5 → ℝ)} (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (hcons : ∀ l : Fin 3, IsConsistentFlux Ω (eulerFluxEnergy3D γ l) (fBlock l))
    (hsym : ∀ l : Fin 3, IsSymmetricFlux Ω (fBlock l))
    {u : (∀ β : Fin 3, Fin (M β)) → (Fin 3 → Fin N) → (Fin 5 → ℝ)} (hu : ∀ e idx, u e idx ∈ Ω)
    (phi : (∀ β : Fin 3, Fin (M β)) → (Fin 3 → Fin N) → ℝ) :
    let next α e := Function.update e α ⟨((e α).1 + 1) % M α, Nat.mod_lt _ (hM α)⟩
    let prev α e := Function.update e α ⟨((e α).1 + M α - 1) % M α, Nat.mod_lt _ (hM α)⟩
    let idxL (α : Fin 3) (idx : Fin 3 → Fin N) := Function.update idx α ⟨0, by omega⟩
    let idxR (α : Fin 3) (idx : Fin 3 → Fin N) := Function.update idx α ⟨N - 1, by omega⟩
    let JaL e α l idx := arithMean (Ja (prev α e) α l (idxR α idx)) (Ja e α l idx)
    let JaR e α l idx := arithMean (Ja e α l idx) (Ja (next α e) α l (idxL α idx))
    let fSurfL e α idx c := ∑ l, JaL e α l idx * fBlock l (u (prev α e) (idxR α idx)) (u e idx) c
    let fSurfR e α idx c := ∑ l, JaR e α l idx * fBlock l (u e idx) (u (next α e) (idxL α idx)) c
    let gSurfL e α idx c := ∑ l, JaL e α l idx * geopotentialEnergyBlockFlux3D rhoMean fBlock l
      (u e idx) (u (prev α e) (idxR α idx)) (phi e idx) (phi (prev α e) (idxR α idx)) c
    let gSurfR e α idx c := ∑ l, JaR e α l idx * geopotentialEnergyBlockFlux3D rhoMean fBlock l
      (u e idx) (u (next α e) (idxL α idx)) (phi e idx) (phi (next α e) (idxL α idx)) c
    let gBlock e l i j :=
      geopotentialEnergyBlockFlux3D rhoMean fBlock l (u e i) (u e j) (phi e i) (phi e j)
    ∑ e : (∀ β : Fin 3, Fin (M β)), ∑ idx : Fin 3 → Fin N,
      tensorWeight ω idx * (totalEntropyVarEnergy3D (u e idx) (phi e idx) ⬝ᵥ
        curvilinearDGSEMRHS3D ω D (Ja e) (eulerFluxEnergy3D γ) fBlock (gBlock e)
          (fSurfL e) (fSurfR e) (gSurfL e) (gSurfR e) (u e) idx) = 0 := by
  intro next prev idxL idxR JaL JaR fSurfL fSurfR gSurfL gSurfR gBlock
  rw [Finset.sum_congr rfl fun e _ ↦
      dgsem3d_tec_energy hN hFSBP (Ja e) γ rhoMean fBlock hcons hsym _ _ _ _ (hu e) (phi e),
    periodic_dgsem3d_interface_sum hN ω next prev (pPrev_pNext hM) (pNext_bijective hM) Ja fBlock
      (geopotentialEnergyBlockFlux3D rhoMean fBlock) u
      (fun e idx ↦ totalEntropyVarEnergy3D (u e idx) (phi e idx)) phi]
  refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun e _ ↦
    Finset.sum_eq_zero fun idx _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ ↦ by
      have h0 := congr_fun ((hsym l).apply (hu (next α e) (idxL α idx)) (hu e idx)) 0
      dsimp only [idxL] at h0
      simp only [dotProduct_fin5, totalEntropyVarEnergy3D_zero, totalEntropyVarEnergy3D_one,
        totalEntropyVarEnergy3D_two, totalEntropyVarEnergy3D_three, totalEntropyVarEnergy3D_four,
        geopotentialEnergyBlockFlux3D_zero, geopotentialEnergyBlockFlux3D_four, jump_apply]
      rw [h0]; ring)

/-! ### 3. Theorem 5.3: Kinetic+Potential Energy Preservation (KPEP) -/

private lemma kpEntropyVar3D_dot_fPhys
    (p : (Fin 5 → ℝ) → ℝ) (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    {U : Fin 5 → ℝ} (hU0 : U 0 ≠ 0) (l : Fin 3)
    (hf0 : fPhys l U 0 = U ⟨l.1 + 1, by omega⟩)
    (hfMom : ∀ d : Fin 3, fPhys l U ⟨d.1 + 1, by omega⟩ =
        U ⟨l.1 + 1, by omega⟩ * velocityComp3D U d + (if d = l then p U else 0)) (phi : ℝ) :
    kpEntropyVar3D U phi ⬝ᵥ fPhys l U =
      ((2⁻¹ : ℝ) * (U 0 * ((velocityComp3D U 0) ^ 2 + (velocityComp3D U 1) ^ 2 +
          (velocityComp3D U 2) ^ 2)) + U 0 * phi + p U) * velocityComp3D U l := by
  have hm0 := hfMom 0; have hm1 := hfMom 1; have hm2 := hfMom 2
  change fPhys l U 1 = _ at hm0; change fPhys l U 2 = _ at hm1; change fPhys l U 3 = _ at hm2
  have hvel : U ⟨l.1 + 1, by omega⟩ = U 0 * velocityComp3D U l := by
    rw [velocityComp3D_apply, mul_div_cancel₀ _ hU0]
  simp only [dotProduct_fin5, kpEntropyVar3D_zero, kpEntropyVar3D_one, kpEntropyVar3D_two,
    kpEntropyVar3D_three, kpEntropyVar3D_four, hf0, hm0, hm1, hm2, hvel, vel_sq_sum]
  linear_combination dot_delta_fin3 (velocityComp3D U) (p U) l

private lemma kpEntropyVar3D_dot_kpep_pair
    (p : (Fin 5 → ℝ) → ℝ) (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (hKEP : IsKEPBlockFlux3D p fBlock) {uA uB : Fin 5 → ℝ} (phiA phiB : ℝ) (l : Fin 3)
    (hfRho : fBlock l uA uB 0 =
      rhoMean uA uB * arithMean (velocityComp3D uA l) (velocityComp3D uB l)) :
    2 * (kpEntropyVar3D uA phiA ⬝ᵥ fBlock l uA uB) +
        (kpEntropyVar3D uA phiA ⬝ᵥ geopotentialBlockFlux3D rhoMean l uA uB phiA phiB) =
      2 * ((2⁻¹ : ℝ) * fBlock l uA uB 0 * (velocityComp3D uA 0 * velocityComp3D uB 0 +
              velocityComp3D uA 1 * velocityComp3D uB 1 +
                velocityComp3D uA 2 * velocityComp3D uB 2) +
          (2⁻¹ : ℝ) * rhoMean uA uB * (phiA * velocityComp3D uB l + phiB * velocityComp3D uA l) +
          (2⁻¹ : ℝ) * (p uA * velocityComp3D uB l + p uB * velocityComp3D uA l)) +
        p uA * (velocityComp3D uA l - velocityComp3D uB l) := by
  have hm := (isKEPBlockFlux3D_iff p fBlock).mp hKEP l
  have hm0 := hm 0 uA uB; have hm1 := hm 1 uA uB; have hm2 := hm 2 uA uB
  change fBlock l uA uB 1 = _ at hm0; change fBlock l uA uB 2 = _ at hm1
  change fBlock l uA uB 3 = _ at hm2
  have hd := dot_delta_fin3 (velocityComp3D uA) (arithMean (p uA) (p uB)) l
  have hg := dot_geopotential_fin3 (velocityComp3D uA) (rhoMean uA uB * jump phiA phiB) l
  simp only [dotProduct_fin5, kpEntropyVar3D_zero, kpEntropyVar3D_one, kpEntropyVar3D_two,
    kpEntropyVar3D_three, kpEntropyVar3D_four, geopotentialBlockFlux3D_zero,
    geopotentialBlockFlux3D_one, geopotentialBlockFlux3D_two, geopotentialBlockFlux3D_three,
    geopotentialBlockFlux3D_four, hm0, hm1, hm2, vel_sq_sum]
  simp only [arithMean_apply, jump_apply] at hd hg hfRho ⊢
  linear_combination 2 * hd + hg + 2 * phiA * hfRho

/-- **Theorem 5.3 (Volume SBP contraction, `section5.tex:173-182`)**: under `IsKEPBlockFlux3D`
and `SatisfiesMetricIdentities`, contracting `curvilinearNonconsVolRHS3D` (with
`geopotentialBlockFlux3D`) against `kpEntropyVar3D` separates into the SBP boundary flux term plus
discrete volume pressure-dilatation work. -/
theorem dgsem3d_kpep_volume {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x ω : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x ω D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ) (hmetric : SatisfiesMetricIdentities D Ja)
    (p : (Fin 5 → ℝ) → ℝ) {Ω : Set (Fin 5 → ℝ)} (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) (hKEP : IsKEPBlockFlux3D p fBlock)
    (hfRho : ∀ l : Fin 3, ∀ a ∈ Ω, ∀ b ∈ Ω,
      fBlock l a b 0 = rhoMean a b * arithMean (velocityComp3D a l) (velocityComp3D b l))
    (hrhoCons : ∀ U ∈ Ω, rhoMean U U = U 0) (hrhoSym : ∀ a ∈ Ω, ∀ b ∈ Ω, rhoMean a b = rhoMean b a)
    {u : (Fin 3 → Fin N) → (Fin 5 → ℝ)} (hu : ∀ idx, u idx ∈ Ω) (phi : (Fin 3 → Fin N) → ℝ) :
    let gBlock l i j := geopotentialBlockFlux3D rhoMean l (u i) (u j) (phi i) (phi j)
    let kpFlux l idx := ((2⁻¹ : ℝ) * (u idx 0 * ((velocityComp3D (u idx) 0) ^ 2 +
          (velocityComp3D (u idx) 1) ^ 2 + (velocityComp3D (u idx) 2) ^ 2)) +
        u idx 0 * phi idx + p (u idx)) * velocityComp3D (u idx) l
    (∑ idx : Fin 3 → Fin N, tensorWeight ω idx *
        (kpEntropyVar3D (u idx) (phi idx) ⬝ᵥ
          curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx)) =
      (-∑ α : Fin 3, ∑ idx : Fin 3 → Fin N,
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) * sbpBoundaryOp N (idx α) (idx α) *
          ∑ l : Fin 3, Ja α l idx * kpFlux l idx) +
      ∑ idx : Fin 3 → Fin N, tensorWeight ω idx *
        (p (u idx) * ∑ α : Fin 3, ∑ m : Fin N, D (idx α) m *
          ∑ l : Fin 3, arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) *
            velocityComp3D (u (Function.update idx α m)) l) := by
  intro gBlock kpFlux
  let Φ l idx idx' := (2⁻¹ : ℝ) * fBlock l (u idx) (u idx') 0 *
      (velocityComp3D (u idx) 0 * velocityComp3D (u idx') 0 + velocityComp3D (u idx) 1 *
        velocityComp3D (u idx') 1 + velocityComp3D (u idx) 2 * velocityComp3D (u idx') 2) +
    (2⁻¹ : ℝ) * rhoMean (u idx) (u idx') * (phi idx * velocityComp3D (u idx') l +
      phi idx' * velocityComp3D (u idx) l) +
    (2⁻¹ : ℝ) * (p (u idx) * velocityComp3D (u idx') l + p (u idx') * velocityComp3D (u idx) l)
  have hΦ_sym l idx idx' : Φ l idx idx' = Φ l idx' idx := by
    simp only [Φ, hfRho l _ (hu idx) _ (hu idx'), hfRho l _ (hu idx') _ (hu idx),
      hrhoSym _ (hu idx) _ (hu idx'), arithMean_apply]; ring
  have hfs := satisfiesFreeStreamPreservation_of_metricIdentities hFSBP h1 hmetric
  have hpt idx : kpEntropyVar3D (u idx) (phi idx) ⬝ᵥ
        curvilinearNonconsVolRHS3D D Ja fBlock gBlock u idx =
      (-2 * ∑ α : Fin 3, ∑ m : Fin N, D (idx α) m * ∑ l : Fin 3,
        arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) *
          Φ l idx (Function.update idx α m)) +
      p (u idx) * ∑ α : Fin 3, ∑ m : Fin N, D (idx α) m * ∑ l : Fin 3,
        arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) *
          velocityComp3D (u (Function.update idx α m)) l := by
    rw [curvilinearNonconsVolRHS3D_eq_sub_double_sum, dot5_sub_double_sum]
    have hline α m : let idx' := Function.update idx α m
        D (idx α) m * (kpEntropyVar3D (u idx) (phi idx) ⬝ᵥ (fun c ↦
          -(∑ l, (Ja α l idx + Ja α l idx') * fBlock l (u idx) (u idx') c) -
            ∑ l, arithMean (Ja α l idx) (Ja α l idx') * gBlock l idx idx' c)) =
        (-2 * (D (idx α) m * ∑ l, arithMean (Ja α l idx) (Ja α l idx') * Φ l idx idx')) +
          (p (u idx) * (D (idx α) m * ∑ l,
              arithMean (Ja α l idx) (Ja α l idx') * velocityComp3D (u idx') l) -
           p (u idx) * (D (idx α) m * ∑ l,
              arithMean (Ja α l idx) (Ja α l idx') * velocityComp3D (u idx) l)) := by
      intro idx'
      have hl l : (Ja α l idx + Ja α l idx') *
            (kpEntropyVar3D (u idx) (phi idx) ⬝ᵥ fBlock l (u idx) (u idx')) +
          arithMean (Ja α l idx) (Ja α l idx') *
            (kpEntropyVar3D (u idx) (phi idx) ⬝ᵥ gBlock l idx idx') =
          2 * (arithMean (Ja α l idx) (Ja α l idx') * Φ l idx idx') + arithMean (Ja α l idx)
            (Ja α l idx') * (p (u idx) * (velocityComp3D (u idx) l -
              velocityComp3D (u idx') l)) := by
        rw [show Ja α l idx + Ja α l idx' = 2 * arithMean (Ja α l idx) (Ja α l idx') by
          simp only [arithMean_apply]; ring]
        dsimp only [gBlock]; linear_combination arithMean (Ja α l idx) (Ja α l idx') *
          kpEntropyVar3D_dot_kpep_pair p rhoMean fBlock hKEP (phi idx) (phi idx') l
            (hfRho l _ (hu idx) _ (hu idx'))
      have hdot : kpEntropyVar3D (u idx) (phi idx) ⬝ᵥ (fun c ↦ -(∑ l, (Ja α l idx + Ja α l idx') *
            fBlock l (u idx) (u idx') c) - ∑ l, arithMean (Ja α l idx) (Ja α l idx') *
              gBlock l idx idx' c) = -∑ l, ((Ja α l idx + Ja α l idx') *
                (kpEntropyVar3D (u idx) (phi idx) ⬝ᵥ fBlock l (u idx) (u idx')) +
              arithMean (Ja α l idx) (Ja α l idx') *
                (kpEntropyVar3D (u idx) (phi idx) ⬝ᵥ gBlock l idx idx')) := by
        simp only [dotProduct_fin5, sum_fin3_eq]; ring
      rw [hdot]; simp_rw [hl, sum_fin3_eq]; ring
    simp_rw [hline, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hfree : (∑ α : Fin 3, ∑ m : Fin N, D (idx α) m * ∑ l : Fin 3, arithMean (Ja α l idx)
        (Ja α l (Function.update idx α m)) * velocityComp3D (u idx) l) = 0 := by
      have hf := (satisfiesFreeStreamPreservation_iff D Ja).mp hfs
      have hf0 := hf 0 idx; have hf1 := hf 1 idx; have hf2 := hf 2 idx
      simp only [sum_fin3_eq] at hf0 hf1 hf2
      simp only [sum_fin3_eq, mul_add, ← mul_assoc, ← Finset.sum_mul, Finset.sum_add_distrib]
      linear_combination velocityComp3D (u idx) 0 * hf0 +
        velocityComp3D (u idx) 1 * hf1 + velocityComp3D (u idx) 2 * hf2
    rw [hfree, mul_zero, sub_zero]
  simp_rw [hpt, mul_add, Finset.sum_add_distrib]
  congr 1; rw [sum_mul_neg_two, curvilinear_symm_pair_boundary hN hFSBP.sbp_eq Φ hΦ_sym]
  have hdiag idx l : Φ l idx idx = kpFlux l idx := by
    simp only [Φ, kpFlux, hfRho l _ (hu idx) _ (hu idx), hrhoCons _ (hu idx), arithMean_self]; ring
  simp_rw [hdiag]; ring

/-- **Theorem 5.3 (Single-element 3D DGSEM KPEP, `section5.tex:173-182`)**: contracting
`curvilinearDGSEMRHS3D` against `kpEntropyVar3D` via `curvilinearDGSEMRHS3D_split_contract` reduces
to element-face boundary fluxes plus discrete volume pressure-dilatation work. -/
theorem dgsem3d_kpep {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x ω : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x ω D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ) (hmetric : SatisfiesMetricIdentities D Ja)
    (p : (Fin 5 → ℝ) → ℝ) {Ω : Set (Fin 5 → ℝ)} (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) (hKEP : IsKEPBlockFlux3D p fBlock)
    (hfRho : ∀ l : Fin 3, ∀ a ∈ Ω, ∀ b ∈ Ω,
      fBlock l a b 0 = rhoMean a b * arithMean (velocityComp3D a l) (velocityComp3D b l))
    (hrhoCons : ∀ U ∈ Ω, rhoMean U U = U 0) (hrhoSym : ∀ a ∈ Ω, ∀ b ∈ Ω, rhoMean a b = rhoMean b a)
    (hfPhys0 : ∀ l : Fin 3, ∀ U ∈ Ω, U 0 ≠ 0 → fPhys l U 0 = U ⟨l.1 + 1, by omega⟩)
    (hfPhysMom : ∀ l d : Fin 3, ∀ U ∈ Ω, U 0 ≠ 0 → fPhys l U ⟨d.1 + 1, by omega⟩ =
        U ⟨l.1 + 1, by omega⟩ * velocityComp3D U d + (if d = l then p U else 0))
    (fSurfL fSurfR gSurfL gSurfR : Fin 3 → (Fin 3 → Fin N) → (Fin 5 → ℝ))
    {u : (Fin 3 → Fin N) → (Fin 5 → ℝ)} (hu : ∀ idx, u idx ∈ Ω) (hu0 : ∀ idx, u idx 0 ≠ 0)
    (phi : (Fin 3 → Fin N) → ℝ) :
    let gBlock l i j := geopotentialBlockFlux3D rhoMean l (u i) (u j) (phi i) (phi j)
    let w idx := kpEntropyVar3D (u idx) (phi idx)
    (∑ idx : Fin 3 → Fin N, tensorWeight ω idx *
        (w idx ⬝ᵥ curvilinearDGSEMRHS3D ω D Ja fPhys fBlock gBlock
          fSurfL fSurfR gSurfL gSurfR u idx)) =
      (∑ α : Fin 3, ∑ idx : Fin 3 → Fin N,
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) *
          ((if (idx α).1 = 0 then
              w idx ⬝ᵥ fSurfL α idx + (2⁻¹ : ℝ) * (w idx ⬝ᵥ gSurfL α idx) else 0) -
           (if (idx α).1 = N - 1 then
              w idx ⬝ᵥ fSurfR α idx + (2⁻¹ : ℝ) * (w idx ⬝ᵥ gSurfR α idx) else 0))) +
      ∑ idx : Fin 3 → Fin N, tensorWeight ω idx *
        (p (u idx) * ∑ α : Fin 3, ∑ m : Fin N, D (idx α) m *
          ∑ l : Fin 3, arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) *
            velocityComp3D (u (Function.update idx α m)) l) := by
  dsimp only
  let B α idx := ∑ l : Fin 3, Ja α l idx * (kpEntropyVar3D (u idx) (phi idx) ⬝ᵥ fPhys l (u idx))
  let C := ∑ idx : Fin 3 → Fin N, tensorWeight ω idx * (p (u idx) * ∑ α : Fin 3, ∑ m : Fin N,
    D (idx α) m * ∑ l : Fin 3, arithMean (Ja α l idx) (Ja α l (Function.update idx α m)) *
      velocityComp3D (u (Function.update idx α m)) l)
  have hB_eq idx l : _ = kpEntropyVar3D (u idx) (phi idx) ⬝ᵥ fPhys l (u idx) :=
    (kpEntropyVar3D_dot_fPhys p fPhys (hu0 idx) l
      (hfPhys0 l _ (hu idx) (hu0 idx)) (fun d ↦ hfPhysMom l d _ (hu idx) (hu0 idx))
      (phi idx)).symm
  have hvol := dgsem3d_kpep_volume hN hFSBP h1 Ja hmetric p rhoMean fBlock hKEP
    hfRho hrhoCons hrhoSym hu phi
  dsimp only at hvol; simp_rw [hB_eq] at hvol
  rw [curvilinearDGSEMRHS3D_split_contract hN hFSBP Ja fPhys fBlock _
    fSurfL fSurfR gSurfL gSurfR u _ B C hvol]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun idx _ ↦ by
    dsimp only [B]; simp only [sub_self, add_zero]

private lemma interface_kpep_cancellation
    (p : (Fin 5 → ℝ) → ℝ) (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    {Ω : Set (Fin 5 → ℝ)} (hKEP : IsKEPBlockFlux3D p fBlock)
    (hfRho : ∀ l : Fin 3, ∀ a ∈ Ω, ∀ b ∈ Ω,
      fBlock l a b 0 = rhoMean a b * arithMean (velocityComp3D a l) (velocityComp3D b l))
    (hrhoSym : ∀ a ∈ Ω, ∀ b ∈ Ω, rhoMean a b = rhoMean b a)
    {uM uP : Fin 5 → ℝ} (huM : uM ∈ Ω) (huP : uP ∈ Ω) (phiM phiP : ℝ) (l : Fin 3) :
    (kpEntropyVar3D uP phiP ⬝ᵥ fBlock l uM uP +
        (2⁻¹ : ℝ) * (kpEntropyVar3D uP phiP ⬝ᵥ
          geopotentialBlockFlux3D rhoMean l uP uM phiP phiM)) -
      (kpEntropyVar3D uM phiM ⬝ᵥ fBlock l uM uP +
        (2⁻¹ : ℝ) * (kpEntropyVar3D uM phiM ⬝ᵥ
          geopotentialBlockFlux3D rhoMean l uM uP phiM phiP)) =
      arithMean (p uM) (p uP) * jump (velocityComp3D uM l) (velocityComp3D uP l) := by
  have hm := (isKEPBlockFlux3D_iff p fBlock).mp hKEP l
  have hm0 := hm 0 uM uP; have hm1 := hm 1 uM uP; have hm2 := hm 2 uM uP
  change fBlock l uM uP 1 = _ at hm0; change fBlock l uM uP 2 = _ at hm1
  change fBlock l uM uP 3 = _ at hm2
  have hf0 := hfRho l uM huM uP huP; have hsym := hrhoSym uP huP uM huM
  have hdP := dot_delta_fin3 (velocityComp3D uP) (arithMean (p uM) (p uP)) l
  have hdM := dot_delta_fin3 (velocityComp3D uM) (arithMean (p uM) (p uP)) l
  have hgP := dot_geopotential_fin3 (velocityComp3D uP) (rhoMean uP uM * jump phiP phiM) l
  have hgM := dot_geopotential_fin3 (velocityComp3D uM) (rhoMean uM uP * jump phiM phiP) l
  simp only [dotProduct_fin5, kpEntropyVar3D_zero, kpEntropyVar3D_one, kpEntropyVar3D_two,
    kpEntropyVar3D_three, kpEntropyVar3D_four, geopotentialBlockFlux3D_zero,
    geopotentialBlockFlux3D_one, geopotentialBlockFlux3D_two, geopotentialBlockFlux3D_three,
    geopotentialBlockFlux3D_four, hm0, hm1, hm2, vel_sq_sum]
  simp only [arithMean_apply, jump_apply, hsym] at hdP hdM hgP hgM hf0 ⊢
  linear_combination hdP - hdM + (2⁻¹ : ℝ) * (hgP - hgM) + (phiP - phiM) * hf0

/-- **Theorem 5.3 (3D periodic multi-element KPEP, `section5.tex:173-182`)**: across a periodic 3D
grid of curvilinear elements, kinetic and potential inter-element face fluxes telescope identically,
leaving only the global discrete pressure-dilatation work sum. -/
theorem dgsem3d_kpep_periodic
    {M : Fin 3 → ℕ} (hM : ∀ α : Fin 3, 1 ≤ M α) {N : ℕ} (hN : 2 ≤ N)
    {F : Submodule ℝ (ℝ → ℝ)} {x ω : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hFSBP : IsFSBPOperator F x ω D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (Ja : (∀ β : Fin 3, Fin (M β)) → Fin 3 → Fin 3 → (Fin 3 → Fin N) → ℝ)
    (hmetric : ∀ e, SatisfiesMetricIdentities D (Ja e))
    (p : (Fin 5 → ℝ) → ℝ) {Ω : Set (Fin 5 → ℝ)} (fPhys : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (rhoMean : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (fBlock : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)) (hKEP : IsKEPBlockFlux3D p fBlock)
    (hfRho : ∀ l : Fin 3, ∀ a ∈ Ω, ∀ b ∈ Ω,
      fBlock l a b 0 = rhoMean a b * arithMean (velocityComp3D a l) (velocityComp3D b l))
    (hrhoCons : ∀ U ∈ Ω, rhoMean U U = U 0) (hrhoSym : ∀ a ∈ Ω, ∀ b ∈ Ω, rhoMean a b = rhoMean b a)
    (hfPhys0 : ∀ l : Fin 3, ∀ U ∈ Ω, U 0 ≠ 0 → fPhys l U 0 = U ⟨l.1 + 1, by omega⟩)
    (hfPhysMom : ∀ l d : Fin 3, ∀ U ∈ Ω, U 0 ≠ 0 → fPhys l U ⟨d.1 + 1, by omega⟩ =
        U ⟨l.1 + 1, by omega⟩ * velocityComp3D U d + (if d = l then p U else 0))
    {u : (∀ β : Fin 3, Fin (M β)) → (Fin 3 → Fin N) → (Fin 5 → ℝ)}
    (hu : ∀ e idx, u e idx ∈ Ω) (hu0 : ∀ e idx, u e idx 0 ≠ 0)
    (phi : (∀ β : Fin 3, Fin (M β)) → (Fin 3 → Fin N) → ℝ) :
    let next α e := Function.update e α ⟨((e α).1 + 1) % M α, Nat.mod_lt _ (hM α)⟩
    let prev α e := Function.update e α ⟨((e α).1 + M α - 1) % M α, Nat.mod_lt _ (hM α)⟩
    let idxL (α : Fin 3) (idx : Fin 3 → Fin N) := Function.update idx α ⟨0, by omega⟩
    let idxR (α : Fin 3) (idx : Fin 3 → Fin N) := Function.update idx α ⟨N - 1, by omega⟩
    let JaL e α l idx := arithMean (Ja (prev α e) α l (idxR α idx)) (Ja e α l idx)
    let JaR e α l idx := arithMean (Ja e α l idx) (Ja (next α e) α l (idxL α idx))
    let fSurfL e α idx c := ∑ l, JaL e α l idx * fBlock l (u (prev α e) (idxR α idx)) (u e idx) c
    let fSurfR e α idx c := ∑ l, JaR e α l idx * fBlock l (u e idx) (u (next α e) (idxL α idx)) c
    let gSurfL e α idx c := ∑ l, JaL e α l idx * geopotentialBlockFlux3D rhoMean l
      (u e idx) (u (prev α e) (idxR α idx)) (phi e idx) (phi (prev α e) (idxR α idx)) c
    let gSurfR e α idx c := ∑ l, JaR e α l idx * geopotentialBlockFlux3D rhoMean l
      (u e idx) (u (next α e) (idxL α idx)) (phi e idx) (phi (next α e) (idxL α idx)) c
    let gBlock e l i j := geopotentialBlockFlux3D rhoMean l (u e i) (u e j) (phi e i) (phi e j)
    (∑ e : (∀ β : Fin 3, Fin (M β)), ∑ idx : Fin 3 → Fin N,
        tensorWeight ω idx * (kpEntropyVar3D (u e idx) (phi e idx) ⬝ᵥ
          curvilinearDGSEMRHS3D ω D (Ja e) fPhys fBlock (gBlock e)
            (fSurfL e) (fSurfR e) (gSurfL e) (gSurfR e) (u e) idx)) =
      (∑ α : Fin 3, ∑ e : (∀ β : Fin 3, Fin (M β)),
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin 3 → Fin N ↦ (idx α).1 = N - 1),
          (∏ β ∈ Finset.univ.erase α, ω (idx β)) * ∑ l : Fin 3, JaR e α l idx *
              arithMean (p (u e idx)) (p (u (next α e) (idxL α idx))) *
              jump (velocityComp3D (u e idx) l)
                (velocityComp3D (u (next α e) (idxL α idx)) l)) +
      ∑ e : (∀ β : Fin 3, Fin (M β)), ∑ idx : Fin 3 → Fin N, tensorWeight ω idx *
        (p (u e idx) * ∑ α : Fin 3, ∑ m : Fin N, D (idx α) m *
          ∑ l : Fin 3, arithMean (Ja e α l idx) (Ja e α l (Function.update idx α m)) *
            velocityComp3D (u e (Function.update idx α m)) l) := by
  intro next prev idxL idxR JaL JaR fSurfL fSurfR gSurfL gSurfR gBlock
  rw [Finset.sum_congr rfl fun e _ ↦ dgsem3d_kpep hN hFSBP h1 (Ja e) (hmetric e) p fPhys rhoMean
      fBlock hKEP hfRho hrhoCons hrhoSym hfPhys0 hfPhysMom _ _ _ _ (hu e) (hu0 e) (phi e),
    Finset.sum_add_distrib]
  congr 1; rw [periodic_dgsem3d_interface_sum hN ω next prev (pPrev_pNext hM) (pNext_bijective hM)
    Ja fBlock (geopotentialBlockFlux3D rhoMean) u (fun e idx ↦ kpEntropyVar3D (u e idx) (phi e idx))
    phi]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun e _ ↦
    Finset.sum_congr rfl fun idx _ ↦ congrArg _ (Finset.sum_congr rfl fun l _ ↦ by
      rw [interface_kpep_cancellation p rhoMean fBlock hKEP hfRho hrhoSym
        (hu e idx) (hu (next α e) (idxL α idx)) (phi e idx) (phi (next α e) (idxL α idx)) l]
      ring)

end Papers.arxiv_2509_10311
