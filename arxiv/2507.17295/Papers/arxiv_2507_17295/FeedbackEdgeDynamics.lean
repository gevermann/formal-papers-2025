module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengjie Yang, Ching Hua Lee, "Beyond
   symmetry protection: Robust feedback-enforced edge states in non-Hermitian stacked quantum
   spin Hall systems", arXiv:2507.17295 (v3), https://arxiv.org/abs/2507.17295v3, DOI:
   https://doi.org/10.1016/j.newton.2026.100726. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17295.StackedEdgeTheory
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Early-Time Spreading, Sublattice Site Counts, and Feedback-Enforced Edge Localization

This module formalizes the real-space dynamical robustness of the four-layer non-Hermitian
stacked-QSH model (`stackedQshRealSpaceOBC`, `timeEvolution`, `edgeOccupationRatio`,
`edgeOccupationRatioOn`, `mooreEdgeOccupationRatio`) under standard Lean axioms:

1. **Edge-vs.-bulk amplification gap ($\Delta\gamma$)**:
   - `edgeBulkGrowthGap`, `spectralEdgeBulkGrowthGap`, `spectralEdgeBulkGrowthGap_pos_iff`.
2. **Schr\"{o}dinger differential equation & early-time non-directional bulk spreading**:
   - `hasDerivAt_timeEvolution`, `hasDerivAt_timeEvolution_zero`,
     `stackedQshRealSpaceOBC_velocity_cardinal_neighbors` (Supplemental Material Section S6).
3. **Asymptotic feedback-enforced edge dominance & localization**:
   - `timeEvolution_eigenvector`, `toSiteState`, `edgeOccupationRatioOn`,
     `mooreEdgeOccupationRatio`, `tendsto_edgeOccupationRatio_timeEvolution`,
     `tendsto_edgeOccupationRatioOn_timeEvolution`, `pure_bulk_to_edge_dominated_localization`,
     `rectLattice_bulk_to_edge_localization`, `vicsekFractal_bulk_to_edge_localization`.
4. **Physical 2-sublattice Eq. (2) site-count invariance & symmetry-breaking witness**:
   - `two_mul_card_edgeSites_rectLattice`, `two_mul_card_bulkSites_rectLattice`,
     `sublattice_edge_bulk_ratio_eq` (Eq. (2) physical 2-sublattice counting), and
     `stackedQshRealSpaceOBC_not_swap_conjTranspose_witness`.
   - Copy-symmetric sector reduction and non-Bloch skin conjugation live in
     `CopySymmetricSector.lean`.
   - Joint witnesses: `exists_nonvacuous_rectLattice_bulk_to_edge` (`RealSpaceWitnesses.lean`)
     and `exists_nonvacuous_vicsekFractal_bulk_to_edge` (`VicsekWitness.lean`).

## Source correspondence

* `arxiv_v3.tex` (`arXiv:2507.17295v3`):
  * Main text Eq. (2) (lines 185–190), Figs. 2 & 4: `edgeBulkGrowthGap`,
    `spectralEdgeBulkGrowthGap_pos_iff`, `two_mul_card_edgeSites_rectLattice`,
    `two_mul_card_bulkSites_rectLattice`, `sublattice_edge_bulk_ratio_eq`,
    `tendsto_edgeOccupationRatio_timeEvolution`, `pure_bulk_to_edge_dominated_localization`,
    `rectLattice_bulk_to_edge_localization`,
    `stackedQshRealSpaceOBC_not_swap_conjTranspose_witness`.
  * Fig. 5 & Supp. Mat. Section S11: `mooreEdgeOccupationRatio`,
    `vicsekFractal_bulk_to_edge_localization`.
  * Supp. Mat. Section S6: `hasDerivAt_timeEvolution`,
    `stackedQshRealSpaceOBC_velocity_cardinal_neighbors`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_17295

open scoped Matrix Topology

section RealSpaceEdgeLocalization

/-- Edge-vs.-bulk amplification gap $\Delta\gamma = \max[\mathrm{Im}\,E_{\mathrm{Edge}}] -
\max[\mathrm{Im}\,E_{\mathrm{Bulk}}]$ setting the inverse domination timescale (line 308). -/
def edgeBulkGrowthGap (imEdgeMax imBulkMax : ℝ) : ℝ := imEdgeMax - imBulkMax

/-- Definitional expansion of `edgeBulkGrowthGap`. -/
theorem edgeBulkGrowthGap_def (imEdgeMax imBulkMax : ℝ) :
    edgeBulkGrowthGap imEdgeMax imBulkMax = imEdgeMax - imBulkMax := by rfl

/-- Positivity characterization of `edgeBulkGrowthGap`. -/
@[simp, grind =]
theorem edgeBulkGrowthGap_pos_iff (imEdgeMax imBulkMax : ℝ) :
    0 < edgeBulkGrowthGap imEdgeMax imBulkMax ↔ imBulkMax < imEdgeMax := sub_pos

/-- Spectral edge-vs.-bulk growth gap on nonempty finite sets of edge and bulk eigenvalues. -/
noncomputable def spectralEdgeBulkGrowthGap (edgeEigs bulkEigs : Finset ℂ)
    (hE : edgeEigs.Nonempty) (hB : bulkEigs.Nonempty) : ℝ :=
  edgeBulkGrowthGap
    ((edgeEigs.image Complex.im).max' (hE.image _))
    ((bulkEigs.image Complex.im).max' (hB.image _))

/-- Definitional expansion of `spectralEdgeBulkGrowthGap`. -/
theorem spectralEdgeBulkGrowthGap_def (edgeEigs bulkEigs : Finset ℂ)
    (hE : edgeEigs.Nonempty) (hB : bulkEigs.Nonempty) :
    spectralEdgeBulkGrowthGap edgeEigs bulkEigs hE hB =
      edgeBulkGrowthGap
        ((edgeEigs.image Complex.im).max' (hE.image _))
        ((bulkEigs.image Complex.im).max' (hB.image _)) := by rfl

/-- `spectralEdgeBulkGrowthGap > 0` holds iff there is an edge eigenvalue whose imaginary part
strictly exceeds the imaginary part of every bulk eigenvalue (Fig. 4(a1), line 308). -/
theorem spectralEdgeBulkGrowthGap_pos_iff (edgeEigs bulkEigs : Finset ℂ)
    (hE : edgeEigs.Nonempty) (hB : bulkEigs.Nonempty) :
    0 < spectralEdgeBulkGrowthGap edgeEigs bulkEigs hE hB ↔
      ∃ E_e ∈ edgeEigs, ∀ E_b ∈ bulkEigs, E_b.im < E_e.im := by
  rw [spectralEdgeBulkGrowthGap_def, edgeBulkGrowthGap_pos_iff]
  constructor
  · intro hlt
    obtain ⟨E_e, hEe, hEe_im⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hE.image Complex.im))
    exact ⟨E_e, hEe, fun E_b hEb ↦ hEe_im ▸
      lt_of_le_of_lt (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hEb)) hlt⟩
  · rintro ⟨E_e, hEe, hlt⟩
    refine lt_of_lt_of_le ((Finset.max'_lt_iff _ _).mpr fun y hy ↦ ?_)
      (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hEe))
    obtain ⟨E_b, hEb, rfl⟩ := Finset.mem_image.mp hy
    exact hlt E_b hEb

/-- **Schr\"{o}dinger differential equation for `timeEvolution` (Supp. Mat. Section S6)**:
$\frac{\mathrm{d}}{\mathrm{d}t}\Psi(t) = -i H \Psi(t)$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_timeEvolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (ψ₀ : ι → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ timeEvolution H s ψ₀)
      ((-Complex.I) • (H *ᵥ timeEvolution H t ψ₀)) t := by
  open scoped Matrix.Norms.Operator in
  let evCLM : Matrix ι ι ℂ →L[ℝ] (ι → ℂ) := LinearMap.mkContinuous
    { toFun := (· *ᵥ ψ₀), map_add' := fun M N ↦ Matrix.add_mulVec M N ψ₀,
      map_smul' := fun r M ↦ Matrix.smul_mulVec r M ψ₀ }
    ‖ψ₀‖ (fun M ↦ by rw [mul_comm]; exact Matrix.linfty_opNorm_mulVec M ψ₀)
  have hcomp : HasDerivAt (fun s : ℝ ↦ evCLM (NormedSpace.exp (s • ((-Complex.I : ℂ) • H))))
      (evCLM (((-Complex.I : ℂ) • H) * NormedSpace.exp (t • ((-Complex.I : ℂ) • H)))) t :=
    evCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' ((-Complex.I : ℂ) • H) t)
  have hsmul : ∀ s : ℝ, (-Complex.I * (s : ℂ)) • H = s • ((-Complex.I : ℂ) • H) := fun s ↦ by
    rw [← Complex.coe_smul, smul_smul, mul_comm]
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · change timeEvolution H s ψ₀ = NormedSpace.exp (s • ((-Complex.I : ℂ) • H)) *ᵥ ψ₀
    rw [timeEvolution_def, hsmul]
  · change (((-Complex.I : ℂ) • H) * NormedSpace.exp (t • ((-Complex.I : ℂ) • H))) *ᵥ ψ₀ = _
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, ← hsmul t, ← timeEvolution_def]

/-- Initial instantaneous velocity $\left.\frac{\mathrm{d}}{\mathrm{d}t}\Psi(t)\right|_{t=0} =
-i H \Psi_0$ at $t = 0$. -/
theorem hasDerivAt_timeEvolution_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (ψ₀ : ι → ℂ) :
    HasDerivAt (fun s : ℝ ↦ timeEvolution H s ψ₀) ((-Complex.I) • (H *ᵥ ψ₀)) 0 := by
  simpa using hasDerivAt_timeEvolution H ψ₀ 0

/-- **Early-time non-directional bulk spreading (Supp. Mat. Section S6)**:
for a wavepacket $\psi_0$ localized at a single interior site `r₀` (`r₀.1 ∈ bulkSites S`) with
equal spin-up/spin-down amplitude on layer $0$, all four cardinal neighbors $(x_0 \pm 1, y_0)$ and
$(x_0, y_0 \pm 1)$ lie in $S$ and receive nonzero instantaneous Schr\"{o}dinger velocity amplitude
at $t = 0$ for arbitrary parameters $(m_1, m_2, m_3, m_4, \gamma_1, \gamma_2, \mu, \nu)$. -/
theorem stackedQshRealSpaceOBC_velocity_cardinal_neighbors
    {S : Finset (ℤ × ℤ)} {r₀ : S} (hbulk : r₀.1 ∈ bulkSites S)
    (m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) :
    let ψ₀ : S × Fin 8 → ℂ := fun p ↦ if p.1 = r₀ ∧ (p.2 = 0 ∨ p.2 = 1) then 1 else 0
    let vel : S × Fin 8 → ℂ :=
      (-Complex.I) • (stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν *ᵥ ψ₀)
    HasDerivAt (fun t : ℝ ↦ timeEvolution
        (stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν) t ψ₀) vel 0 ∧
      (∃ rpx : S, rpx.1 = (r₀.1.1 + 1, r₀.1.2) ∧ vel (rpx, 0) ≠ 0) ∧
      (∃ rmx : S, rmx.1 = (r₀.1.1 - 1, r₀.1.2) ∧ vel (rmx, 1) ≠ 0) ∧
      (∃ rpy : S, rpy.1 = (r₀.1.1, r₀.1.2 + 1) ∧ vel (rpy, 0) ≠ 0) ∧
      (∃ rmy : S, rmy.1 = (r₀.1.1, r₀.1.2 - 1) ∧ vel (rmy, 0) ≠ 0) := by
  obtain ⟨_, hpx, hmx, hpy, hmy⟩ := mem_bulkSites_iff.mp hbulk
  intro ψ₀ vel
  have hmul : ∀ (a : Fin 2) (r : S),
      vel (r, ⟨a.val, by omega⟩) = (-Complex.I) * (chernRealSpaceOBC S m₁ γ₁ (r, a) (r₀, 0) +
        chernRealSpaceOBC S m₁ γ₁ (r, a) (r₀, 1)) := fun a r ↦ by
    have hsum : (stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν *ᵥ ψ₀)
        (r, ⟨a.val, by omega⟩) =
        stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν (r, ⟨a.val, by omega⟩) (r₀, 0) +
        stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν (r, ⟨a.val, by omega⟩) (r₀, 1) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single r₀]
      · simp [ψ₀, Fin.sum_univ_eight]
      · intro r' _ hr'; exact Finset.sum_eq_zero fun b _ ↦ by simp [ψ₀, hr']
      · intro h; exact absurd (Finset.mem_univ _) h
    change (-Complex.I) * (stackedQshRealSpaceOBC S m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν *ᵥ ψ₀)
        (r, ⟨a.val, by omega⟩) = _
    rw [hsum]
    fin_cases a <;> simp only [stackedQshRealSpaceOBC_def, stackedQshHam_apply, qshRealSpaceOBC_def,
      qshBilayerHam_apply, stackCopyIdx_def, stackQshIdx_def, qshLayerIdx_def,
      qshSpinIdx_def] <;> norm_num
  have hmul0 : ∀ r : S, vel (r, 0) = (-Complex.I) * (chernRealSpaceOBC S m₁ γ₁ (r, 0) (r₀, 0) +
      chernRealSpaceOBC S m₁ γ₁ (r, 0) (r₀, 1)) := hmul 0
  have hmul1 : ∀ r : S, vel (r, 1) = (-Complex.I) * (chernRealSpaceOBC S m₁ γ₁ (r, 1) (r₀, 0) +
      chernRealSpaceOBC S m₁ γ₁ (r, 1) (r₀, 1)) := hmul 1
  refine ⟨hasDerivAt_timeEvolution_zero _ ψ₀, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨(r₀.1.1 + 1, r₀.1.2), hpx⟩, rfl, ?_⟩
    rw [hmul0 _, chernRealSpaceOBC_apply, chernRealSpaceOBC_apply]
    have h1 : r₀.1 ≠ (r₀.1.1 + 1, r₀.1.2) := fun h ↦ by have := congrArg Prod.fst h; omega
    have h2 : r₀.1 ≠ (r₀.1.1 + 1 + 1, r₀.1.2) := fun h ↦ by have := congrArg Prod.fst h; omega
    have h3 : r₀.1 = (r₀.1.1 + 1 - 1, r₀.1.2) := by ext <;> omega
    simp only [h1, h2, ↓reduceIte, ite_eq_left_iff.mpr (fun h ↦ absurd h3 h),
      chernHopMinusX_apply_zero_zero, chernHopMinusX_apply_zero_one, zero_add, mul_one,
      neg_ne_zero]
    exact Complex.I_ne_zero
  · refine ⟨⟨(r₀.1.1 - 1, r₀.1.2), hmx⟩, rfl, ?_⟩
    rw [hmul1 _, chernRealSpaceOBC_apply, chernRealSpaceOBC_apply]
    have h1 : r₀.1 ≠ (r₀.1.1 - 1, r₀.1.2) := fun h ↦ by have := congrArg Prod.fst h; omega
    have h2 : r₀.1 = (r₀.1.1 - 1 + 1, r₀.1.2) := by ext <;> omega
    simp only [h1, ↓reduceIte, ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
      chernHopPlusX_apply_one_zero, chernHopPlusX_apply_one_one, add_zero, mul_one, neg_ne_zero]
    exact Complex.I_ne_zero
  · refine ⟨⟨(r₀.1.1, r₀.1.2 + 1), hpy⟩, rfl, ?_⟩
    rw [hmul0 _, chernRealSpaceOBC_apply, chernRealSpaceOBC_apply]
    have h1 : r₀.1 ≠ (r₀.1.1, r₀.1.2 + 1) := fun h ↦ by have := congrArg Prod.snd h; omega
    have h2 : r₀.1 ≠ (r₀.1.1 + 1, r₀.1.2 + 1) := fun h ↦ by have := congrArg Prod.fst h; omega
    have h3 : r₀.1 ≠ (r₀.1.1 - 1, r₀.1.2 + 1) := fun h ↦ by have := congrArg Prod.fst h; omega
    have h4 : r₀.1 ≠ (r₀.1.1, r₀.1.2 + 1 + 1) := fun h ↦ by have := congrArg Prod.snd h; omega
    have h5 : r₀.1 = (r₀.1.1, r₀.1.2 + 1 - 1) := by ext <;> omega
    simp only [h1, h2, h3, h4, ↓reduceIte, ite_eq_left_iff.mpr (fun h ↦ absurd h5 h),
      chernHopMinusY_apply_zero_zero, chernHopMinusY_apply_zero_one]
    intro hz
    have hre := congrArg Complex.re
      ((mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))
    norm_num at hre
  · refine ⟨⟨(r₀.1.1, r₀.1.2 - 1), hmy⟩, rfl, ?_⟩
    rw [hmul0 _, chernRealSpaceOBC_apply, chernRealSpaceOBC_apply]
    have h1 : r₀.1 ≠ (r₀.1.1, r₀.1.2 - 1) := fun h ↦ by have := congrArg Prod.snd h; omega
    have h2 : r₀.1 ≠ (r₀.1.1 + 1, r₀.1.2 - 1) := fun h ↦ by have := congrArg Prod.fst h; omega
    have h3 : r₀.1 ≠ (r₀.1.1 - 1, r₀.1.2 - 1) := fun h ↦ by have := congrArg Prod.fst h; omega
    have h4 : r₀.1 = (r₀.1.1, r₀.1.2 - 1 + 1) := by ext <;> omega
    simp only [h1, h2, h3, ↓reduceIte, ite_eq_left_iff.mpr (fun h ↦ absurd h4 h),
      chernHopPlusY_apply_zero_zero, chernHopPlusY_apply_zero_one]
    intro hz
    have hre := congrArg Complex.re
      ((mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))
    norm_num at hre

/-- Eigenvector time-evolution law: if $H *ᵥ \psi = E \bullet \psi$, then
$\mathrm{timeEvolution}(H, t, \psi) = e^{-i E t} \bullet \psi$ with
$\|e^{-i E t}\| = e^{\mathrm{Im}(E)\,t}$. -/
theorem timeEvolution_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {ψ : ι → ℂ} {E : ℂ} (heig : H *ᵥ ψ = E • ψ) (t : ℝ) :
    timeEvolution H t ψ = Complex.exp (-Complex.I * E * t) • ψ ∧
      ‖Complex.exp (-Complex.I * E * t)‖ = Real.exp (E.im * t) := by
  have hA : ((-Complex.I * (t : ℂ)) • H) *ᵥ ψ = (-Complex.I * E * t) • ψ := by
    rw [Matrix.smul_mulVec, heig, smul_smul]; congr 1; ring
  refine ⟨by rw [timeEvolution_def]; exact exp_mulVec_of_mulVec_eq hA, ?_⟩
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im, mul_comm]

/-- Site-fiber Euclidean 8-spinor view $\Psi(\mathbf{r}) \in \mathbb{C}^8$ of a stacked-QSH
wavefunction $\psi : S \times \mathrm{Fin}\,8 \to \mathbb{C}$. -/
noncomputable def toSiteState (S : Finset (ℤ × ℤ)) (ψ : S × Fin 8 → ℂ) (r : S) :
    EuclideanSpace ℂ (Fin 8) :=
  WithLp.toLp 2 fun a : Fin 8 ↦ ψ (r, a)

/-- Definitional expansion of `toSiteState`. -/
theorem toSiteState_def (S : Finset (ℤ × ℤ)) (ψ : S × Fin 8 → ℂ) (r : S) :
    toSiteState S ψ r = WithLp.toLp 2 fun a : Fin 8 ↦ ψ (r, a) := by rfl

/-- Coordinatewise evaluation of `toSiteState`. -/
@[simp]
theorem toSiteState_apply (S : Finset (ℤ × ℤ)) (ψ : S × Fin 8 → ℂ) (r : S) (a : Fin 8) :
    (toSiteState S ψ r).ofLp a = ψ (r, a) := by rfl

/-- Squared Euclidean site norm of `toSiteState`. -/
@[simp]
theorem norm_sq_toSiteState (S : Finset (ℤ × ℤ)) (ψ : S × Fin 8 → ℂ) (r : S) :
    ‖toSiteState S ψ r‖ ^ 2 = ∑ a : Fin 8, ‖ψ (r, a)‖ ^ 2 := by
  rw [toSiteState_def, EuclideanSpace.norm_sq_eq]

private lemma timeEvolution_finset_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (t : ℝ) (B : Finset α) (f : α → ι → ℂ) :
    timeEvolution H t (∑ j ∈ B, f j) = ∑ j ∈ B, timeEvolution H t (f j) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [timeEvolution_def]
  | @insert j B hjB ih => rw [Finset.sum_insert hjB, timeEvolution_add, ih, Finset.sum_insert hjB]

private lemma continuous_sum' {α X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset α) (f : α → X → M)
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_sum_zero' {α X M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] (s : Finset α) {l : Filter X} (f : α → X → M)
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) l (nhds 0)) :
    Filter.Tendsto (fun x ↦ ∑ a ∈ s, f a x) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma sum_on_add_sum_sdiff {V : Type*} [SeminormedAddCommGroup V]
    (S E : Finset (ℤ × ℤ)) (Ψ : S → V) :
    (∑ r : S with r.1 ∈ E, ‖Ψ r‖ ^ 2) +
      (∑ r : S with r.1 ∈ S \ E, ‖Ψ r‖ ^ 2) = ∑ r : S, ‖Ψ r‖ ^ 2 := by
  have hsdiff : (Finset.univ.filter fun r : S ↦ r.1 ∈ S \ E) =
      Finset.univ.filter fun r : S ↦ r.1 ∉ E := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨r.2, h⟩⟩
  rw [hsdiff]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : S ↦ r.1 ∈ E)
    (fun r : S ↦ ‖Ψ r‖ ^ 2)

/-- Generalized boundary-subset occupation ratio $\rho_{S, E}[\Psi]$ on any finite lattice
domain $S \subset \mathbb{Z}^2$ with boundary subset $E \subseteq S$ and bulk $S \setminus E$. -/
noncomputable def edgeOccupationRatioOn {V : Type*} [SeminormedAddCommGroup V]
    (S E : Finset (ℤ × ℤ)) (ψ : S → V) : ℝ :=
  ((∑ r : S with r.1 ∈ E, ‖ψ r‖ ^ 2) -
    (E.card : ℝ) / (S \ E).card * (∑ r : S with r.1 ∈ S \ E, ‖ψ r‖ ^ 2)) /
    (∑ r : S, ‖ψ r‖ ^ 2)

/-- Definitional expansion of `edgeOccupationRatioOn`. -/
theorem edgeOccupationRatioOn_def {V : Type*} [SeminormedAddCommGroup V]
    (S E : Finset (ℤ × ℤ)) (ψ : S → V) :
    edgeOccupationRatioOn S E ψ =
      ((∑ r : S with r.1 ∈ E, ‖ψ r‖ ^ 2) -
        (E.card : ℝ) / (S \ E).card * (∑ r : S with r.1 ∈ S \ E, ‖ψ r‖ ^ 2)) /
        (∑ r : S, ‖ψ r‖ ^ 2) := by rfl

/-- On `E = edgeSites S`, `edgeOccupationRatioOn` reduces identically to `edgeOccupationRatio`. -/
@[simp]
theorem edgeOccupationRatioOn_edgeSites {V : Type*} [SeminormedAddCommGroup V]
    (S : Finset (ℤ × ℤ)) (ψ : S → V) :
    edgeOccupationRatioOn S (edgeSites S) ψ = edgeOccupationRatio S ψ := by
  rw [edgeOccupationRatioOn_def, edgeOccupationRatio_def, ← bulkSites_def]

/-- Scale invariance of `edgeOccupationRatioOn` under nonzero complex scalar multiplication. -/
theorem edgeOccupationRatioOn_smul {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
    (S E : Finset (ℤ × ℤ)) (ψ : S → V) {c : ℂ} (hc : c ≠ 0) :
    edgeOccupationRatioOn S E (c • ψ) = edgeOccupationRatioOn S E ψ := by
  simp only [edgeOccupationRatioOn_def, Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum]
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [mul_left_comm ((E.card : ℝ) / (S \ E).card), ← mul_sub, mul_div_mul_left _ _ hc2]

/-- For a nonzero state vanishing identically on $E \subseteq S$, $\rho_{S, E}[\psi] =
-|E| / |S \setminus E|$. -/
theorem edgeOccupationRatioOn_pure_bulk {V : Type*} [NormedAddCommGroup V]
    {S E : Finset (ℤ × ℤ)} {ψ : S → V} (_hES : E ⊆ S)
    (hZero : ∀ r : S, r.1 ∈ E → ψ r = 0) (hNe : ∃ r : S, ψ r ≠ 0) :
    edgeOccupationRatioOn S E ψ = -(E.card : ℝ) / (S \ E).card := by
  rw [edgeOccupationRatioOn_def]
  have hE0 : (∑ r : S with r.1 ∈ E, ‖ψ r‖ ^ 2) = 0 := Finset.sum_eq_zero fun r hr ↦ by
    rw [Finset.mem_filter] at hr; rw [hZero r hr.2, norm_zero, sq, mul_zero]
  have htot := sum_on_add_sum_sdiff S E ψ; rw [hE0, zero_add] at htot
  obtain ⟨r₀, hr₀⟩ := hNe
  have htot_pos : 0 < ∑ r : S, ‖ψ r‖ ^ 2 := Finset.sum_pos' (fun r _ ↦ sq_nonneg _)
    ⟨r₀, Finset.mem_univ r₀, sq_pos_of_pos (norm_pos_iff.mpr hr₀)⟩
  rw [hE0, htot, zero_sub, ← neg_mul, mul_div_cancel_right₀ _ (ne_of_gt htot_pos), neg_div]

/-- Asymptotic convergence of the generalized boundary-subset occupation ratio $\rho_{S, E}(t)$
to the leading eigenmode ratio $\rho_{S, E}[\psi_*]$ for any $E \subseteq S$. -/
theorem tendsto_edgeOccupationRatioOn_timeEvolution {α : Type*}
    (S E : Finset (ℤ × ℤ)) (_hES : E ⊆ S) (H : Matrix (S × Fin 8) (S × Fin 8) ℂ)
    (B : Finset α) {ψ₀ ψ_star : S × Fin 8 → ℂ} {E_star c_star : ℂ}
    {ψ_sub : α → S × Fin 8 → ℂ} {E_sub c_sub : α → ℂ}
    (hdecomp : ψ₀ = c_star • ψ_star + ∑ j ∈ B, c_sub j • ψ_sub j)
    (hstar_ne : ψ_star ≠ 0) (hc_star : c_star ≠ 0)
    (heig_star : H *ᵥ ψ_star = E_star • ψ_star)
    (heig_sub : ∀ j ∈ B, H *ᵥ ψ_sub j = E_sub j • ψ_sub j)
    (hgap : ∀ j ∈ B, (E_sub j).im < E_star.im) :
    Filter.Tendsto
      (fun t : ℝ ↦ edgeOccupationRatioOn S E (toSiteState S (timeEvolution H t ψ₀)))
      Filter.atTop (nhds (edgeOccupationRatioOn S E (toSiteState S ψ_star))) := by
  classical
  let ψ_tilde : ℝ → S × Fin 8 → ℂ := fun t ↦ ψ_star + ∑ j ∈ B,
    ((c_sub j / c_star) * Complex.exp (-Complex.I * (E_sub j - E_star) * t)) • ψ_sub j
  have hscale : ∀ t : ℝ,
      edgeOccupationRatioOn S E (toSiteState S (timeEvolution H t ψ₀)) =
        edgeOccupationRatioOn S E (toSiteState S (ψ_tilde t)) := fun t ↦ by
    let αt : ℂ := c_star * Complex.exp (-Complex.I * E_star * t)
    have hα_ne : αt ≠ 0 := mul_ne_zero hc_star (Complex.exp_ne_zero _)
    have hevol : timeEvolution H t ψ₀ = αt • ψ_tilde t := by
      rw [hdecomp, timeEvolution_add, timeEvolution_smul,
        (timeEvolution_eigenvector heig_star t).1, timeEvolution_finset_sum]
      have hsum_eq : (∑ j ∈ B, timeEvolution H t (c_sub j • ψ_sub j)) = ∑ j ∈ B, αt •
          (((c_sub j / c_star) * Complex.exp (-Complex.I * (E_sub j - E_star) * t)) •
            ψ_sub j) := Finset.sum_congr rfl fun j hj ↦ by
        rw [timeEvolution_smul, (timeEvolution_eigenvector (heig_sub j hj) t).1, smul_smul,
          smul_smul]; congr 1; dsimp [αt]
        have hexp : Complex.exp (-Complex.I * E_star * t) *
            Complex.exp (-Complex.I * (E_sub j - E_star) * t) =
            Complex.exp (-Complex.I * E_sub j * t) := by rw [← Complex.exp_add]; congr 1; ring
        calc c_sub j * Complex.exp (-Complex.I * E_sub j * t)
            = (c_star * (c_sub j / c_star)) * Complex.exp (-Complex.I * E_sub j * t) := by
              rw [mul_div_cancel₀ _ hc_star]
          _ = _ := by rw [← hexp]; ring
      rw [hsum_eq, ← Finset.smul_sum, smul_add, smul_smul]
    have hsite : toSiteState S (αt • ψ_tilde t) = αt • toSiteState S (ψ_tilde t) := by
      ext r a; simp [toSiteState_def]
    rw [hevol, hsite, edgeOccupationRatioOn_smul S E _ hα_ne]
  have htend_tilde : Filter.Tendsto ψ_tilde Filter.atTop (nhds ψ_star) := by
    rw [tendsto_pi_nhds]; intro p
    have hterm : ∀ j ∈ B, Filter.Tendsto (fun t : ℝ ↦ ((c_sub j / c_star) *
        Complex.exp (-Complex.I * (E_sub j - E_star) * t)) * ψ_sub j p)
        Filter.atTop (nhds 0) := fun j hj ↦ by
      have hneg : (E_sub j - E_star).im < 0 := by simp [sub_lt_zero.mpr (hgap j hj)]
      have hexp0 : Filter.Tendsto (fun t : ℝ ↦ Complex.exp (-Complex.I * (E_sub j - E_star) * t))
          Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hn : (fun t : ℝ ↦ ‖Complex.exp (-Complex.I * (E_sub j - E_star) * t)‖) =
            fun t : ℝ ↦ Real.exp ((E_sub j - E_star).im * t) := by
          ext t; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]; ring
        rw [hn]; exact Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg hneg Filter.tendsto_id)
      simpa using (tendsto_const_nhds.mul hexp0).mul tendsto_const_nhds
    have hp_eq : (fun t : ℝ ↦ ψ_tilde t p) = fun t : ℝ ↦ ψ_star p + ∑ j ∈ B, ((c_sub j / c_star) *
        Complex.exp (-Complex.I * (E_sub j - E_star) * t)) * ψ_sub j p := by
      ext t; simp [ψ_tilde, Finset.sum_apply]
    rw [hp_eq]; simpa using tendsto_const_nhds.add (tendsto_sum_zero' B _ hterm)
  have hcont_sq : ∀ r : S, Continuous (fun ψ : S × Fin 8 → ℂ ↦ ‖toSiteState S ψ r‖ ^ 2) :=
    fun r ↦ by
      simp_rw [norm_sq_toSiteState]
      exact continuous_sum' _ _ fun a _ ↦ ((continuous_apply (r, a)).norm).pow 2
  have hcont_num : Continuous (fun ψ : S × Fin 8 → ℂ ↦
      (∑ r : S with r.1 ∈ E, ‖toSiteState S ψ r‖ ^ 2) -
        (E.card : ℝ) / (S \ E).card * (∑ r : S with r.1 ∈ S \ E, ‖toSiteState S ψ r‖ ^ 2)) :=
    (continuous_sum' _ _ fun r _ ↦ hcont_sq r).sub
      (continuous_const.mul (continuous_sum' _ _ fun r _ ↦ hcont_sq r))
  have hcont_den : Continuous (fun ψ : S × Fin 8 → ℂ ↦ ∑ r : S, ‖toSiteState S ψ r‖ ^ 2) :=
    continuous_sum' _ _ fun r _ ↦ hcont_sq r
  have hden_pos : 0 < ∑ r : S, ‖toSiteState S ψ_star r‖ ^ 2 := by
    obtain ⟨⟨r₀, a₀⟩, hp₀⟩ : ∃ p, ψ_star p ≠ 0 := Function.ne_iff.mp hstar_ne
    refine Finset.sum_pos' (fun r _ ↦ sq_nonneg _) ⟨r₀, Finset.mem_univ r₀, ?_⟩
    rw [norm_sq_toSiteState]
    exact Finset.sum_pos' (fun a _ ↦ sq_nonneg _)
      ⟨a₀, Finset.mem_univ a₀, sq_pos_of_pos (norm_pos_iff.mpr hp₀)⟩
  simp_rw [hscale, edgeOccupationRatioOn_def]
  exact (hcont_num.continuousAt.tendsto.comp htend_tilde).div
    (hcont_den.continuousAt.tendsto.comp htend_tilde) (ne_of_gt hden_pos)

/-- **Feedback-Enforced Asymptotic Dominance of the Leading Amplified Mode
(Figs. 2, 4(b), 5 & Supp. Mat. Section S11)**:
on any finite planar domain $S \subset \mathbb{Z}^2$ and for any tight-binding Hamiltonian
$H \in \mathrm{Mat}_{S \times 8}(\mathbb{C})$, $\lim_{t \to +\infty} \rho_{\mathrm{Edge}}(t) =
\rho_{\mathrm{Edge}}[\psi_*]$. -/
theorem tendsto_edgeOccupationRatio_timeEvolution {α : Type*}
    (S : Finset (ℤ × ℤ)) (H : Matrix (S × Fin 8) (S × Fin 8) ℂ) (B : Finset α)
    {ψ₀ ψ_star : S × Fin 8 → ℂ} {E_star c_star : ℂ}
    {ψ_sub : α → S × Fin 8 → ℂ} {E_sub c_sub : α → ℂ}
    (hdecomp : ψ₀ = c_star • ψ_star + ∑ j ∈ B, c_sub j • ψ_sub j)
    (hstar_ne : ψ_star ≠ 0) (hc_star : c_star ≠ 0)
    (heig_star : H *ᵥ ψ_star = E_star • ψ_star)
    (heig_sub : ∀ j ∈ B, H *ᵥ ψ_sub j = E_sub j • ψ_sub j)
    (hgap : ∀ j ∈ B, (E_sub j).im < E_star.im) :
    Filter.Tendsto
      (fun t : ℝ ↦ edgeOccupationRatio S (toSiteState S (timeEvolution H t ψ₀)))
      Filter.atTop (nhds (edgeOccupationRatio S (toSiteState S ψ_star))) := by
  simp_rw [← edgeOccupationRatioOn_edgeSites]
  exact tendsto_edgeOccupationRatioOn_timeEvolution S (edgeSites S) (edgeSites_subset S)
    H B hdecomp hstar_ne hc_star heig_star heig_sub hgap

/-- Eight-neighbor Moore boundary occupation ratio `edgeOccupationRatioOn S (mooreEdgeSites S) ψ`
matching the gray-starred boundary sites of fractal domains in Fig. 5. -/
noncomputable def mooreEdgeOccupationRatio {V : Type*} [SeminormedAddCommGroup V]
    (S : Finset (ℤ × ℤ)) (ψ : S → V) : ℝ :=
  edgeOccupationRatioOn S (mooreEdgeSites S) ψ

/-- Definitional expansion of `mooreEdgeOccupationRatio`. -/
theorem mooreEdgeOccupationRatio_def {V : Type*} [SeminormedAddCommGroup V]
    (S : Finset (ℤ × ℤ)) (ψ : S → V) :
    mooreEdgeOccupationRatio S ψ = edgeOccupationRatioOn S (mooreEdgeSites S) ψ := by rfl

/-- On any rectangular lattice `rectLattice Lx Ly`, `mooreEdgeOccupationRatio` coincides with
the 4-neighbor `edgeOccupationRatio`. -/
@[simp]
theorem mooreEdgeOccupationRatio_rectLattice {V : Type*} [SeminormedAddCommGroup V]
    (Lx Ly : ℕ) (ψ : rectLattice Lx Ly → V) :
    mooreEdgeOccupationRatio (rectLattice Lx Ly) ψ =
      edgeOccupationRatio (rectLattice Lx Ly) ψ := by
  rw [mooreEdgeOccupationRatio_def, mooreEdgeSites_rectLattice_eq_edgeSites,
    edgeOccupationRatioOn_edgeSites]

/-- **Pure-bulk-to-edge-dominated transition on any planar domain $S \subset \mathbb{Z}^2$**:
if $\psi_0$ is supported strictly in $S \setminus E$ (`hψ₀_bulk`) and the leading eigenmode
$\psi_*$ is edge-dominated ($\rho_{S, E}[\psi_*] > 0$, allowing realistic exponential decay into
the bulk), then $\rho_{S, E}(0) = -|E| / |S \setminus E| < 0$, $\rho_{S, E}(t) \to
\rho_{S, E}[\psi_*]$ as $t \to +\infty$, and eventually $\rho_{S, E}(t) > 0$. -/
theorem pure_bulk_to_edge_dominated_localization {α : Type*}
    {S E : Finset (ℤ × ℤ)} (hES : E ⊆ S) (hEdge : 0 < E.card) (hBulk : 0 < (S \ E).card)
    (H : Matrix (S × Fin 8) (S × Fin 8) ℂ) (B : Finset α)
    {ψ₀ ψ_star : S × Fin 8 → ℂ} {E_star c_star : ℂ}
    {ψ_sub : α → S × Fin 8 → ℂ} {E_sub c_sub : α → ℂ}
    (hdecomp : ψ₀ = c_star • ψ_star + ∑ j ∈ B, c_sub j • ψ_sub j)
    (hstar_ne : ψ_star ≠ 0) (hc_star : c_star ≠ 0)
    (heig_star : H *ᵥ ψ_star = E_star • ψ_star)
    (heig_sub : ∀ j ∈ B, H *ᵥ ψ_sub j = E_sub j • ψ_sub j)
    (hgap : ∀ j ∈ B, (E_sub j).im < E_star.im)
    (hψ₀_bulk : ∀ r : S, r.1 ∈ E → ∀ a : Fin 8, ψ₀ (r, a) = 0)
    (hstar_edge_dom : 0 < edgeOccupationRatioOn S E (toSiteState S ψ_star)) :
    edgeOccupationRatioOn S E (toSiteState S (timeEvolution H 0 ψ₀)) =
        -(E.card : ℝ) / (S \ E).card ∧
      edgeOccupationRatioOn S E (toSiteState S (timeEvolution H 0 ψ₀)) < 0 ∧
      Filter.Tendsto
        (fun t : ℝ ↦ edgeOccupationRatioOn S E (toSiteState S (timeEvolution H t ψ₀)))
        Filter.atTop (nhds (edgeOccupationRatioOn S E (toSiteState S ψ_star))) ∧
      ∀ᶠ t : ℝ in Filter.atTop,
        0 < edgeOccupationRatioOn S E (toSiteState S (timeEvolution H t ψ₀)) := by
  have htend := tendsto_edgeOccupationRatioOn_timeEvolution S E hES H B hdecomp hstar_ne hc_star
    heig_star heig_sub hgap
  have hψ₀_ne : ψ₀ ≠ 0 := fun h0 ↦ by
    have hzero : (fun t : ℝ ↦ edgeOccupationRatioOn S E (toSiteState S (timeEvolution H t ψ₀))) =
        fun _ ↦ 0 := by
      ext t; have hts0 : toSiteState S (timeEvolution H t ψ₀) = fun _ ↦ 0 := by
        ext r a; simp [h0, toSiteState_def, timeEvolution_def]
      simp [hts0, edgeOccupationRatioOn_def]
    rw [hzero] at htend; linarith [tendsto_nhds_unique tendsto_const_nhds htend]
  have hψ₀_site_ne : ∃ r : S, toSiteState S ψ₀ r ≠ 0 := by
    obtain ⟨⟨r₀, a₀⟩, hp₀⟩ := Function.ne_iff.mp hψ₀_ne
    exact ⟨r₀, fun h0 ↦ hp₀ (by simpa using congrFun (congrArg WithLp.ofLp h0) a₀)⟩
  have hinit : edgeOccupationRatioOn S E (toSiteState S (timeEvolution H 0 ψ₀)) =
      -(E.card : ℝ) / (S \ E).card := by
    rw [timeEvolution_zero]
    exact edgeOccupationRatioOn_pure_bulk hES
      (fun r hr ↦ by ext a; exact hψ₀_bulk r hr a) hψ₀_site_ne
  have hneg : -(E.card : ℝ) / (S \ E).card < 0 := by
    rw [neg_div, neg_lt_zero]; exact div_pos (Nat.cast_pos.mpr hEdge) (Nat.cast_pos.mpr hBulk)
  exact ⟨hinit, hinit.symm ▸ hneg, htend, htend.eventually (Ioi_mem_nhds hstar_edge_dom)⟩

/-- **Rectangular OBC bulk-to-edge localization (`rectLattice Lx Ly`, Figs. 2 & 4(b))**:
valid for arbitrary PT-breaking layer masses $(m_1, m_2, m_3, m_4) \in \mathbb{R}^4$ whenever the
dominant eigenmode has positive edge occupation ratio $\rho_{\mathrm{Edge}}[\psi_*] > 0$. -/
theorem rectLattice_bulk_to_edge_localization {α : Type*} {Lx Ly : ℕ}
    (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) (B : Finset α)
    {ψ₀ ψ_star : rectLattice Lx Ly × Fin 8 → ℂ} {E_star c_star : ℂ}
    {ψ_sub : α → rectLattice Lx Ly × Fin 8 → ℂ} {E_sub c_sub : α → ℂ}
    (hdecomp : ψ₀ = c_star • ψ_star + ∑ j ∈ B, c_sub j • ψ_sub j)
    (hstar_ne : ψ_star ≠ 0) (hc_star : c_star ≠ 0)
    (heig_star : stackedQshRealSpaceOBC (rectLattice Lx Ly) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν *ᵥ ψ_star =
      E_star • ψ_star)
    (heig_sub : ∀ j ∈ B, stackedQshRealSpaceOBC (rectLattice Lx Ly) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν *ᵥ
      ψ_sub j = E_sub j • ψ_sub j)
    (hgap : ∀ j ∈ B, (E_sub j).im < E_star.im)
    (hψ₀_bulk : ∀ r : rectLattice Lx Ly, r.1 ∈ edgeSites (rectLattice Lx Ly) →
      ∀ a : Fin 8, ψ₀ (r, a) = 0)
    (hstar_edge_dom : 0 < edgeOccupationRatio (rectLattice Lx Ly)
      (toSiteState (rectLattice Lx Ly) ψ_star)) :
    edgeOccupationRatio (rectLattice Lx Ly)
        (toSiteState (rectLattice Lx Ly)
          (timeEvolution (stackedQshRealSpaceOBC (rectLattice Lx Ly) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν)
            0 ψ₀)) =
        -((2 * Lx + 2 * Ly - 4 : ℕ) : ℝ) / ((Lx - 2) * (Ly - 2) : ℕ) ∧
      edgeOccupationRatio (rectLattice Lx Ly)
        (toSiteState (rectLattice Lx Ly)
          (timeEvolution (stackedQshRealSpaceOBC (rectLattice Lx Ly) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν)
            0 ψ₀)) < 0 ∧
      Filter.Tendsto
        (fun t : ℝ ↦ edgeOccupationRatio (rectLattice Lx Ly)
          (toSiteState (rectLattice Lx Ly)
            (timeEvolution (stackedQshRealSpaceOBC (rectLattice Lx Ly) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν)
              t ψ₀)))
        Filter.atTop (nhds (edgeOccupationRatio (rectLattice Lx Ly)
          (toSiteState (rectLattice Lx Ly) ψ_star))) ∧
      ∀ᶠ t : ℝ in Filter.atTop,
        0 < edgeOccupationRatio (rectLattice Lx Ly)
          (toSiteState (rectLattice Lx Ly)
            (timeEvolution (stackedQshRealSpaceOBC (rectLattice Lx Ly) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν)
              t ψ₀)) := by
  have hbulk_eq : rectLattice Lx Ly \ edgeSites (rectLattice Lx Ly) =
      bulkSites (rectLattice Lx Ly) := (bulkSites_def _).symm
  have hdom : 0 < edgeOccupationRatioOn (rectLattice Lx Ly) (edgeSites (rectLattice Lx Ly))
      (toSiteState (rectLattice Lx Ly) ψ_star) := by rwa [edgeOccupationRatioOn_edgeSites]
  obtain ⟨h0, hneg, htend, hev⟩ := pure_bulk_to_edge_dominated_localization
    (edgeSites_subset _) (card_edgeSites_rectLattice_pos hLx hLy)
    (hbulk_eq ▸ card_bulkSites_rectLattice_pos hLx hLy)
    (stackedQshRealSpaceOBC (rectLattice Lx Ly) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν) B
    hdecomp hstar_ne hc_star heig_star heig_sub hgap hψ₀_bulk hdom
  simp only [edgeOccupationRatioOn_edgeSites] at h0 hneg htend hev
  rw [hbulk_eq, card_edgeSites_rectLattice (by omega) (by omega),
    card_bulkSites_rectLattice (by omega) (by omega)] at h0
  exact ⟨h0, hneg, htend, hev⟩

/-- **Vicsek fractal OBC bulk-to-edge localization (`vicsekFractal g`, Fig. 5)**:
using the 8-neighbor Moore boundary `mooreEdgeSites` (`mooreEdgeOccupationRatio`) matching the
gray-starred boundary sites of Fig. 5(b1)–(b3), starting from $\rho_{\mathrm{Edge}}(0) =
-\frac{40 \cdot 5^{g - 1} + 4}{40 \cdot 5^{g - 1} - 4} < 0$, feedback-enforced amplification drives
$\rho_{\mathrm{Edge}}(t) \to \rho_{\mathrm{Edge}}[\psi_*] > 0$ as $t \to +\infty$. -/
theorem vicsekFractal_bulk_to_edge_localization {α : Type*} {g : ℕ} (hg : 1 ≤ g)
    (m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) (B : Finset α)
    {ψ₀ ψ_star : vicsekFractal g × Fin 8 → ℂ} {E_star c_star : ℂ}
    {ψ_sub : α → vicsekFractal g × Fin 8 → ℂ} {E_sub c_sub : α → ℂ}
    (hdecomp : ψ₀ = c_star • ψ_star + ∑ j ∈ B, c_sub j • ψ_sub j)
    (hstar_ne : ψ_star ≠ 0) (hc_star : c_star ≠ 0)
    (heig_star : stackedQshRealSpaceOBC (vicsekFractal g) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν *ᵥ ψ_star =
      E_star • ψ_star)
    (heig_sub : ∀ j ∈ B, stackedQshRealSpaceOBC (vicsekFractal g) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν *ᵥ
      ψ_sub j = E_sub j • ψ_sub j)
    (hgap : ∀ j ∈ B, (E_sub j).im < E_star.im)
    (hψ₀_bulk : ∀ r : vicsekFractal g, r.1 ∈ mooreEdgeSites (vicsekFractal g) →
      ∀ a : Fin 8, ψ₀ (r, a) = 0)
    (hstar_edge_dom : 0 < mooreEdgeOccupationRatio (vicsekFractal g)
      (toSiteState (vicsekFractal g) ψ_star)) :
    mooreEdgeOccupationRatio (vicsekFractal g)
        (toSiteState (vicsekFractal g)
          (timeEvolution (stackedQshRealSpaceOBC (vicsekFractal g) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν)
            0 ψ₀)) =
        -((40 * 5 ^ (g - 1) + 4 : ℕ) : ℝ) / (40 * 5 ^ (g - 1) - 4 : ℕ) ∧
      mooreEdgeOccupationRatio (vicsekFractal g)
        (toSiteState (vicsekFractal g)
          (timeEvolution (stackedQshRealSpaceOBC (vicsekFractal g) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν)
            0 ψ₀)) < 0 ∧
      Filter.Tendsto
        (fun t : ℝ ↦ mooreEdgeOccupationRatio (vicsekFractal g)
          (toSiteState (vicsekFractal g)
            (timeEvolution (stackedQshRealSpaceOBC (vicsekFractal g) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν)
              t ψ₀)))
        Filter.atTop (nhds (mooreEdgeOccupationRatio (vicsekFractal g)
          (toSiteState (vicsekFractal g) ψ_star))) ∧
      ∀ᶠ t : ℝ in Filter.atTop,
        0 < mooreEdgeOccupationRatio (vicsekFractal g)
          (toSiteState (vicsekFractal g)
            (timeEvolution (stackedQshRealSpaceOBC (vicsekFractal g) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν)
              t ψ₀)) := by
  have hbulk_eq : vicsekFractal g \ mooreEdgeSites (vicsekFractal g) =
      mooreBulkSites (vicsekFractal g) := (mooreBulkSites_def _).symm
  obtain ⟨h0, hneg, htend, hev⟩ := pure_bulk_to_edge_dominated_localization
    (mooreEdgeSites_subset _) (card_mooreEdgeSites_vicsekFractal_pos hg)
    (hbulk_eq ▸ card_mooreBulkSites_vicsekFractal_pos hg)
    (stackedQshRealSpaceOBC (vicsekFractal g) m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν) B
    hdecomp hstar_ne hc_star heig_star heig_sub hgap hψ₀_bulk hstar_edge_dom
  simp only [← mooreEdgeOccupationRatio_def] at h0 hneg htend hev
  rw [hbulk_eq, card_mooreEdgeSites_vicsekFractal hg, card_mooreBulkSites_vicsekFractal hg] at h0
  exact ⟨h0, hneg, htend, hev⟩

/-- **Genuine QSH-swap symmetry breaking under pure mass asymmetry (Fig. 4(b), line 313)**:
with anti-parallel NHSE $\gamma_1 = 1$, $\gamma_2 = -1$ and unequal layer masses
$(m_1, m_2, m_3, m_4) = (1, 0, 2, 0)$, `stackedQshRealSpaceOBC (rectLattice 3 3) 1 0 2 0 1 (-1) 1 1`
fails the QSH-swap intertwining identity $H^\dagger \eta = \eta H$ with respect to
`realSpaceSwapMetric (rectLattice 3 3)`. -/
theorem stackedQshRealSpaceOBC_not_swap_conjTranspose_witness :
    ¬ ((stackedQshRealSpaceOBC (rectLattice 3 3) 1 0 2 0 1 (-1) 1 1)ᴴ *
        realSpaceSwapMetric (rectLattice 3 3) =
      realSpaceSwapMetric (rectLattice 3 3) *
        stackedQshRealSpaceOBC (rectLattice 3 3) 1 0 2 0 1 (-1) 1 1) := by
  intro hconj
  let s00 : rectLattice 3 3 := ⟨(0, 0), by simp [mem_rectLattice_iff]⟩
  have hentry := congrFun (congrFun hconj (s00, 4)) (s00, 1)
  simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, Fintype.sum_prod_type] at hentry
  rw [Finset.sum_eq_single s00, Finset.sum_eq_single s00] at hentry
  · simp [stackedQshRealSpaceOBC_def, qshRealSpaceOBC_def, stackedQshHam_apply,
      qshBilayerHam_apply, realSpaceSwapMetric_apply, swapQshCopy_def, stackCopyIdx_def,
      stackQshIdx_def, stackChernIdx_def, stackSpinIdx_def, qshLayerIdx_def, qshSpinIdx_def,
      chernRealSpaceOBC_apply, Fin.sum_univ_eight] at hentry
    norm_num [map_ofNat] at hentry
  · intro r _ hr; exact Finset.sum_eq_zero fun b _ ↦ by simp [realSpaceSwapMetric_apply, hr.symm]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr; exact Finset.sum_eq_zero fun b _ ↦ by simp [realSpaceSwapMetric_apply, hr]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Physical 2-sublattice edge site count on an $L_x \times L_y$ rectangle**:
counting both sublattice sites in each boundary unit cell yields
$A_{\mathrm{Edge}} = 2 |E| = 4 L_x + 4 L_y - 8$ for $2 \le L_x, 2 \le L_y$. -/
theorem two_mul_card_edgeSites_rectLattice {Lx Ly : ℕ} (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    2 * (edgeSites (rectLattice Lx Ly)).card = 4 * Lx + 4 * Ly - 8 := by
  rw [card_edgeSites_rectLattice hLx hLy]
  omega

/-- **Physical 2-sublattice bulk site count on an $L_x \times L_y$ rectangle**:
counting both sublattice sites in each interior unit cell yields
$A_{\mathrm{Bulk}} = 2 |B| = 2 (L_x - 2)(L_y - 2)$ for $2 \le L_x, 2 \le L_y$. -/
theorem two_mul_card_bulkSites_rectLattice {Lx Ly : ℕ} (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    2 * (bulkSites (rectLattice Lx Ly)).card = 2 * (Lx - 2) * (Ly - 2) := by
  rw [card_bulkSites_rectLattice hLx hLy, mul_assoc]

/-- **Invariance of the edge-to-bulk site-count weight under 2-sublattice counting**:
for any finite planar lattice domain $S \subset \mathbb{Z}^2$, multiplying both edge and bulk
unit-cell counts by $2$ leaves the weighting ratio $A_{\mathrm{Edge}} / A_{\mathrm{Bulk}}$ in
`edgeOccupationRatio` identically unchanged. -/
theorem sublattice_edge_bulk_ratio_eq (S : Finset (ℤ × ℤ)) :
    ((2 * (edgeSites S).card : ℕ) : ℝ) / ((2 * (bulkSites S).card : ℕ) : ℝ) =
      ((edgeSites S).card : ℝ) / ((bulkSites S).card : ℝ) := by
  push_cast
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

/-! ### Perturbative Eigendecomposition and Hermitian Spectral Bounds -/

/-- Row-sum bound on matrix-vector multiplication in the $\ell_\infty$ norm. -/
theorem norm_mulVec_le {ι : Type*} [Fintype ι] {E : Matrix ι ι ℂ} {ε R : ℝ}
    (hE : ∀ i, ∑ j, ‖E i j‖ ≤ ε) {w : ι → ℂ} (hw : ∀ j, ‖w j‖ ≤ R) (hR : 0 ≤ R) (i : ι) :
    ‖(E *ᵥ w) i‖ ≤ ε * R := by
  calc ‖(E *ᵥ w) i‖ ≤ ∑ j, ‖E i j * w j‖ := norm_sum_le _ _
    _ = ∑ j, ‖E i j‖ * ‖w j‖ := Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
    _ ≤ (∑ j, ‖E i j‖) * R := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hw j) (norm_nonneg _)
    _ ≤ ε * R := mul_le_mul_of_nonneg_right (hE i) hR

/-- Submultiplicativity of the maximum absolute row sum for finite complex matrices. -/
theorem rowSum_mul_le {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ} {a b : ℝ}
    (ha : ∀ i, ∑ k, ‖A i k‖ ≤ a) (hb : ∀ k, ∑ j, ‖B k j‖ ≤ b) (hb0 : 0 ≤ b) (i : ι) :
    ∑ j, ‖(A * B) i j‖ ≤ a * b := by
  calc ∑ j, ‖(A * B) i j‖ ≤ ∑ j, ∑ k, ‖A i k * B k j‖ :=
        Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _
    _ = ∑ k, ‖A i k‖ * ∑ j, ‖B k j‖ := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
    _ ≤ (∑ k, ‖A i k‖) * b := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hb k) (norm_nonneg _)
    _ ≤ a * b := mul_le_mul_of_nonneg_right (ha i) hb0

private lemma exists_mulVec_eq_of_small_offDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hW : ∀ i, ∑ j, ‖W i j‖ ≤ θ)
    (y : ι → ℂ) :
    ∃ c : ι → ℂ, (1 + W) *ᵥ c = y ∧ ∀ i, ‖c i - y i‖ ≤ θ / (1 - θ) * ‖y‖ := by
  let G : (ι → ℂ) → (ι → ℂ) := fun c ↦ y - W *ᵥ c
  let θnn : NNReal := ⟨θ, hθ0⟩
  have hlip : LipschitzWith θnn G := LipschitzWith.of_dist_le_mul fun c₁ c₂ ↦ by
    change dist (G c₁) (G c₂) ≤ θ * dist c₁ c₂
    rw [dist_pi_le_iff (mul_nonneg hθ0 dist_nonneg)]; intro i
    rw [dist_eq_norm, show G c₁ i - G c₂ i = -(W *ᵥ (c₁ - c₂)) i by simp [G, Matrix.mulVec_sub],
      norm_neg]
    exact norm_mulVec_le hW (fun j ↦ by simpa [dist_eq_norm] using norm_le_pi_norm (c₁ - c₂) j)
      dist_nonneg i
  have hcon : ContractingWith θnn G := ⟨by exact_mod_cast hθ1, hlip⟩
  obtain ⟨c, hc_fix, _, _⟩ := hcon.exists_fixedPoint 0 (edist_ne_top _ _)
  have hce : c = y - W *ᵥ c := hc_fix.symm
  have hmul : (1 + W) *ᵥ c = y := by
    calc (1 + W) *ᵥ c = c + W *ᵥ c := by rw [Matrix.add_mulVec, Matrix.one_mulVec]
      _ = (y - W *ᵥ c) + W *ᵥ c := by rw [← hce]
      _ = y := sub_add_cancel _ _
  have hc_norm : ‖c‖ ≤ ‖y‖ / (1 - θ) := by
    have h1 : ‖c‖ ≤ ‖y‖ + θ * ‖c‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      rw [congrFun hce i]; exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm y i)
        (norm_mulVec_le hW (fun j ↦ norm_le_pi_norm c j) (norm_nonneg _) i))
    rw [le_div_iff₀ (sub_pos.mpr hθ1)]; linarith
  refine ⟨c, hmul, fun i ↦ ?_⟩
  rw [show c i - y i = -(W *ᵥ c) i by rw [congrFun hce i, Pi.sub_apply]; ring, norm_neg]
  exact (norm_mulVec_le hW (fun j ↦ norm_le_pi_norm c j) (norm_nonneg _) i).trans
    ((mul_le_mul_of_nonneg_left hc_norm hθ0).trans (le_of_eq (by ring)))

/-- Neumann-series invertibility and row-sum norm bound for $I + W$ when
$\|W\|_\infty \le \theta < 1$. -/
theorem exists_inv_of_small_offDiag {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : Matrix ι ι ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hW : ∀ i, ∑ j, ‖W i j‖ ≤ θ) :
    ∃ Tinv : Matrix ι ι ℂ, (1 + W) * Tinv = 1 ∧ Tinv * (1 + W) = 1 ∧
      ∀ i, ∑ j, ‖Tinv i j‖ ≤ 1 / (1 - θ) := by
  choose col hcol _ using fun j : ι ↦
    exists_mulVec_eq_of_small_offDiag hθ0 hθ1 hW (Pi.single j 1)
  let Tinv : Matrix ι ι ℂ := Matrix.of fun i j ↦ col j i
  have hright : (1 + W) * Tinv = 1 := by
    ext i j; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Tinv, Matrix.one_apply,
      Pi.single_apply, eq_comm] using congrFun (hcol j) i
  let S : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j, ‖Tinv i j‖
  have hSle : S ≤ 1 + θ * S := Finset.sup'_le _ _ fun i _ ↦ by
    have hT : Tinv = 1 - W * Tinv :=
      eq_sub_of_add_eq (by simpa [Matrix.add_mul, Matrix.one_mul] using hright)
    have hS0 : 0 ≤ S := (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans
      (Finset.le_sup' (fun i ↦ ∑ j, ‖Tinv i j‖) (Finset.mem_univ i))
    have h1 : ∑ j, ‖(1 : Matrix ι ι ℂ) i j‖ = 1 := by
      rw [Finset.sum_eq_single i]; · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ j, ‖Tinv i j‖ ≤ 1 + ∑ j, ‖(W * Tinv) i j‖ := by
      rw [← h1, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ by
        conv_lhs => rw [hT]
        rw [Matrix.sub_apply]; exact norm_sub_le _ _
    have h3 := rowSum_mul_le hW
      (fun k ↦ Finset.le_sup' (fun x ↦ ∑ j, ‖Tinv x j‖) (Finset.mem_univ k)) hS0 i
    linarith
  have hSdiv : S ≤ 1 / (1 - θ) := by rw [le_div_iff₀ (sub_pos.mpr hθ1)]; linarith
  exact ⟨Tinv, hright, mul_eq_one_comm.mp hright, fun i ↦
    (Finset.le_sup' (fun k ↦ ∑ j, ‖Tinv k j‖) (Finset.mem_univ i)).trans hSdiv⟩

/-- Perturbative eigendecomposition of $\mathrm{diag}(\Lambda) + E$ via Banach fixed-point
contraction when $\Lambda$ has spectral gap $\delta$ and $\|E\|_\infty \le \varepsilon$ satisfies
$16 |\iota| \varepsilon < \delta$. -/
theorem diag_add_pert_eigendecomp {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Λ : ι → ℂ) (E : Matrix ι ι ℂ) {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 ≤ ε)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖Λ j - Λ i‖) (hE : ∀ i, ∑ j, ‖E i j‖ ≤ ε)
    (hsmall : 16 * (Fintype.card ι : ℝ) * ε < δ) :
    ∃ (v : ι → ι → ℂ) (ev : ι → ℂ),
      (∀ i, (Matrix.diagonal Λ + E) *ᵥ (v i) = ev i • v i) ∧
      (∀ i, ‖ev i - Λ i‖ ≤ 2 * ε) ∧
      (∀ i, v i i = 1 ∧ ∀ j, ‖v i j - (Pi.single i (1 : ℂ) : ι → ℂ) j‖ ≤ 4 * ε / δ) ∧
      (∀ y : ι → ℂ, ∃ c : ι → ℂ, y = ∑ i, c i • v i ∧ ∀ i, ‖c i - y i‖ ≤
        (4 * (Fintype.card ι : ℝ) * ε / δ) / (1 - 4 * (Fintype.card ι : ℝ) * ε / δ) * ‖y‖) := by
  have hcard1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have h16 : 16 * ε < δ := by nlinarith
  let r : ℝ := 4 * ε / δ
  have hr0 : 0 ≤ r := by positivity
  have hr4 : r ≤ 1 / 4 := by rw [div_le_div_iff₀ hδ (by norm_num : (0 : ℝ) < 4)]; linarith
  have hEij : ∀ a b, ‖E a b‖ ≤ ε := fun a b ↦
    (Finset.single_le_sum (fun j _ ↦ norm_nonneg (E a j)) (Finset.mem_univ b)).trans (hE a)
  have hex : ∀ i : ι, ∃ w : ι → ℂ, w i = 0 ∧ (∀ j, ‖w j‖ ≤ r) ∧
      (Matrix.diagonal Λ + E) *ᵥ (Pi.single i 1 + w) =
        (Λ i + E i i + (E *ᵥ w) i) • (Pi.single i 1 + w) := fun i ↦ by
    let Ffun : (ι → ℂ) → (ι → ℂ) := fun w j ↦
      if j = i then 0 else ((E i i + (E *ᵥ w) i) * w j - E j i - (E *ᵥ w) j) / (Λ j - Λ i)
    let Ball := Metric.closedBall (0 : ι → ℂ) r
    have hwn_of : ∀ {w}, w ∈ Ball → ∀ j, ‖w j‖ ≤ r := fun hw j ↦
      (norm_le_pi_norm _ j).trans (by simpa [Ball, dist_zero_right] using hw)
    have hmaps : ∀ w ∈ Ball, Ffun w ∈ Ball := fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr0]; intro j
      by_cases hj : j = i
      · simp [Ffun, hj, hr0]
      · simp only [Ffun, hj, ↓reduceIte, norm_div]
        have h1 : ‖E i i + (E *ᵥ w) i‖ ≤ ε * (1 + r) :=
          (norm_add_le _ _).trans (by linarith [hEij i i, norm_mulVec_le hE (hwn_of hw) hr0 i])
        have h2 : ‖(E i i + (E *ᵥ w) i) * w j‖ ≤ ε := by
          rw [norm_mul]; have hm := mul_le_mul h1 (hwn_of hw j) (norm_nonneg _) (by positivity)
          have hrr : (1 + r) * r ≤ 1 := by nlinarith
          calc ‖E i i + (E *ᵥ w) i‖ * ‖w j‖ ≤ ε * ((1 + r) * r) := by linarith
            _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hrr hε0
            _ = ε := mul_one _
        have hnum : ‖(E i i + (E *ᵥ w) i) * w j - E j i - (E *ᵥ w) j‖ ≤ 4 * ε := by
          have := norm_sub_le ((E i i + (E *ᵥ w) i) * w j - E j i) ((E *ᵥ w) j)
          have := norm_sub_le ((E i i + (E *ᵥ w) i) * w j) (E j i)
          have := norm_mulVec_le hE (hwn_of hw) hr0 j
          nlinarith [hEij j i]
        exact div_le_div₀ (by positivity) hnum hδ (hsep i j (Ne.symm hj))
    let Fsub : Ball → Ball := fun w ↦ ⟨Ffun w.1, hmaps w.1 w.2⟩
    have : CompleteSpace Ball := Metric.isClosed_closedBall.completeSpace_coe
    have hlip : LipschitzWith ⟨1 / 2, by norm_num⟩ Fsub :=
      LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
        change dist (Ffun w₁.1) (Ffun w₂.1) ≤ (1 / 2 : ℝ) * dist w₁.1 w₂.1
        rw [dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]; intro j
        by_cases hj : j = i
        · simp [Ffun, hj]
        · simp only [Ffun, hj, ↓reduceIte, dist_eq_norm, ← sub_div, norm_div]
          set d := ‖w₁.1 - w₂.1‖; have hd0 : 0 ≤ d := norm_nonneg _
          have hdiff : ((E i i + (E *ᵥ w₁.1) i) * w₁.1 j - E j i - (E *ᵥ w₁.1) j) -
              ((E i i + (E *ᵥ w₂.1) i) * w₂.1 j - E j i - (E *ᵥ w₂.1) j) =
              (E i i + (E *ᵥ w₁.1) i) * (w₁.1 j - w₂.1 j) +
              (E *ᵥ (w₁.1 - w₂.1)) i * w₂.1 j - (E *ᵥ (w₁.1 - w₂.1)) j := by
            have h1 : (E *ᵥ w₁.1) i - (E *ᵥ w₂.1) i = (E *ᵥ (w₁.1 - w₂.1)) i := by
              rw [Matrix.mulVec_sub]; rfl
            have h2 : (E *ᵥ w₁.1) j - (E *ᵥ w₂.1) j = (E *ᵥ (w₁.1 - w₂.1)) j := by
              rw [Matrix.mulVec_sub]; rfl
            linear_combination w₂.1 j * h1 - h2
          rw [hdiff]
          have h1 : ‖E i i + (E *ᵥ w₁.1) i‖ ≤ ε * (1 + r) :=
            (norm_add_le _ _).trans (by linarith [hEij i i, norm_mulVec_le hE (hwn_of w₁.2) hr0 i])
          have hdw : ∀ k, ‖(w₁.1 - w₂.1) k‖ ≤ d := fun k ↦ norm_le_pi_norm (w₁.1 - w₂.1) k
          have ha : ‖(E i i + (E *ᵥ w₁.1) i) * (w₁.1 j - w₂.1 j)‖ ≤ 2 * ε * d := by
            rw [norm_mul]
            have hdwj : ‖w₁.1 j - w₂.1 j‖ ≤ d := hdw j
            have hm := mul_le_mul h1 hdwj (norm_nonneg _) (by positivity)
            have hεd : 0 ≤ ε * d := mul_nonneg hε0 hd0
            nlinarith
          have hb : ‖(E *ᵥ (w₁.1 - w₂.1)) i * w₂.1 j‖ ≤ ε * d := by
            rw [norm_mul]
            have hm := mul_le_mul (norm_mulVec_le hE hdw hd0 i) (hwn_of w₂.2 j) (norm_nonneg _)
              (by positivity)
            have hεd : 0 ≤ ε * d := mul_nonneg hε0 hd0
            nlinarith
          have hnum : ‖(E i i + (E *ᵥ w₁.1) i) * (w₁.1 j - w₂.1 j) +
              (E *ᵥ (w₁.1 - w₂.1)) i * w₂.1 j - (E *ᵥ (w₁.1 - w₂.1)) j‖ ≤ 4 * ε * d := by
            have := norm_sub_le ((E i i + (E *ᵥ w₁.1) i) * (w₁.1 j - w₂.1 j) +
              (E *ᵥ (w₁.1 - w₂.1)) i * w₂.1 j) ((E *ᵥ (w₁.1 - w₂.1)) j)
            have := norm_add_le ((E i i + (E *ᵥ w₁.1) i) * (w₁.1 j - w₂.1 j))
              ((E *ᵥ (w₁.1 - w₂.1)) i * w₂.1 j)
            have := norm_mulVec_le hE hdw hd0 j; linarith
          exact (div_le_div₀ (by positivity) hnum hδ (hsep i j (Ne.symm hj))).trans
            (by rw [div_le_iff₀ hδ]; nlinarith)
    have hcon : ContractingWith ⟨1 / 2, by norm_num⟩ Fsub :=
      ⟨by change (1 / 2 : ℝ) < 1; norm_num, hlip⟩
    obtain ⟨⟨w, hwB⟩, hw_fix, _, _⟩ := hcon.exists_fixedPoint ⟨0, by simp [Ball, hr0]⟩
      (edist_ne_top _ _)
    have hFw : Ffun w = w := congrArg Subtype.val hw_fix
    have hwi : w i = 0 := by simpa [Ffun] using (congrFun hFw i).symm
    refine ⟨w, hwi, hwn_of hwB, ?_⟩
    ext j
    have hE1 : (E *ᵥ Pi.single i (1 : ℂ)) j = E j i := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    simp only [Matrix.add_mulVec, Matrix.mulVec_diagonal, Matrix.mulVec_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hE1]
    by_cases hj : j = i
    · subst hj; simp [hwi]
    · have hne : Λ j - Λ i ≠ 0 := fun h0 ↦ by
        have := hsep i j (Ne.symm hj); rw [h0, norm_zero] at this; linarith
      have hwj : w j = ((E i i + (E *ᵥ w) i) * w j - E j i - (E *ᵥ w) j) / (Λ j - Λ i) := by
        simpa [Ffun, hj] using (congrFun hFw j).symm
      simp only [Pi.single_eq_of_ne hj, zero_add]; linear_combination ((eq_div_iff hne).mp hwj)
  choose w hwi hwn hweig using hex
  let v : ι → ι → ℂ := fun i ↦ Pi.single i 1 + w i
  let ev : ι → ℂ := fun i ↦ Λ i + E i i + (E *ᵥ w i) i
  refine ⟨v, ev, hweig, fun i ↦ ?_, fun i ↦ ⟨by simp [v, hwi i], fun j ↦ by
    simpa [v] using hwn i j⟩, fun y ↦ ?_⟩
  · rw [show ev i - Λ i = E i i + (E *ᵥ w i) i by dsimp [ev]; ring]
    exact (norm_add_le _ _).trans (by nlinarith [hEij i i, norm_mulVec_le hE (hwn i) hr0 i])
  · let W : Matrix ι ι ℂ := Matrix.of fun j i ↦ w i j
    let θ : ℝ := 4 * (Fintype.card ι : ℝ) * ε / δ
    obtain ⟨c, hc_eq, hc_err⟩ := exists_mulVec_eq_of_small_offDiag (W := W) (by positivity)
      (by rw [div_lt_one hδ]; linarith : θ < 1) (fun j ↦
        (Finset.sum_le_sum fun i _ ↦ hwn i j).trans (le_of_eq (by simp [θ, r]; ring))) y
    refine ⟨c, ?_, hc_err⟩
    ext j; rw [← congrFun hc_eq j, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Matrix.mulVec, dotProduct, Finset.sum_apply]
    simp only [W, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, v, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single j]; · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma orthonormal_basis_expand_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (w : ι → ℝ) (μ : ℝ) :
    let c : ι → ℝ := fun k ↦ inner ℝ (hM.eigenvectorBasis k) (WithLp.toLp 2 w)
    (∑ p, (w p) ^ 2 = ∑ k, (c k) ^ 2) ∧
      (∑ p, ((M *ᵥ w - μ • w) p) ^ 2 = ∑ k, ((hM.eigenvalues k - μ) * c k) ^ 2) := by
  intro c; let b := hM.eigenvectorBasis; let x : EuclideanSpace ℝ ι := WithLp.toLp 2 w
  have hx : x = ∑ k, c k • b k := (b.sum_repr' x).symm
  have hon : ∀ f : ι → ℝ, ‖∑ k, f k • b k‖ ^ 2 = ∑ k, (f k) ^ 2 := fun f ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k]
      simp [sq]
    · intro l _ hlk; rw [inner_smul_left, inner_smul_right, b.orthonormal.2 (Ne.symm hlk)]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hw_sq : ∑ p, (w p) ^ 2 = ∑ k, (c k) ^ 2 := by
    have hn : ‖x‖ ^ 2 = ∑ p, (w p) ^ 2 := by
      simpa [x, Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x
    rw [← hn, hx, hon c]
  have hmul : WithLp.toLp 2 (M *ᵥ w - μ • w) = ∑ k, ((hM.eigenvalues k - μ) * c k) • b k := by
    ext p
    have hwp : w = ∑ k, c k • ⇑(b k) := by
      ext q; simpa [x, WithLp.ofLp_sum, WithLp.ofLp_smul] using
        congrArg (fun z : EuclideanSpace ℝ ι ↦ z.ofLp q) hx
    have h1 : (M *ᵥ w - μ • w) p = (∑ k, c k • (M *ᵥ ⇑(b k)) - ∑ k, (μ * c k) • ⇑(b k)) p := by
      conv_lhs => rw [hwp]
      simp [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum, smul_smul]
    rw [PiLp.toLp_apply, h1]
    simp_rw [show ∀ k, M *ᵥ ⇑(b k) = hM.eigenvalues k • ⇑(b k) from hM.mulVec_eigenvectorBasis]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
      WithLp.ofLp_sum, WithLp.ofLp_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hdiff_sq : ∑ p, ((M *ᵥ w - μ • w) p) ^ 2 = ∑ k, ((hM.eigenvalues k - μ) * c k) ^ 2 := by
    have hn : ‖WithLp.toLp 2 (M *ᵥ w - μ • w)‖ ^ 2 = ∑ p, ((M *ᵥ w - μ • w) p) ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using
        EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (M *ᵥ w - μ • w))
    rw [← hn, hmul, hon]
  exact ⟨hw_sq, hdiff_sq⟩

/-- Krylov-Bogoliubov enclosure: $n$ approximate eigenvectors with pairwise disjoint residual
intervals locate all $n$ eigenvalues of a real symmetric matrix bijectively. -/
theorem hermitian_eigs_in_disjoint_intervals {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : Fintype.card ι = n) {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (v : Fin n → ι → ℝ) (μ r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hsep : ∀ i j, i ≠ j → r i + r j ≤ |μ i - μ j|)
    (hres : ∀ i, ∑ p, ((M *ᵥ v i - μ i • v i) p) ^ 2 < r i ^ 2 * ∑ p, (v i p) ^ 2) :
    ∃ e : Fin n ≃ ι, ∀ i, |hM.eigenvalues (e i) - μ i| < r i := by
  have hex : ∀ i : Fin n, ∃ k : ι, |hM.eigenvalues k - μ i| < r i := fun i ↦ by
    by_contra hnone; push Not at hnone
    obtain ⟨hw_sq, hdiff_sq⟩ := orthonormal_basis_expand_norm_sq hM (v i) (μ i)
    refine not_le_of_gt (hres i) ?_; rw [hw_sq, hdiff_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_; rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs (hM.eigenvalues k - μ i)]
    exact pow_le_pow_left₀ (le_of_lt (hr i)) (hnone k) 2
  choose f hf using hex
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have htri : |μ i - μ j| ≤ |hM.eigenvalues (f i) - μ i| + |hM.eigenvalues (f j) - μ j| := by
      rw [hij]
      calc |μ i - μ j|
          = |(hM.eigenvalues (f j) - μ j) - (hM.eigenvalues (f j) - μ i)| := by congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans_eq (add_comm _ _)
    linarith [hsep i j hne, hf i, hf j]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [Fintype.card_fin, hn]⟩), hf⟩

/-- Davis-Kahan $\ell_2$ eigenvector approximation bound for an isolated eigenvalue of a real
symmetric matrix. -/
theorem davis_kahan_top_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (v : ι → ℝ) (hv : ∑ p, (v p) ^ 2 ≠ 0)
    (j₀ : ι) {μ ε δ : ℝ} (hδ : 0 < δ)
    (hres : ∑ p, ((M *ᵥ v - μ • v) p) ^ 2 ≤ ε ^ 2 * ∑ p, (v p) ^ 2)
    (hgap : ∀ j ≠ j₀, δ ≤ |hM.eigenvalues j - μ|) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∑ p, (s * hM.eigenvectorBasis j₀ p - v p / Real.sqrt (∑ q, (v q) ^ 2)) ^ 2 ≤
        2 * (ε / δ) ^ 2 := by
  let b := hM.eigenvectorBasis; let c : ι → ℝ := fun k ↦ inner ℝ (b k) (WithLp.toLp 2 v)
  obtain ⟨hw_sq, hdiff_sq⟩ := orthonormal_basis_expand_norm_sq hM v μ
  let vnorm := Real.sqrt (∑ q, (v q) ^ 2)
  have hvp : 0 < ∑ q, (v q) ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hv.symm
  have hvnorm_pos : 0 < vnorm := Real.sqrt_pos.mpr hvp
  have hvnorm_sq : vnorm ^ 2 = ∑ q, (v q) ^ 2 := Real.sq_sqrt (le_of_lt hvp)
  have htail : δ ^ 2 * ∑ k ∈ Finset.univ.erase j₀, (c k) ^ 2 ≤ ε ^ 2 * vnorm ^ 2 := by
    calc δ ^ 2 * ∑ k ∈ Finset.univ.erase j₀, (c k) ^ 2
        = ∑ k ∈ Finset.univ.erase j₀, δ ^ 2 * (c k) ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.univ.erase j₀, ((hM.eigenvalues k - μ) * c k) ^ 2 :=
          Finset.sum_le_sum fun k hk ↦ by
            rw [mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [← sq_abs (hM.eigenvalues k - μ)]
            exact pow_le_pow_left₀ (le_of_lt hδ) (hgap k (Finset.ne_of_mem_erase hk)) 2
      _ ≤ ∑ k, ((hM.eigenvalues k - μ) * c k) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _
      _ ≤ ε ^ 2 * vnorm ^ 2 := by rw [← hdiff_sq, hvnorm_sq]; exact hres
  have hc0_sum : (c j₀) ^ 2 + ∑ k ∈ Finset.univ.erase j₀, (c k) ^ 2 = vnorm ^ 2 := by
    rw [hvnorm_sq, hw_sq,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ (c k) ^ 2) (Finset.mem_univ j₀)]
  have hc0_le : |c j₀| ≤ vnorm := by
    have h1 : (c j₀) ^ 2 ≤ vnorm ^ 2 := by
      linarith [Finset.sum_nonneg (s := Finset.univ.erase j₀) (fun k _ ↦ sq_nonneg (c k))]
    rw [← sq_abs (c j₀)] at h1; exact (abs_le_of_sq_le_sq' h1 (le_of_lt hvnorm_pos)).2
  let s : ℝ := if 0 ≤ c j₀ then 1 else -1
  have hs : s = 1 ∨ s = -1 := by by_cases h : 0 ≤ c j₀ <;> simp [s, h]
  have hs_mul : s * c j₀ = |c j₀| := by
    by_cases h : 0 ≤ c j₀ <;> simp [s, h, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hunit : ∑ p, (s * b j₀ p - v p / vnorm) ^ 2 = 2 - 2 * |c j₀| / vnorm := by
    have hdot : ∑ p, b j₀ p * v p = c j₀ := by
      have h1 : inner ℝ (b j₀) (WithLp.toLp 2 v) = c j₀ := rfl
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h1
    have hb_sq : ∑ p, (b j₀ p) ^ 2 = 1 := by
      have h1 : ‖b j₀‖ ^ 2 = 1 := by simp [b.orthonormal.1 j₀]
      simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq (b j₀)).symm.trans h1
    calc ∑ p, (s * b j₀ p - v p / vnorm) ^ 2
        = s ^ 2 * ∑ p, (b j₀ p) ^ 2 - (2 * s / vnorm) * ∑ p, b j₀ p * v p +
            (∑ p, (v p) ^ 2) / vnorm ^ 2 := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_pow, div_pow,
            ← Finset.mul_sum, ← Finset.sum_div]
          congr 1; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
      _ = 2 - 2 * |c j₀| / vnorm := by
          rw [hs2, hb_sq, hdot, ← hvnorm_sq, div_self (pow_ne_zero 2 (ne_of_gt hvnorm_pos)),
            show (2 * s / vnorm) * c j₀ = 2 * (s * c j₀) / vnorm by ring, hs_mul]; ring
  have hbound : 2 - 2 * |c j₀| / vnorm ≤ 2 * (ε / δ) ^ 2 := by
    have hq : 0 ≤ |c j₀| / vnorm := div_nonneg (abs_nonneg _) (le_of_lt hvnorm_pos)
    have hq1 : |c j₀| / vnorm ≤ 1 := (div_le_one hvnorm_pos).mpr hc0_le
    have h1 : 1 - |c j₀| / vnorm ≤ 1 - (|c j₀| / vnorm) ^ 2 := by nlinarith
    have h2 : 1 - (|c j₀| / vnorm) ^ 2 = (∑ k ∈ Finset.univ.erase j₀, (c k) ^ 2) / vnorm ^ 2 := by
      rw [div_pow, sq_abs, one_sub_div (pow_ne_zero 2 (ne_of_gt hvnorm_pos))]; congr 1; linarith
    have h3 : (∑ k ∈ Finset.univ.erase j₀, (c k) ^ 2) / vnorm ^ 2 ≤ (ε / δ) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (pow_pos hvnorm_pos 2) (sq_pos_of_pos hδ)]; linarith [htail]
    have hmul2 : 2 * (|c j₀| / vnorm) = 2 * |c j₀| / vnorm := by ring
    linarith
  exact ⟨s, hs, hunit.trans_le hbound⟩

end RealSpaceEdgeLocalization

end Papers.arxiv_2507_17295
