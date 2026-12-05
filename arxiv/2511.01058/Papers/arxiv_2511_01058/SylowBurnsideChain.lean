module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Howes, "Limit profiles and cutoff
   for the Burnside process on Sylow double cosets", arXiv:2511.01058,
   https://arxiv.org/abs/2511.01058, DOI: https://doi.org/10.1007/s10959-026-01488-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.BurnsideProcess
public import Papers.arxiv_2511_01058.DoubleCosetCount

/-!
# The Sylow--Burnside Markov Chain and Conjugation Transfer

This module defines the Sylow--Burnside Markov transition matrix `sylowBurnsideMatrix` and its
stationary distribution `sylowBurnsideStatDist` on
`Equiv.Perm (Fin (p * k))`, verifies stochasticity, primitivity, reversibility, stationarity,
and ergodicity via `ProbabilityTheory.burnsideMatrix`, and establishes conjugation equivariance and
transfer across arbitrary Sylow $p$-subgroups `P : Sylow p (Equiv.Perm (Fin (p * k)))`.

## Main declarations

In `Papers.arxiv_2511_01058`:
* `sylowBurnsideMatrix`, `sylowBurnsideMatrix_apply`, `sylowBurnsideStatDist`,
  `sylowBurnsideStatDist_apply`, `sylowBurnsideStatDist_sylowBlockSubgroup_apply`.
* `isStochasticMatrix_sylowBurnsideMatrix`, `isPrimitive_sylowBurnsideMatrix`,
  `isProbDist_sylowBurnsideStatDist`, `isReversibleMeasure_sylowBurnsideMatrix`,
  `isStationaryMeasure_sylowBurnsideMatrix`, `tendsto_maxTvDist_sylowBurnsideMatrix`.
* `sylowBurnsideMatrix_conj_apply`, `sylowBurnsideMatrix_pow_conj_apply`,
  `sylowBurnsideStatDist_conj_apply`, `tvDistVec_sylowBurnsideMatrix_pow_conj`,
  `maxTvDist_sylowBurnsideMatrix_conj`, `exists_sylow_conj_eq`,
  `sylowCosetLog_conj_sylowBlockSubgroup`, `exists_tvDistVec_sylow_eq`,
  `maxTvDist_sylowBurnsideMatrix_sylow_eq`.

## Source correspondence

`main.tex` (`arXiv:2511.01058v1`):
* `\label{eq:kernel}`, `\label{eq:stationary}`: `sylowBurnsideMatrix`, `sylowBurnsideStatDist`,
  `sylowBurnsideStatDist_apply`, `isStationaryMeasure_sylowBurnsideMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Pointwise Topology
open Filter

namespace Papers.arxiv_2511_01058

/-! ### 1. Sylow--Burnside transition matrix, stationary distribution, and conjugation -/

section SylowBurnsideProcess

variable (p k : ℕ)

/-- Transition matrix of the Sylow--Burnside process on `Equiv.Perm (Fin (p * k))` for `H × H`. -/
noncomputable def sylowBurnsideMatrix (H : Subgroup (Equiv.Perm (Fin (p * k)))) :
    Matrix (Equiv.Perm (Fin (p * k))) (Equiv.Perm (Fin (p * k))) ℝ :=
  let _ : Fintype ↥H := Fintype.ofFinite ↥H
  ProbabilityTheory.burnsideMatrix (↥H × ↥H) (Equiv.Perm (Fin (p * k)))

theorem sylowBurnsideMatrix_def (H : Subgroup (Equiv.Perm (Fin (p * k)))) :
    sylowBurnsideMatrix p k H = let _ : Fintype ↥H := Fintype.ofFinite ↥H
      ProbabilityTheory.burnsideMatrix (↥H × ↥H) (Equiv.Perm (Fin (p * k))) := rfl

/-- Bridge identifying `sylowBurnsideMatrix p k H` with `ProbabilityTheory.burnsideMatrix`. -/
@[simp, grind =]
theorem sylowBurnsideMatrix_eq_burnsideMatrix (H : Subgroup (Equiv.Perm (Fin (p * k))))
    [Fintype ↥H] : sylowBurnsideMatrix p k H =
      ProbabilityTheory.burnsideMatrix (↥H × ↥H) (Equiv.Perm (Fin (p * k))) := by
  rw [sylowBurnsideMatrix_def]; dsimp only
  rw [Subsingleton.elim (Fintype.ofFinite ↥H) ‹Fintype ↥H›]

/-- Entrywise evaluation of `sylowBurnsideMatrix p k H`. -/
theorem sylowBurnsideMatrix_apply (H : Subgroup (Equiv.Perm (Fin (p * k)))) [Fintype ↥H]
    (σ τ : Equiv.Perm (Fin (p * k))) : sylowBurnsideMatrix p k H σ τ =
      (Fintype.card (MulAction.stabilizer (↥H × ↥H) σ) : ℝ)⁻¹ * ∑ x : ↥H × ↥H,
        if x ∈ MulAction.stabilizer (↥H × ↥H) σ ∧ x ∈ MulAction.stabilizer (↥H × ↥H) τ then
          (Fintype.card (MulAction.fixedBy (Equiv.Perm (Fin (p * k))) x) : ℝ)⁻¹ else 0 := by
  rw [sylowBurnsideMatrix_eq_burnsideMatrix, ProbabilityTheory.burnsideMatrix_apply]

/-- Stationary distribution `π(σ) = (Z * |H σ H|)⁻¹` of the Sylow--Burnside process. -/
noncomputable def sylowBurnsideStatDist
    (H : Subgroup (Equiv.Perm (Fin (p * k)))) : Equiv.Perm (Fin (p * k)) → ℝ :=
  ProbabilityTheory.orbitUniformDist (↥H × ↥H) (Equiv.Perm (Fin (p * k)))

theorem sylowBurnsideStatDist_def (H : Subgroup (Equiv.Perm (Fin (p * k)))) :
    sylowBurnsideStatDist p k H =
      ProbabilityTheory.orbitUniformDist (↥H × ↥H) (Equiv.Perm (Fin (p * k))) := rfl

/-- Bridge identifying `sylowBurnsideStatDist p k H` with `ProbabilityTheory.orbitUniformDist`. -/
@[simp, grind =]
theorem sylowBurnsideStatDist_eq_orbitUniformDist (H : Subgroup (Equiv.Perm (Fin (p * k)))) :
    sylowBurnsideStatDist p k H =
      ProbabilityTheory.orbitUniformDist (↥H × ↥H) (Equiv.Perm (Fin (p * k))) := rfl

/-- Explicit stationary probability formula `π(σ) = (Z * |H σ H|)⁻¹`. -/
theorem sylowBurnsideStatDist_apply (H : Subgroup (Equiv.Perm (Fin (p * k))))
    (σ : Equiv.Perm (Fin (p * k))) :
    sylowBurnsideStatDist p k H σ = ((totalDoubleCosetCount p k H : ℝ) *
      (Nat.card (DoubleCoset.doubleCoset σ (H : Set _) H) : ℝ))⁻¹ := by
  classical
  let _ : Fintype (MulAction.orbitRel.Quotient (↥H × ↥H) (Equiv.Perm (Fin (p * k)))) :=
    Fintype.ofFinite _
  let _ : Fintype (MulAction.orbit (↥H × ↥H) σ) := Fintype.ofFinite _
  rw [sylowBurnsideStatDist_eq_orbitUniformDist, ProbabilityTheory.orbitUniformDist_apply,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_congr (orbitRelQuotientEquivDoubleCoset H), orbit_doubleCosetAction H σ,
    totalDoubleCosetCount_def]

/-- On `sylowBlockSubgroup p k` with `p` prime, `π(σ) = (Z * p ^ T(σ))⁻¹`. -/
theorem sylowBurnsideStatDist_sylowBlockSubgroup_apply [hp : Fact p.Prime]
    (σ : Equiv.Perm (Fin (p * k))) :
    sylowBurnsideStatDist p k (sylowBlockSubgroup p k) σ =
      ((totalDoubleCosetCount p k (sylowBlockSubgroup p k) : ℝ) *
        (p : ℝ) ^ doubleCosetSizeLog p k σ)⁻¹ := by
  rw [sylowBurnsideStatDist_apply, card_doubleCoset_sylowBlockSubgroup, Nat.cast_pow]

/-- `sylowBurnsideMatrix p k H` is row-stochastic. -/
theorem isStochasticMatrix_sylowBurnsideMatrix (H : Subgroup (Equiv.Perm (Fin (p * k)))) :
    ProbabilityTheory.IsStochasticMatrix (sylowBurnsideMatrix p k H) := by
  let _ : Fintype ↥H := Fintype.ofFinite ↥H
  exact sylowBurnsideMatrix_eq_burnsideMatrix p k H ▸
    ProbabilityTheory.isStochasticMatrix_burnsideMatrix _ _

/-- `sylowBurnsideMatrix p k H` is primitive. -/
theorem isPrimitive_sylowBurnsideMatrix (H : Subgroup (Equiv.Perm (Fin (p * k)))) :
    (sylowBurnsideMatrix p k H).IsPrimitive := by
  let _ : Fintype ↥H := Fintype.ofFinite ↥H
  exact sylowBurnsideMatrix_eq_burnsideMatrix p k H ▸
    ProbabilityTheory.isPrimitive_burnsideMatrix _ _

/-- `sylowBurnsideStatDist p k H` is a probability distribution. -/
theorem isProbDist_sylowBurnsideStatDist (H : Subgroup (Equiv.Perm (Fin (p * k)))) :
    ProbabilityTheory.IsProbDist (sylowBurnsideStatDist p k H) :=
  ProbabilityTheory.isProbDist_orbitUniformDist _ _

/-- `sylowBurnsideMatrix p k H` is reversible with respect to `sylowBurnsideStatDist p k H`. -/
theorem isReversibleMeasure_sylowBurnsideMatrix (H : Subgroup (Equiv.Perm (Fin (p * k)))) :
    ProbabilityTheory.IsReversibleMeasure (sylowBurnsideMatrix p k H)
      (sylowBurnsideStatDist p k H) :=
  let _ : Fintype ↥H := Fintype.ofFinite ↥H
  sylowBurnsideMatrix_eq_burnsideMatrix p k H ▸
    ProbabilityTheory.isReversibleMeasure_burnsideMatrix _ _

/-- `sylowBurnsideStatDist p k H` is stationary for `sylowBurnsideMatrix p k H`. -/
theorem isStationaryMeasure_sylowBurnsideMatrix (H : Subgroup (Equiv.Perm (Fin (p * k)))) :
    ProbabilityTheory.IsStationaryMeasure (sylowBurnsideMatrix p k H)
      (sylowBurnsideStatDist p k H) :=
  let _ : Fintype ↥H := Fintype.ofFinite ↥H
  sylowBurnsideMatrix_eq_burnsideMatrix p k H ▸
    ProbabilityTheory.isStationaryMeasure_burnsideMatrix _ _

/-- Total-variation convergence of `sylowBurnsideMatrix p k H` to `sylowBurnsideStatDist p k H`. -/
theorem tendsto_maxTvDist_sylowBurnsideMatrix (H : Subgroup (Equiv.Perm (Fin (p * k)))) :
    Tendsto ((sylowBurnsideMatrix p k H).maxTvDist (sylowBurnsideStatDist p k H))
      atTop (𝓝 0) :=
  let _ : Fintype ↥H := Fintype.ofFinite ↥H
  sylowBurnsideMatrix_eq_burnsideMatrix p k H ▸
    ProbabilityTheory.tendsto_tvDistVec_burnsideMatrix_pow _ _

private def conjSubgroupMulEquiv {G : Type*} [Group G] (H : Subgroup G) (u : G) :
    ↥H ≃* ↥(MulAut.conj u • H) where
  toFun h := ⟨u * h.1 * u⁻¹, Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by
    rw [← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv]
    simp [mul_assoc, h.2])⟩
  invFun h := ⟨u⁻¹ * h.1 * u, by
    have hh := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp h.2
    rw [← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv] at hh
    exact hh⟩
  left_inv h := Subtype.ext (by simp [mul_assoc])
  right_inv h := Subtype.ext (by simp [mul_assoc])
  map_mul' a b := Subtype.ext (by simp [mul_assoc])

private lemma burnsideMatrix_equiv_eq {G₁ G₂ X₁ X₂ : Type*} [Group G₁] [Group G₂]
    [Fintype G₁] [Fintype G₂] [Finite X₁] [Finite X₂] [MulAction G₁ X₁] [MulAction G₂ X₂]
    (eG : G₁ ≃* G₂) (eX : X₁ ≃ X₂) (hsmul : ∀ g x, eX (g • x) = eG g • eX x) (x y : X₁) :
    ProbabilityTheory.burnsideMatrix G₂ X₂ (eX x) (eX y) =
      ProbabilityTheory.burnsideMatrix G₁ X₁ x y := by
  classical
  let _ : Fintype X₁ := Fintype.ofFinite X₁
  let _ : Fintype X₂ := Fintype.ofFinite X₂
  have hmem (z : X₁) (g : G₁) :
      eG g ∈ MulAction.stabilizer G₂ (eX z) ↔ g ∈ MulAction.stabilizer G₁ z := by
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← hsmul]
    exact eX.apply_eq_iff_eq
  have hstab : Fintype.card (MulAction.stabilizer G₂ (eX x)) =
      Fintype.card (MulAction.stabilizer G₁ x) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr
      { toFun := fun g ↦ ⟨eG g.1, (hmem x g.1).mpr g.2⟩
        invFun := fun h ↦ ⟨eG.symm h.1, (hmem x (eG.symm h.1)).mp
          (by rw [eG.apply_symm_apply]; exact h.2)⟩
        left_inv := fun g ↦ Subtype.ext (eG.symm_apply_apply g.1)
        right_inv := fun h ↦ Subtype.ext (eG.apply_symm_apply h.1) }).symm
  have hfix (g : G₁) : Fintype.card (MulAction.fixedBy X₂ (eG g)) =
      Fintype.card (MulAction.fixedBy X₁ g) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr
      { toFun := fun z ↦ ⟨eX z.1, MulAction.mem_fixedBy.mpr
          (by rw [← hsmul, MulAction.mem_fixedBy.mp z.2])⟩
        invFun := fun z ↦ ⟨eX.symm z.1, MulAction.mem_fixedBy.mpr (eX.injective (by
          rw [hsmul, eX.apply_symm_apply, MulAction.mem_fixedBy.mp z.2]))⟩
        left_inv := fun z ↦ Subtype.ext (eX.symm_apply_apply z.1)
        right_inv := fun z ↦ Subtype.ext (eX.apply_symm_apply z.1) }).symm
  rw [ProbabilityTheory.burnsideMatrix_apply, ProbabilityTheory.burnsideMatrix_apply, hstab]
  congr 1; symm
  refine Fintype.sum_equiv eG.toEquiv _ _ fun g ↦ ?_
  change (if g ∈ MulAction.stabilizer G₁ x ∧ g ∈ MulAction.stabilizer G₁ y then
      (Fintype.card (MulAction.fixedBy X₁ g) : ℝ)⁻¹ else 0) =
    if eG g ∈ MulAction.stabilizer G₂ (eX x) ∧ eG g ∈ MulAction.stabilizer G₂ (eX y) then
      (Fintype.card (MulAction.fixedBy X₂ (eG g)) : ℝ)⁻¹ else 0
  by_cases hx : g ∈ MulAction.stabilizer G₁ x
  · by_cases hy : g ∈ MulAction.stabilizer G₁ y
    · simp only [hx, hy, (hmem x g).mpr hx, (hmem y g).mpr hy, and_self, ↓reduceIte, hfix g]
    · have hy' : eG g ∉ MulAction.stabilizer G₂ (eX y) := fun h ↦ hy ((hmem y g).mp h)
      simp only [hy, hy', and_false, ↓reduceIte]
  · have hx' : eG g ∉ MulAction.stabilizer G₂ (eX x) := fun h ↦ hx ((hmem x g).mp h)
    simp only [hx, hx', false_and, ↓reduceIte]

/-- Conjugation equivariance of the one-step Sylow--Burnside transition matrix. -/
theorem sylowBurnsideMatrix_conj_apply (H : Subgroup (Equiv.Perm (Fin (p * k))))
    (u σ τ : Equiv.Perm (Fin (p * k))) :
    sylowBurnsideMatrix p k (MulAut.conj u • H) (u * σ * u⁻¹) (u * τ * u⁻¹) =
      sylowBurnsideMatrix p k H σ τ := by
  let _ : Fintype ↥H := Fintype.ofFinite ↥H
  let _ : Fintype ↥(MulAut.conj u • H) := Fintype.ofFinite _
  rw [sylowBurnsideMatrix_eq_burnsideMatrix, sylowBurnsideMatrix_eq_burnsideMatrix]
  exact burnsideMatrix_equiv_eq
    (MulEquiv.prodCongr (conjSubgroupMulEquiv H u) (conjSubgroupMulEquiv H u))
    (MulAut.conj u).toEquiv (fun x ρ ↦ by
      change u * (x.1.1 * ρ * x.2.1⁻¹) * u⁻¹ =
        (u * x.1.1 * u⁻¹) * (u * ρ * u⁻¹) * (u * x.2.1 * u⁻¹)⁻¹
      simp [mul_assoc]) σ τ

/-- Conjugation equivariance of `t`-step Sylow--Burnside transition probabilities. -/
theorem sylowBurnsideMatrix_pow_conj_apply (H : Subgroup (Equiv.Perm (Fin (p * k))))
    (u σ τ : Equiv.Perm (Fin (p * k))) (t : ℕ) :
    (sylowBurnsideMatrix p k (MulAut.conj u • H) ^ t) (u * σ * u⁻¹) (u * τ * u⁻¹) =
      (sylowBurnsideMatrix p k H ^ t) σ τ := by
  induction t generalizing τ with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    simp [show u * σ * u⁻¹ = u * τ * u⁻¹ ↔ σ = τ from
      ⟨fun h ↦ mul_left_cancel (mul_right_cancel h), fun h ↦ by rw [h]⟩]
  | succ t ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (Fintype.sum_equiv (MulAut.conj u).toEquiv _ _ fun ρ ↦ ?_).symm
    rw [show (MulAut.conj u).toEquiv ρ = u * ρ * u⁻¹ from rfl, ih ρ, sylowBurnsideMatrix_conj_apply]

/-- Conjugation equivariance of `sylowBurnsideStatDist`. -/
theorem sylowBurnsideStatDist_conj_apply (H : Subgroup (Equiv.Perm (Fin (p * k))))
    (u σ : Equiv.Perm (Fin (p * k))) :
    sylowBurnsideStatDist p k (MulAut.conj u • H) (u * σ * u⁻¹) =
      sylowBurnsideStatDist p k H σ := by
  rw [sylowBurnsideStatDist_apply, sylowBurnsideStatDist_apply, totalDoubleCosetCount_def,
    totalDoubleCosetCount_def, ← Nat.card_congr (conjDoubleCosetQuotientEquiv H u),
    card_doubleCoset_conj H u σ]

/-- Conjugation invariance of total-variation distance at step `t` for a fixed start state. -/
theorem tvDistVec_sylowBurnsideMatrix_pow_conj (H : Subgroup (Equiv.Perm (Fin (p * k))))
    (u σ : Equiv.Perm (Fin (p * k))) (t : ℕ) :
    ProbabilityTheory.tvDistVec
        ((sylowBurnsideMatrix p k (MulAut.conj u • H) ^ t) (u * σ * u⁻¹))
        (sylowBurnsideStatDist p k (MulAut.conj u • H)) =
      ProbabilityTheory.tvDistVec ((sylowBurnsideMatrix p k H ^ t) σ)
        (sylowBurnsideStatDist p k H) := by
  rw [ProbabilityTheory.tvDistVec_apply, ProbabilityTheory.tvDistVec_apply]
  congr 1; refine (Fintype.sum_equiv (MulAut.conj u).toEquiv _ _ fun τ ↦ ?_).symm
  rw [show (MulAut.conj u).toEquiv τ = u * τ * u⁻¹ from rfl,
    sylowBurnsideMatrix_pow_conj_apply, sylowBurnsideStatDist_conj_apply]

/-- Conjugation invariance of worst-case total-variation distance `maxTvDist`. -/
theorem maxTvDist_sylowBurnsideMatrix_conj (H : Subgroup (Equiv.Perm (Fin (p * k))))
    (u : Equiv.Perm (Fin (p * k))) (t : ℕ) :
    (sylowBurnsideMatrix p k (MulAut.conj u • H)).maxTvDist
        (sylowBurnsideStatDist p k (MulAut.conj u • H)) t =
      (sylowBurnsideMatrix p k H).maxTvDist (sylowBurnsideStatDist p k H) t := by
  rw [Matrix.maxTvDist_eq_sup', Matrix.maxTvDist_eq_sup']
  refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ ?_) (Finset.sup'_le _ _ fun σ _ ↦ ?_)
  · rw [show y = u * (u⁻¹ * y * u) * u⁻¹ by group, tvDistVec_sylowBurnsideMatrix_pow_conj]
    exact Finset.le_sup' (fun x ↦ ProbabilityTheory.tvDistVec
      ((sylowBurnsideMatrix p k H ^ t) x) (sylowBurnsideStatDist p k H)) (Finset.mem_univ _)
  · rw [← tvDistVec_sylowBurnsideMatrix_pow_conj p k H u σ t]
    exact Finset.le_sup' (fun x ↦ ProbabilityTheory.tvDistVec
      ((sylowBurnsideMatrix p k (MulAut.conj u • H) ^ t) x)
      (sylowBurnsideStatDist p k (MulAut.conj u • H))) (Finset.mem_univ _)

/-- Every Sylow `p`-subgroup of `Equiv.Perm (Fin (p * k))` (`p` prime, `k < p`) is conjugate to
`sylowBlockSubgroup p k`. -/
theorem exists_sylow_conj_eq [hp : Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) : ∃ u : Equiv.Perm (Fin (p * k)),
      (P : Subgroup (Equiv.Perm (Fin (p * k)))) = MulAut.conj u • sylowBlockSubgroup p k :=
  let ⟨u, hu⟩ := Sylow.isPretransitive_of_finite.exists_smul_eq (sylowBlock p k hk) P
  ⟨u, by rw [← hu]; rfl⟩

/-- Log-size conjugation transfer for `MulAut.conj u • sylowBlockSubgroup p k`. -/
theorem sylowCosetLog_conj_sylowBlockSubgroup [hp : Fact p.Prime]
    (u σ : Equiv.Perm (Fin (p * k))) :
    sylowCosetLog p k (MulAut.conj u • sylowBlockSubgroup p k) σ =
      doubleCosetSizeLog p k (u⁻¹ * σ * u) := by
  rw [sylowCosetLog_def]
  conv_lhs => rw [show σ = u * (u⁻¹ * σ * u) * u⁻¹ by group]
  rw [show (↑(MulAut.conj u • sylowBlockSubgroup p k) : Set (Equiv.Perm (Fin (p * k)))) =
      ↑(MulAut.conj u • sylowBlockSubgroup p k) from rfl,
    card_doubleCoset_conj (sylowBlockSubgroup p k) u (u⁻¹ * σ * u),
    card_doubleCoset_sylowBlockSubgroup, Nat.log_pow hp.out.one_lt]

/-- For any Sylow `p`-subgroup `P` (`p` prime, `k < p`) and initial state `σ`, there exists
`σ₀` with the same double-coset log-size and identical TV trajectory at all times `t`. -/
theorem exists_tvDistVec_sylow_eq [hp : Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) (σ : Equiv.Perm (Fin (p * k))) :
    ∃ σ₀ : Equiv.Perm (Fin (p * k)),
      doubleCosetSizeLog p k σ₀ = sylowCosetLog p k (P : Subgroup _) σ ∧
      ∀ t : ℕ,
        ProbabilityTheory.tvDistVec ((sylowBurnsideMatrix p k (P : Subgroup _) ^ t) σ)
            (sylowBurnsideStatDist p k (P : Subgroup _)) =
          ProbabilityTheory.tvDistVec
            ((sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ₀)
            (sylowBurnsideStatDist p k (sylowBlockSubgroup p k)) := by
  obtain ⟨u, hu⟩ := exists_sylow_conj_eq p k hk P
  refine ⟨u⁻¹ * σ * u, by rw [hu, sylowCosetLog_conj_sylowBlockSubgroup], fun t ↦ ?_⟩
  rw [hu]
  conv_lhs => rw [show σ = u * (u⁻¹ * σ * u) * u⁻¹ by group]
  exact tvDistVec_sylowBurnsideMatrix_pow_conj p k (sylowBlockSubgroup p k) u (u⁻¹ * σ * u) t

/-- Worst-case TV distance `maxTvDist` is identical for every Sylow `p`-subgroup when `p` is
prime and `k < p`. -/
theorem maxTvDist_sylowBurnsideMatrix_sylow_eq [hp : Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) (t : ℕ) :
    (sylowBurnsideMatrix p k (P : Subgroup _)).maxTvDist
        (sylowBurnsideStatDist p k (P : Subgroup _)) t =
      (sylowBurnsideMatrix p k (sylowBlockSubgroup p k)).maxTvDist
        (sylowBurnsideStatDist p k (sylowBlockSubgroup p k)) t := by
  obtain ⟨u, hu⟩ := exists_sylow_conj_eq p k hk P
  rw [hu, maxTvDist_sylowBurnsideMatrix_conj]

end SylowBurnsideProcess

end Papers.arxiv_2511_01058
