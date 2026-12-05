module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Welters, "Effective Operators in the
   Theory of Composites: Hilbert Space Framework", arXiv:2512.09860 (v1),
   https://arxiv.org/abs/2512.09860. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09860.MultiphaseBessmertnyi
public import Papers.arxiv_2512_09860.PeriodicOperators

/-!
# Isotropic Multiphase Periodic Conductivity, 2D Duality, and Wiener Bounds

Formalizes Section 3 (`L673–766`) of Aaron Welters, *Effective Operators in the Theory of
Composites: Hilbert Space Framework* (`arXiv:2512.09860v1`): measurable `n`-phase partitions of the
periodic unit cell, phase multiplication projections `Λᵢ = L_{χᵢ}`, the orthogonal
`Z(n)`-subspace collection `ℭ = (H, U, E, J, P₁, ..., Pₙ)`, 2D Keller–Dykhne–Mendelson duality
(`L717–742`), and classical Wiener bounds and monotonicity for the effective conductivity tensor
`σ_*(z)` (`L745–766`).

## Source correspondence

Cites `AWeltersEffectiveOperatorsTheoryCompositesHilbertSpaceFramework.tex`
(`arXiv:2512.09860v1`):
* `L673–714`: `PeriodicPhasePartition`, `phaseIndicator`, `phaseMulOp`, `phaseSubspace`,
  `periodicPhaseCollection`, `phaseEffectiveTensor`, `volumeFraction`.
* `L717–742`: `rot90Matrix`, `rot90Op`, `cor_periodicKellerDykhneMendelsonDuality`.
* `L745–766`: `cor_periodicWienerBounds` (`WienerBdsOpVer`).

## Formalization notes

None in this section.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_09860

open MeasureTheory ContinuousLinearMap Submodule UnitAddTorus
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace ComplexConjugate ENNReal

/-! ### 1. Measurable Multiphase Partition and Periodic `Z(n)`-Subspace Collection -/

section MultiphasePeriodic

/-- A measurable partition of the periodic unit cell `𝕋^d` into phases of positive measure
(`L673–678`). -/
structure PeriodicPhasePartition (ι : Type*) (d : ℕ) where
  /-- Measurable region `Ωᵢ ⊆ 𝕋^d` occupied by phase `i`. -/
  region : ι → Set (UnitAddTorus (Fin d))
  /-- Each phase region is measurable. -/
  measurable_region : ∀ i, MeasurableSet (region i)
  /-- Distinct phase regions are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (region i) (region j)
  /-- Phase regions cover the entire unit cell `𝕋^d`. -/
  iUnion_eq_univ : (⋃ i, region i) = Set.univ
  /-- Each phase occupies positive measure (`|Ωᵢ| > 0`). -/
  measure_pos : ∀ i, 0 < (volume : Measure (UnitAddTorus (Fin d))) (region i)

variable {𝕜 ι : Type*} {d : ℕ} [RCLike 𝕜]

/-- Volume fraction `fᵢ = |Ωᵢ| / |𝕋^d| = |Ωᵢ|` of phase `i` (`L752`). -/
def PeriodicPhasePartition.volumeFraction (P : PeriodicPhasePartition ι d) (i : ι) : ℝ :=
  ((volume : Measure (UnitAddTorus (Fin d))) (P.region i)).toReal

/-- Definitional unfolding of `volumeFraction`. -/
theorem PeriodicPhasePartition.volumeFraction_def (P : PeriodicPhasePartition ι d) (i : ι) :
    P.volumeFraction i = ((volume : Measure (UnitAddTorus (Fin d))) (P.region i)).toReal := by rfl

/-- Positivity `0 < fᵢ` of each phase volume fraction. -/
theorem PeriodicPhasePartition.volumeFraction_pos (P : PeriodicPhasePartition ι d) (i : ι) :
    0 < P.volumeFraction i :=
  ENNReal.toReal_pos (P.measure_pos i).ne' (measure_ne_top volume (P.region i))

/-- Nonemptiness of the phase index set `ι` (forced by `⋃ i, Ωᵢ = univ`). -/
theorem PeriodicPhasePartition.nonempty_index (P : PeriodicPhasePartition ι d) : Nonempty ι := by
  have hx : (0 : UnitAddTorus (Fin d)) ∈ ⋃ i, P.region i := by
    rw [P.iUnion_eq_univ]; exact Set.mem_univ _
  obtain ⟨i, _⟩ := Set.mem_iUnion.mp hx
  exact ⟨i⟩

private theorem memLp_indicator_one (P : PeriodicPhasePartition ι d) (i : ι) :
    MemLp (Set.indicator (P.region i) (fun _ : UnitAddTorus (Fin d) ↦ (1 : 𝕜))) ∞
      (volume : Measure (UnitAddTorus (Fin d))) :=
  memLp_top_of_bound (aestronglyMeasurable_const.indicator (P.measurable_region i)) 1
    (.of_forall fun x ↦ by by_cases hx : x ∈ P.region i <;> simp [Set.indicator, hx])

section
variable (𝕜)

/-- Characteristic function `χᵢ ∈ L^∞(𝕋^d; 𝕜)` of phase `i` (`L680–688`). -/
def phaseIndicator (P : PeriodicPhasePartition ι d) (i : ι) :
    Lp 𝕜 ∞ (volume : Measure (UnitAddTorus (Fin d))) :=
  (memLp_indicator_one (𝕜 := 𝕜) P i).toLp
    (Set.indicator (P.region i) (fun _ : UnitAddTorus (Fin d) ↦ (1 : 𝕜)))

end

/-- Pointwise a.e. characterization of `phaseIndicator`. -/
theorem phaseIndicator_ae (P : PeriodicPhasePartition ι d) (i : ι) :
    (phaseIndicator 𝕜 P i : UnitAddTorus (Fin d) → 𝕜) =ᵐ[volume]
      Set.indicator (P.region i) (fun _ ↦ (1 : 𝕜)) :=
  (memLp_indicator_one (𝕜 := 𝕜) P i).coeFn_toLp

/-- `χᵢ * χᵢ = χᵢ` in `L^∞(𝕋^d; 𝕜)`. -/
@[simp, grind =] theorem phaseIndicator_mul_self (P : PeriodicPhasePartition ι d) (i : ι) :
    phaseIndicator 𝕜 P i * phaseIndicator 𝕜 P i = phaseIndicator 𝕜 P i := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul (phaseIndicator 𝕜 P i) (phaseIndicator 𝕜 P i),
    phaseIndicator_ae (𝕜 := 𝕜) P i] with x hmul hχ
  simp only [Pi.mul_apply] at hmul
  rw [hmul, hχ]; by_cases hx : x ∈ P.region i <;> simp [Set.indicator, hx]

/-- `χᵢ * χⱼ = 0` for `i ≠ j` in `L^∞(𝕋^d; 𝕜)`. -/
theorem phaseIndicator_mul_ne (P : PeriodicPhasePartition ι d) {i j : ι} (hij : i ≠ j) :
    phaseIndicator 𝕜 P i * phaseIndicator 𝕜 P j = 0 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul (phaseIndicator 𝕜 P i) (phaseIndicator 𝕜 P j),
    phaseIndicator_ae (𝕜 := 𝕜) P i, phaseIndicator_ae (𝕜 := 𝕜) P j,
    Lp.coeFn_zero 𝕜 ∞ (volume : Measure (UnitAddTorus (Fin d)))] with x hmul hi hj h0
  simp only [Pi.mul_apply] at hmul
  rw [hmul, hi, hj, h0]
  by_cases hxi : x ∈ P.region i
  · have hxj : x ∉ P.region j := Set.disjoint_left.mp (P.pairwise_disjoint hij) hxi
    simp [Set.indicator, hxi, hxj]
  · simp [Set.indicator, hxi]

/-- `star χᵢ = χᵢ` in `L^∞(𝕋^d; 𝕜)`. -/
@[simp, grind =] theorem star_phaseIndicator (P : PeriodicPhasePartition ι d) (i : ι) :
    star (phaseIndicator 𝕜 P i) = phaseIndicator 𝕜 P i := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (phaseIndicator 𝕜 P i),
    phaseIndicator_ae (𝕜 := 𝕜) P i] with x hst hχ
  rw [hst, Pi.star_apply, hχ]; by_cases hx : x ∈ P.region i <;> simp [Set.indicator, hx]

/-- Integral of `χᵢ` over `𝕋^d` equals the volume fraction `fᵢ` (`L752`). -/
theorem integral_phaseIndicator (P : PeriodicPhasePartition ι d) (i : ι) :
    ∫ x : UnitAddTorus (Fin d), (phaseIndicator 𝕜 P i : UnitAddTorus (Fin d) → 𝕜) x =
      (P.volumeFraction i : 𝕜) := by
  rw [integral_congr_ae (phaseIndicator_ae (𝕜 := 𝕜) P i),
    integral_indicator_const (1 : 𝕜) (P.measurable_region i), Measure.real,
    PeriodicPhasePartition.volumeFraction_def, RCLike.real_smul_eq_coe_mul, mul_one]

section
variable (𝕜)

/-- Phase multiplication operator `Λᵢ = L_{χᵢ}` on `PeriodicVecL2 𝕜 d` (`L703`). -/
def phaseMulOp (P : PeriodicPhasePartition ι d) (i : ι) :
    PeriodicVecL2 𝕜 d →L[𝕜] PeriodicVecL2 𝕜 d :=
  scalarMulOp (phaseIndicator 𝕜 P i)

end

/-- Definitional unfolding of `phaseMulOp`. -/
theorem phaseMulOp_def (P : PeriodicPhasePartition ι d) (i : ι) :
    phaseMulOp 𝕜 P i = scalarMulOp (phaseIndicator 𝕜 P i) := by rfl

/-- `Λᵢ² = Λᵢ`. -/
@[simp, grind =] theorem phaseMulOp_comp_self (P : PeriodicPhasePartition ι d) (i : ι) :
    phaseMulOp 𝕜 P i ∘L phaseMulOp 𝕜 P i = phaseMulOp 𝕜 P i := by
  rw [phaseMulOp_def, scalarMulOp_comp, phaseIndicator_mul_self]

/-- `Λᵢ Λⱼ = 0` for `i ≠ j`. -/
theorem phaseMulOp_comp_ne (P : PeriodicPhasePartition ι d) {i j : ι} (hij : i ≠ j) :
    phaseMulOp 𝕜 P i ∘L phaseMulOp 𝕜 P j = 0 := by
  rw [phaseMulOp_def, phaseMulOp_def, scalarMulOp_comp, phaseIndicator_mul_ne P hij,
    scalarMulOp_zero]

/-- `Λᵢ* = Λᵢ`. -/
@[simp, grind =] theorem phaseMulOp_adjoint (P : PeriodicPhasePartition ι d) (i : ι) :
    (phaseMulOp 𝕜 P i).adjoint = phaseMulOp 𝕜 P i := by
  rw [phaseMulOp_def, scalarMulOp_adjoint, star_phaseIndicator]

section
variable (𝕜)

/-- Phase subspace `Pᵢ = L_{χᵢ}(H)` of fields supported in phase `i` (`L691`). -/
def phaseSubspace (P : PeriodicPhasePartition ι d) (i : ι) : Submodule 𝕜 (PeriodicVecL2 𝕜 d) :=
  LinearMap.range (phaseMulOp 𝕜 P i).toLinearMap

end

/-- Membership characterization `F ∈ Pᵢ ↔ Λᵢ F = F`. -/
@[simp, grind =] theorem mem_phaseSubspace_iff (P : PeriodicPhasePartition ι d) (i : ι)
    (F : PeriodicVecL2 𝕜 d) :
    F ∈ phaseSubspace 𝕜 P i ↔ phaseMulOp 𝕜 P i F = F := by
  constructor
  · rintro ⟨G, rfl⟩
    exact DFunLike.congr_fun (phaseMulOp_comp_self (𝕜 := 𝕜) P i) G
  · intro h; exact ⟨F, h⟩

/-- `phaseSubspace 𝕜 P i` is closed in `PeriodicVecL2 𝕜 d`. -/
theorem isClosed_phaseSubspace (P : PeriodicPhasePartition ι d) (i : ι) :
    IsClosed ((phaseSubspace 𝕜 P i : Submodule 𝕜 (PeriodicVecL2 𝕜 d)) :
      Set (PeriodicVecL2 𝕜 d)) := by
  have hker : phaseSubspace 𝕜 P i =
      LinearMap.ker ((ContinuousLinearMap.id 𝕜 (PeriodicVecL2 𝕜 d) -
        phaseMulOp 𝕜 P i).toLinearMap) := by
    ext F
    simp only [mem_phaseSubspace_iff, LinearMap.mem_ker, coe_coe, sub_apply, id_apply, sub_eq_zero]
    exact eq_comm
  rw [hker]; exact ContinuousLinearMap.isClosed_ker _

/-- Orthogonal projection onto `Pᵢ` equals `Λᵢ = L_{χᵢ}` (`L703`). -/
theorem starProjection_phaseSubspace (P : PeriodicPhasePartition ι d) (i : ι)
    [CompleteSpace (phaseSubspace 𝕜 P i)] :
    (phaseSubspace 𝕜 P i).starProjection = phaseMulOp 𝕜 P i := by
  ext F : 1
  refine Submodule.eq_starProjection_of_mem_orthogonal (K := phaseSubspace 𝕜 P i)
    ⟨F, rfl⟩ fun G hG ↦ ?_
  have hGF : phaseMulOp 𝕜 P i G = G := (mem_phaseSubspace_iff P i G).mp hG
  calc ⟪G, F - phaseMulOp 𝕜 P i F⟫_𝕜
      = ⟪(phaseMulOp 𝕜 P i).adjoint G, F - phaseMulOp 𝕜 P i F⟫_𝕜 := by
          rw [phaseMulOp_adjoint, hGF]
    _ = ⟪G, phaseMulOp 𝕜 P i (F - phaseMulOp 𝕜 P i F)⟫_𝕜 := adjoint_inner_left ..
    _ = ⟪G, phaseMulOp 𝕜 P i F - (phaseMulOp 𝕜 P i ∘L phaseMulOp 𝕜 P i) F⟫_𝕜 := by
          rw [map_sub, comp_apply]
    _ = 0 := by rw [phaseMulOp_comp_self, sub_self, inner_zero_right]

/-- Pairwise orthogonality of phase subspaces `Pᵢ ⊥ Pⱼ` (`L699`). -/
theorem pairwise_isOrtho_phaseSubspace (P : PeriodicPhasePartition ι d) :
    Pairwise fun i j ↦ (phaseSubspace 𝕜 P i).IsOrtho (phaseSubspace 𝕜 P j) := by
  intro i j hij
  rw [Submodule.isOrtho_iff_inner_eq]
  intro F hF G hG
  have hFi := (mem_phaseSubspace_iff P i F).mp hF
  have hGj := (mem_phaseSubspace_iff P j G).mp hG
  calc ⟪F, G⟫_𝕜 = ⟪(phaseMulOp 𝕜 P i).adjoint F, phaseMulOp 𝕜 P j G⟫_𝕜 := by
          rw [phaseMulOp_adjoint, hFi, hGj]
    _ = ⟪F, (phaseMulOp 𝕜 P i ∘L phaseMulOp 𝕜 P j) G⟫_𝕜 := adjoint_inner_left ..
    _ = 0 := by rw [phaseMulOp_comp_ne P hij, zero_apply, inner_zero_right]

section FinitePhases

variable [Fintype ι]

/-- Phase volume fractions sum to `1`. -/
theorem PeriodicPhasePartition.sum_volumeFraction (P : PeriodicPhasePartition ι d) :
    ∑ i, P.volumeFraction i = 1 := by
  have huniv : (volume : Measure (UnitAddTorus (Fin d))) (⋃ i ∈ (Finset.univ : Finset ι),
      P.region i) = 1 := by
    have heq : (⋃ i ∈ (Finset.univ : Finset ι), P.region i) = Set.univ := by
      simpa using P.iUnion_eq_univ
    rw [heq, measure_univ]
  have hsum : (∑ i, (volume : Measure (UnitAddTorus (Fin d))) (P.region i)) = 1 := by
    rw [← measure_biUnion_finset (s := Finset.univ)
      (fun i _ j _ hij ↦ P.pairwise_disjoint hij) (fun i _ ↦ P.measurable_region i)]
    exact huniv
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum fun i _ ↦ measure_ne_top volume (P.region i), ENNReal.toReal_one] at hreal
  exact hreal

private theorem coeFn_finset_sum_linf {κ : Type*} (s : Finset κ)
    (g : κ → Lp 𝕜 ∞ (volume : Measure (UnitAddTorus (Fin d)))) :
    ((∑ i ∈ s, g i : Lp 𝕜 ∞ (volume : Measure (UnitAddTorus (Fin d)))) :
        UnitAddTorus (Fin d) → 𝕜) =ᵐ[volume] fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero 𝕜 ∞ (volume : Measure (UnitAddTorus (Fin d)))] with _ hx
    rw [Finset.sum_empty, Finset.sum_empty]; exact hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with _ hadd hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact hadd.trans (by rw [Pi.add_apply, hih])

/-- `∑ i, χᵢ = 1` in `L^∞(𝕋^d; 𝕜)`. -/
theorem sum_phaseIndicator (P : PeriodicPhasePartition ι d) :
    ∑ i, phaseIndicator 𝕜 P i = 1 := by
  apply Lp.ext
  filter_upwards [coeFn_finset_sum_linf Finset.univ (phaseIndicator 𝕜 P),
    ae_all_iff.mpr (fun i ↦ phaseIndicator_ae (𝕜 := 𝕜) P i),
    Lp.coeFn_one (E := 𝕜) (μ := (volume : Measure (UnitAddTorus (Fin d))))] with x hsum hi h1
  rw [hsum, h1, Pi.one_apply]
  have hx : x ∈ ⋃ i, P.region i := by rw [P.iUnion_eq_univ]; exact Set.mem_univ x
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hx
  rw [Finset.sum_eq_single i₀]
  · rw [hi i₀, Set.indicator_of_mem hi₀]
  · intro j _ hji
    rw [hi j, Set.indicator_of_notMem (Set.disjoint_left.mp (P.pairwise_disjoint hji.symm) hi₀)]
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- `∑ i, Λᵢ = 1`. -/
theorem sum_phaseMulOp (P : PeriodicPhasePartition ι d) :
    ∑ i, phaseMulOp 𝕜 P i = 1 := by
  have hsum : ∀ s : Finset ι,
      ∑ i ∈ s, phaseMulOp 𝕜 P i = scalarMulOp (∑ i ∈ s, phaseIndicator 𝕜 P i) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, phaseMulOp_def, scalarMulOp_add]
  rw [hsum Finset.univ, sum_phaseIndicator, scalarMulOp_one]

omit [Fintype ι] in
/-- Phase subspaces span the whole space: `⨆ i, Pᵢ = ⊤` (`L699`). -/
theorem iSup_phaseSubspace_eq_top [Finite ι] (P : PeriodicPhasePartition ι d) :
    (⨆ i, phaseSubspace 𝕜 P i) = ⊤ := by
  have : Fintype ι := Fintype.ofFinite ι
  refine eq_top_iff.mpr fun F _ ↦ ?_
  have hF : F = ∑ i, phaseMulOp 𝕜 P i F := by
    simpa [sum_apply] using (DFunLike.congr_fun (sum_phaseMulOp (𝕜 := 𝕜) P) F).symm
  rw [hF]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨F, rfl⟩

section
variable (𝕜)

/-- Orthogonal `Z(n)`-subspace collection `ℭ = (H, U, E, J, P₁, ..., Pₙ)` for an isotropic
multiphase periodic composite (`L693–704`). -/
@[expose] def periodicPhaseCollection (P : PeriodicPhasePartition ι d) :
    ZSubspaceCollection 𝕜 ι (PeriodicVecL2 𝕜 d) where
  triple := periodicHodgeTriple 𝕜 d
  phase := phaseSubspace 𝕜 P
  isClosedPhase := isClosed_phaseSubspace P
  orthoPhase := pairwise_isOrtho_phaseSubspace P
  iSup_eq_top := iSup_phaseSubspace_eq_top P

end

/-- The triple of `periodicPhaseCollection` is `periodicHodgeTriple`. -/
@[simp, grind =] theorem periodicPhaseCollection_triple (P : PeriodicPhasePartition ι d) :
    (periodicPhaseCollection 𝕜 P).triple = periodicHodgeTriple 𝕜 d := by rfl

/-- The `i`-th phase projection of `periodicPhaseCollection` is `Λᵢ = L_{χᵢ}` (`L703`). -/
@[simp, grind =] theorem periodicPhaseCollection_phaseProj (P : PeriodicPhasePartition ι d)
    (i : ι) :
    (periodicPhaseCollection 𝕜 P).phaseProj i = phaseMulOp 𝕜 P i := by
  rw [ZSubspaceCollection.phaseProj_def]
  have : CompleteSpace ↥(phaseSubspace 𝕜 P i) := (isClosed_phaseSubspace P i).completeSpace_coe
  exact starProjection_phaseSubspace P i

/-- The composite conductivity operator `L_{σ(z)} = ∑ i, zᵢ Λᵢ` (`L711–713`). -/
theorem periodicPhaseCollection_phaseOp (P : PeriodicPhasePartition ι d) (z : ι → 𝕜) :
    (periodicPhaseCollection 𝕜 P).phaseOp z = scalarMulOp (∑ i, z i • phaseIndicator 𝕜 P i) := by
  rw [ZSubspaceCollection.phaseOp_def]
  have hsum : ∀ s : Finset ι,
      ∑ i ∈ s, z i • (periodicPhaseCollection 𝕜 P).phaseProj i =
        scalarMulOp (∑ i ∈ s, z i • phaseIndicator 𝕜 P i) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, periodicPhaseCollection_phaseProj,
        phaseMulOp_def, scalarMulOp_add, scalarMulOp_smul]
  exact hsum Finset.univ

omit [Fintype ι] in
private theorem projU_phaseMulOp_of_mem_U (P : PeriodicPhasePartition ι d) (i : ι)
    {u : PeriodicVecL2 𝕜 d} (hu : u ∈ (periodicHodgeTriple 𝕜 d).U) :
    (periodicHodgeTriple 𝕜 d).projU (phaseMulOp 𝕜 P i u) = (P.volumeFraction i : 𝕜) • u := by
  have hu' : u = Lp.const 2 volume (vecAvg u) :=
    (mem_uniformSubspace_iff u).mp ((periodicHodgeTriple_U 𝕜 d) ▸ hu)
  rw [projU_eq_const_vecAvg]
  have havg : vecAvg (phaseMulOp 𝕜 P i u) = (P.volumeFraction i : 𝕜) • vecAvg u := by
    rw [vecAvg_def]
    have hae : (phaseMulOp 𝕜 P i u :
        UnitAddTorus (Fin d) → EuclideanSpace 𝕜 (Fin d)) =ᵐ[volume]
        fun x ↦ (phaseIndicator 𝕜 P i : UnitAddTorus (Fin d) → 𝕜) x • vecAvg u := by
      have hu_ae : (u : UnitAddTorus (Fin d) → EuclideanSpace 𝕜 (Fin d)) =ᵐ[volume]
          (Lp.const 2 volume (vecAvg u) : UnitAddTorus (Fin d) → EuclideanSpace 𝕜 (Fin d)) :=
        Filter.EventuallyEq.of_eq (congrArg (fun f : PeriodicVecL2 𝕜 d ↦
          (f : UnitAddTorus (Fin d) → EuclideanSpace 𝕜 (Fin d))) hu')
      filter_upwards [scalarMulOp_ae (phaseIndicator 𝕜 P i) u,
        hu_ae, Lp.coeFn_const 2 volume (vecAvg u)] with x h1 h2 h3
      rw [phaseMulOp_def, h1, h2, h3]; rfl
    rw [integral_congr_ae hae, integral_smul_const, integral_phaseIndicator]
  rw [havg, ← Lp.constL_apply (p := 2) (μ := volume) (𝕜 := 𝕜), map_smul, Lp.constL_apply, ← hu']

omit [Fintype ι] in
private theorem block00_phaseMulOp (P : PeriodicPhasePartition ι d) (i : ι) :
    (periodicHodgeTriple 𝕜 d).block00 (phaseMulOp 𝕜 P i) =
      (P.volumeFraction i : 𝕜) •
        (1 : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U) := by
  ext u : 1; apply Subtype.ext
  rw [OrthogonalTriple.block00_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    ← OrthogonalTriple.projU_def, projU_phaseMulOp_of_mem_U P i u.2, smul_apply, one_apply_eq_self,
    Submodule.coe_smul]

/-- Compression of `Λᵢ` onto `U` is scalar multiplication by the volume fraction `fᵢ` (`L763`). -/
theorem periodicPhaseCollection_phaseCompression (P : PeriodicPhasePartition ι d) (i : ι) :
    (periodicPhaseCollection 𝕜 P).phaseCompression i =
      (P.volumeFraction i : 𝕜) •
        (1 : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U) := by
  ext u : 1
  apply Subtype.ext
  have hproj : ((periodicPhaseCollection 𝕜 P).phase i).starProjection = phaseMulOp 𝕜 P i := by
    rw [← ZSubspaceCollection.phaseProj_def, periodicPhaseCollection_phaseProj]
  rw [ZSubspaceCollection.phaseCompression_apply]
  change (periodicHodgeTriple 𝕜 d).U.starProjection
      (((periodicPhaseCollection 𝕜 P).phase i).starProjection (u : PeriodicVecL2 𝕜 d)) =
      (P.volumeFraction i : 𝕜) • (u : PeriodicVecL2 𝕜 d)
  rw [hproj, ← OrthogonalTriple.projU_def]
  exact projU_phaseMulOp_of_mem_U P i ((periodicPhaseCollection_triple (𝕜 := 𝕜) P) ▸ u.2)

/-- Effective conductivity tensor `σ_*(z) ∈ 𝕜^{d×d}` of the isotropic `n`-phase periodic
composite (`L714`). -/
def phaseEffectiveTensor (P : PeriodicPhasePartition ι d) (z : ι → 𝕜) :
    Matrix (Fin d) (Fin d) 𝕜 :=
  effectiveTensor ((periodicPhaseCollection 𝕜 P).phaseOp z)

/-- Definitional unfolding of `phaseEffectiveTensor`. -/
theorem phaseEffectiveTensor_def (P : PeriodicPhasePartition ι d) (z : ι → 𝕜) :
    phaseEffectiveTensor P z = effectiveTensor ((periodicPhaseCollection 𝕜 P).phaseOp z) := by rfl

/-- Well-definedness of `σ_*(z)` on the rotated polyplane domain `D` (`L714`). -/
theorem phaseEffectiveTensor_wellDefined (P : PeriodicPhasePartition ι d)
    {z : ι → ℂ} (hz : z ∈ rotatedPolyplaneDomain ι) :
    HypH0 (periodicHodgeTriple ℂ d) ((periodicPhaseCollection ℂ P).phaseOp z) ∧
    IsEffectiveOperator (periodicHodgeTriple ℂ d) ((periodicPhaseCollection ℂ P).phaseOp z)
      (matToUEquiv ℂ d (phaseEffectiveTensor P z)) ∧
    ∀ σ : Matrix (Fin d) (Fin d) ℂ,
      IsEffectiveOperator (periodicHodgeTriple ℂ d) ((periodicPhaseCollection ℂ P).phaseOp z)
        (matToUEquiv ℂ d σ) → σ = phaseEffectiveTensor P z := by
  have hreal := prop_effOpBessRealization (periodicPhaseCollection ℂ P) hz
  have h0 : HypH0 (periodicHodgeTriple ℂ d) ((periodicPhaseCollection ℂ P).phaseOp z) := hreal.2.1
  refine ⟨h0, ?_, fun σ hσ ↦ effectiveTensor_unique h0 σ hσ⟩
  rw [phaseEffectiveTensor_def, matToUEquiv_effectiveTensor]
  exact hreal.2.2.2.1

end FinitePhases

end MultiphasePeriodic

/-! ### 2. 2D Keller–Dykhne–Mendelson Duality for Isotropic Multiphase Conductivity -/

section PeriodicDuality2D

/-- Clockwise 90-degree rotation matrix `R = [[0, 1], [-1, 0]]` (`L720–723`). -/
def rot90Matrix (𝕜 : Type*) [Ring 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![0, 1; -1, 0]

/-- Definitional unfolding of `rot90Matrix`. -/
theorem rot90Matrix_def (𝕜 : Type*) [Ring 𝕜] :
    rot90Matrix 𝕜 = !![0, 1; -1, 0] := by rfl

/-- `R * (-R) = 1` for `rot90Matrix`. -/
theorem rot90Matrix_mul_neg (𝕜 : Type*) [Ring 𝕜] :
    rot90Matrix 𝕜 * (-rot90Matrix 𝕜) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot90Matrix, Matrix.mul_apply]

/-- `(-R) * R = 1` for `rot90Matrix`. -/
theorem neg_rot90Matrix_mul (𝕜 : Type*) [Ring 𝕜] :
    (-rot90Matrix 𝕜) * rot90Matrix 𝕜 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot90Matrix, Matrix.mul_apply]

/-- `rot90Matrix 𝕜` is invertible (`IsUnit`). -/
theorem isUnit_rot90Matrix (𝕜 : Type*) [Ring 𝕜] : IsUnit (rot90Matrix 𝕜) :=
  isUnit_iff_exists.mpr ⟨-rot90Matrix 𝕜, rot90Matrix_mul_neg 𝕜, neg_rot90Matrix_mul 𝕜⟩

/-- `R⁻¹ = -R` for `rot90Matrix 𝕜` over a commutative ring. -/
theorem rot90Matrix_inv (𝕜 : Type*) [CommRing 𝕜] :
    (rot90Matrix 𝕜)⁻¹ = -rot90Matrix 𝕜 := by
  rw [Matrix.nonsing_inv_eq_ringInverse]
  rw [← mul_one (Ring.inverse (rot90Matrix 𝕜)), ← rot90Matrix_mul_neg 𝕜, ← mul_assoc,
    Ring.inverse_mul_cancel _ (isUnit_rot90Matrix 𝕜), one_mul]

/-- `Rᴴ = -R` for `rot90Matrix 𝕜` over any `[RCLike 𝕜]`. -/
theorem rot90Matrix_conjTranspose (𝕜 : Type*) [RCLike 𝕜] :
    (rot90Matrix 𝕜)ᴴ = -rot90Matrix 𝕜 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot90Matrix]

/-- Left-multiplication operator `L_R` by clockwise 90-degree rotation on `PeriodicVecL2 𝕜 2`. -/
def rot90Op (𝕜 : Type*) [RCLike 𝕜] : PeriodicVecL2 𝕜 2 →L[𝕜] PeriodicVecL2 𝕜 2 :=
  matrixMulOp (fun i j ↦ Lp.const ∞ (volume : Measure (UnitAddTorus (Fin 2))) (rot90Matrix 𝕜 i j))

/-- `rot90Op 𝕜` coincides with `(Matrix.toEuclideanCLM (rot90Matrix 𝕜)).compLpL 2 volume`. -/
theorem rot90Op_eq_compLpL (𝕜 : Type*) [RCLike 𝕜] :
    rot90Op 𝕜 = (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜)).compLpL 2 volume :=
  matrixMulOp_const (rot90Matrix 𝕜)

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

private theorem rot90CLM_apply_zero (v : EuclideanSpace 𝕜 (Fin 2)) :
    (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜) v) 0 = v 1 := by
  simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, rot90Matrix]

private theorem rot90CLM_apply_one (v : EuclideanSpace 𝕜 (Fin 2)) :
    (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜) v) 1 = -v 0 := by
  simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, rot90Matrix]

private theorem rot90Op_ae (F : PeriodicVecL2 𝕜 2) :
    (rot90Op 𝕜 F : UnitAddTorus (Fin 2) → EuclideanSpace 𝕜 (Fin 2)) =ᵐ[volume]
      fun x ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜) (F x) := by
  rw [rot90Op_eq_compLpL]
  exact (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜)).coeFn_compLpL F

private theorem rot90Op_comp_self : rot90Op 𝕜 ∘L rot90Op 𝕜 = -1 := by
  ext F : 1
  simp only [comp_apply, neg_apply, one_apply_eq_self]
  apply Lp.ext
  filter_upwards [rot90Op_ae (rot90Op 𝕜 F), rot90Op_ae F, Lp.coeFn_neg F] with x h1 h2 hneg
  rw [h1, h2, hneg]; ext i; fin_cases i
  · simp [rot90CLM_apply_zero, rot90CLM_apply_one]
  · simp [rot90CLM_apply_zero, rot90CLM_apply_one]

private theorem isUnit_rot90Op : IsUnit (rot90Op 𝕜) :=
  isUnit_iff_exists.mpr ⟨-rot90Op 𝕜,
    by rw [ContinuousLinearMap.mul_def, comp_neg, rot90Op_comp_self, neg_neg],
    by rw [ContinuousLinearMap.mul_def, neg_comp, rot90Op_comp_self, neg_neg]⟩

private theorem ringInverse_rot90Op : Ring.inverse (rot90Op 𝕜) = -rot90Op 𝕜 := by
  have hm : rot90Op 𝕜 * (-rot90Op 𝕜) = 1 := by
    rw [ContinuousLinearMap.mul_def, comp_neg, rot90Op_comp_self, neg_neg]
  rw [← mul_one (Ring.inverse (rot90Op 𝕜)), ← hm, ← mul_assoc,
    Ring.inverse_mul_cancel _ isUnit_rot90Op, one_mul]

private theorem adjoint_rot90Op : (rot90Op 𝕜).adjoint = Ring.inverse (rot90Op 𝕜) := by
  rw [ringInverse_rot90Op]
  refine ((eq_adjoint_iff (-rot90Op 𝕜) (rot90Op 𝕜)).mpr fun F G ↦ ?_).symm
  rw [neg_apply, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg (rot90Op 𝕜 F), rot90Op_ae F, rot90Op_ae G] with x hneg hF hG
  rw [hneg, Pi.neg_apply, hF, hG, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp [rot90CLM_apply_zero, rot90CLM_apply_one, RCLike.inner_apply]; ring

private theorem torusCosCoeff_rot90Op (F : PeriodicVecL2 𝕜 2) (k : Fin 2 → ℤ) :
    torusCosCoeff (rot90Op 𝕜 F) k =
      Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜) (torusCosCoeff F k) :=
  (torusCosCoeff_congr_ae (rot90Op_ae F) k).trans
    (torusCosCoeff_comp_clm
      ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜)).restrictScalars ℝ)
      ((Lp.memLp F).integrable one_le_two) k)

private theorem torusSinCoeff_rot90Op (F : PeriodicVecL2 𝕜 2) (k : Fin 2 → ℤ) :
    torusSinCoeff (rot90Op 𝕜 F) k =
      Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜) (torusSinCoeff F k) :=
  (torusSinCoeff_congr_ae (rot90Op_ae F) k).trans
    (torusSinCoeff_comp_clm
      ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜)).restrictScalars ℝ)
      ((Lp.memLp F).integrable one_le_two) k)

private theorem vecAvg_rot90Op (F : PeriodicVecL2 𝕜 2) :
    vecAvg (rot90Op 𝕜 F) =
      Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜) (vecAvg F) := by
  rw [vecAvg_eq_torusCosCoeff_zero, vecAvg_eq_torusCosCoeff_zero, torusCosCoeff_rot90Op]

private theorem rot90Op_const (v : EuclideanSpace 𝕜 (Fin 2)) :
    rot90Op 𝕜 (Lp.const 2 volume v) =
      Lp.const 2 volume (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜) v) := by
  apply Lp.ext
  filter_upwards [rot90Op_ae (Lp.const 2 volume v), Lp.coeFn_const 2 volume v,
    Lp.coeFn_const 2 volume (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜) v)]
    with x h1 h2 h3
  rw [h1, h2, h3]; rfl

private theorem rot90Op_maps_U (F : PeriodicVecL2 𝕜 2) (hF : F ∈ (periodicHodgeTriple 𝕜 2).U) :
    rot90Op 𝕜 F ∈ (periodicHodgeTriple 𝕜 2).U := by
  rw [periodicHodgeTriple_U, mem_uniformSubspace_iff_exists_const] at hF ⊢
  obtain ⟨v, rfl⟩ := hF
  exact ⟨Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜) v, rot90Op_const v⟩

private theorem rot90Op_maps_E_to_J (F : PeriodicVecL2 𝕜 2)
    (hF : F ∈ (periodicHodgeTriple 𝕜 2).E) :
    rot90Op 𝕜 F ∈ (periodicHodgeTriple 𝕜 2).J := by
  rw [periodicHodgeTriple_E, mem_curlFreeSubspace_iff_fourier] at hF
  rw [periodicHodgeTriple_J, mem_divFreeSubspace_iff_fourier]
  refine ⟨by rw [vecAvg_rot90Op, hF.1, map_zero], fun k ↦ ?_⟩
  have h01 := hF.2 k 0 1
  simp only [Fin.sum_univ_two, torusCosCoeff_rot90Op, torusSinCoeff_rot90Op,
    rot90CLM_apply_zero, rot90CLM_apply_one, mul_neg]
  exact ⟨by rw [h01.1, add_neg_cancel], by rw [h01.2, add_neg_cancel]⟩

private theorem rot90Op_maps_J_to_E (F : PeriodicVecL2 𝕜 2)
    (hF : F ∈ (periodicHodgeTriple 𝕜 2).J) :
    rot90Op 𝕜 F ∈ (periodicHodgeTriple 𝕜 2).E := by
  rw [periodicHodgeTriple_J, mem_divFreeSubspace_iff_fourier] at hF
  rw [periodicHodgeTriple_E, mem_curlFreeSubspace_iff_fourier]
  refine ⟨by rw [vecAvg_rot90Op, hF.1, map_zero], fun k i j ↦ ?_⟩
  have hk := hF.2 k
  simp only [Fin.sum_univ_two] at hk
  simp only [torusCosCoeff_rot90Op, torusSinCoeff_rot90Op]
  fin_cases i <;> fin_cases j
  · exact ⟨rfl, rfl⟩
  · change (k 0 : 𝕜) *
        (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜) (torusCosCoeff F k)) 1 =
        (k 1 : 𝕜) *
        (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜) (torusCosCoeff F k)) 0 ∧
      (k 0 : 𝕜) *
        (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜) (torusSinCoeff F k)) 1 =
        (k 1 : 𝕜) *
        (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜) (torusSinCoeff F k)) 0
    simp only [rot90CLM_apply_zero, rot90CLM_apply_one]
    exact ⟨by linear_combination -hk.1, by linear_combination -hk.2⟩
  · change (k 1 : 𝕜) *
        (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜) (torusCosCoeff F k)) 0 =
        (k 0 : 𝕜) *
        (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜) (torusCosCoeff F k)) 1 ∧
      (k 1 : 𝕜) *
        (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜) (torusSinCoeff F k)) 0 =
        (k 0 : 𝕜) *
        (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin 2) (rot90Matrix 𝕜) (torusSinCoeff F k)) 1
    simp only [rot90CLM_apply_zero, rot90CLM_apply_one]
    exact ⟨by linear_combination hk.1, by linear_combination hk.2⟩
  · exact ⟨rfl, rfl⟩

omit [Fintype ι] in
private theorem rot90Op_comm_phaseMulOp (P : PeriodicPhasePartition ι 2) (i : ι) :
    rot90Op 𝕜 ∘L phaseMulOp 𝕜 P i = phaseMulOp 𝕜 P i ∘L rot90Op 𝕜 := by
  ext F
  filter_upwards [rot90Op_ae (phaseMulOp 𝕜 P i F),
    scalarMulOp_ae (phaseIndicator 𝕜 P i) F,
    scalarMulOp_ae (phaseIndicator 𝕜 P i) (rot90Op 𝕜 F),
    rot90Op_ae F] with x h1 h2 h3 h4
  simp only [comp_apply, phaseMulOp_def] at h1 h3 ⊢
  rw [h1, h2, h3, h4, map_smul]

private theorem rot90Op_maps_phase (P : PeriodicPhasePartition ι 2) (i : ι)
    (F : PeriodicVecL2 𝕜 2) (hF : F ∈ (periodicPhaseCollection 𝕜 P).phase i) :
    rot90Op 𝕜 F ∈ (periodicPhaseCollection 𝕜 P).phase i := by
  change F ∈ phaseSubspace 𝕜 P i at hF
  change rot90Op 𝕜 F ∈ phaseSubspace 𝕜 P i
  rw [mem_phaseSubspace_iff] at hF ⊢
  calc phaseMulOp 𝕜 P i (rot90Op 𝕜 F)
      = (phaseMulOp 𝕜 P i ∘L rot90Op 𝕜) F := rfl
    _ = (rot90Op 𝕜 ∘L phaseMulOp 𝕜 P i) F := by rw [rot90Op_comm_phaseMulOp]
    _ = rot90Op 𝕜 F := by rw [comp_apply, hF]

/-- **2D Keller–Dykhne–Mendelson Duality — Subspace Invariance** (`L717–730`, part (i)):
over any `[RCLike 𝕜]`, clockwise 90-degree rotation `L_R` satisfies `L_R U = U`, `L_R E = J`,
`L_R J = E`, and `L_R Pᵢ = Pᵢ` for all `i`. -/
theorem cor_periodicKellerDykhneMendelsonDuality_subspaces (P : PeriodicPhasePartition ι 2) :
    (rot90Op 𝕜 '' ((periodicHodgeTriple 𝕜 2).U : Set (PeriodicVecL2 𝕜 2)) =
        ((periodicHodgeTriple 𝕜 2).U : Set (PeriodicVecL2 𝕜 2))) ∧
    (rot90Op 𝕜 '' ((periodicHodgeTriple 𝕜 2).E : Set (PeriodicVecL2 𝕜 2)) =
        ((periodicHodgeTriple 𝕜 2).J : Set (PeriodicVecL2 𝕜 2))) ∧
    (rot90Op 𝕜 '' ((periodicHodgeTriple 𝕜 2).J : Set (PeriodicVecL2 𝕜 2)) =
        ((periodicHodgeTriple 𝕜 2).E : Set (PeriodicVecL2 𝕜 2))) ∧
    (∀ i, rot90Op 𝕜 '' ((periodicPhaseCollection 𝕜 P).phase i : Set (PeriodicVecL2 𝕜 2)) =
        ((periodicPhaseCollection 𝕜 P).phase i : Set (PeriodicVecL2 𝕜 2))) := by
  have hRR (F : PeriodicVecL2 𝕜 2) : rot90Op 𝕜 (rot90Op 𝕜 F) = -F := by
    simpa [comp_apply] using DFunLike.congr_fun (rot90Op_comp_self (𝕜 := 𝕜)) F
  refine ⟨Set.Subset.antisymm (fun y ⟨x, hx, hy⟩ ↦ hy ▸ rot90Op_maps_U x hx)
      (fun y hy ↦ ⟨-rot90Op 𝕜 y, (periodicHodgeTriple 𝕜 2).U.neg_mem (rot90Op_maps_U y hy),
        by rw [map_neg, hRR, neg_neg]⟩),
    Set.Subset.antisymm (fun y ⟨x, hx, hy⟩ ↦ hy ▸ rot90Op_maps_E_to_J x hx)
      (fun y hy ↦ ⟨-rot90Op 𝕜 y, (periodicHodgeTriple 𝕜 2).E.neg_mem (rot90Op_maps_J_to_E y hy),
        by rw [map_neg, hRR, neg_neg]⟩),
    Set.Subset.antisymm (fun y ⟨x, hx, hy⟩ ↦ hy ▸ rot90Op_maps_J_to_E x hx)
      (fun y hy ↦ ⟨-rot90Op 𝕜 y, (periodicHodgeTriple 𝕜 2).J.neg_mem (rot90Op_maps_E_to_J y hy),
        by rw [map_neg, hRR, neg_neg]⟩),
    fun i ↦ Set.Subset.antisymm (fun y ⟨x, hx, hy⟩ ↦ hy ▸ rot90Op_maps_phase P i x hx)
      (fun y hy ↦ ⟨-rot90Op 𝕜 y,
        ((periodicPhaseCollection 𝕜 P).phase i).neg_mem (rot90Op_maps_phase P i y hy),
        by rw [map_neg, hRR, neg_neg]⟩)⟩

omit [Fintype ι] in
private theorem matToUEquiv_rot90Matrix_eq_restrict :
    ((rot90Op ℂ).restrict (fun x hx ↦ rot90Op_maps_U x hx) :
        ↥(periodicHodgeTriple ℂ 2).U →L[ℂ] ↥(periodicHodgeTriple ℂ 2).U) =
      matToUEquiv ℂ 2 (rot90Matrix ℂ) := by
  ext u : 1; apply Subtype.ext
  rw [ContinuousLinearMap.restrict_apply, matToUEquiv_apply, constVecEquiv_apply,
    constVecEquiv_symm_apply]
  change rot90Op ℂ (u : PeriodicVecL2 ℂ 2) =
    Lp.const 2 volume (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (rot90Matrix ℂ)
      (vecAvg (u : PeriodicVecL2 ℂ 2)))
  have hu : (u : PeriodicVecL2 ℂ 2) = Lp.const 2 volume (vecAvg (u : PeriodicVecL2 ℂ 2)) :=
    (mem_uniformSubspace_iff (u : PeriodicVecL2 ℂ 2)).mp ((periodicHodgeTriple_U ℂ 2) ▸ u.2)
  nth_rw 1 [hu]
  exact rot90Op_const (vecAvg (u : PeriodicVecL2 ℂ 2))

omit [Fintype ι] in
private theorem transport_kdm_duality {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {T₁ T₂ : OrthogonalTriple ℂ H} (hT : T₁ = T₂)
    {L₁ L₂ R : H →L[ℂ] H}
    {hRU₁ : ∀ x ∈ T₁.U, R x ∈ T₁.U} (hRU₂ : ∀ x ∈ T₂.U, R x ∈ T₂.U)
    (hunit : IsUnit (effectiveOp T₁ L₂))
    (heq : effectiveOp T₁ L₁ =
      R.restrict hRU₁ ∘L Ring.inverse (effectiveOp T₁ L₂) ∘L Ring.inverse (R.restrict hRU₁)) :
    IsUnit (effectiveOp T₂ L₂) ∧
    effectiveOp T₂ L₁ =
      R.restrict hRU₂ ∘L Ring.inverse (effectiveOp T₂ L₂) ∘L Ring.inverse (R.restrict hRU₂) := by
  subst hT
  exact ⟨hunit, heq⟩

omit [Fintype ι] in
private theorem matToUEquiv_mul_inv_mul_inv {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) 𝕜) :
    matToUEquiv 𝕜 d (A * B⁻¹ * A⁻¹) =
      matToUEquiv 𝕜 d A ∘L Ring.inverse (matToUEquiv 𝕜 d B) ∘L
        Ring.inverse (matToUEquiv 𝕜 d A) :=
  calc matToUEquiv 𝕜 d (A * B⁻¹ * A⁻¹)
      = matToUEquiv 𝕜 d (A * B⁻¹) * matToUEquiv 𝕜 d A⁻¹ := matToUEquiv_mul _ _
    _ = (matToUEquiv 𝕜 d A * matToUEquiv 𝕜 d B⁻¹) * matToUEquiv 𝕜 d A⁻¹ :=
        congrArg (· * matToUEquiv 𝕜 d A⁻¹) (matToUEquiv_mul A B⁻¹)
    _ = (matToUEquiv 𝕜 d A * Ring.inverse (matToUEquiv 𝕜 d B)) *
          Ring.inverse (matToUEquiv 𝕜 d A) :=
        congrArg₂ (fun X Y ↦ (matToUEquiv 𝕜 d A * X) * Y)
          (matToUEquiv_inv B) (matToUEquiv_inv A)
    _ = (matToUEquiv 𝕜 d A ∘L Ring.inverse (matToUEquiv 𝕜 d B)) ∘L
          Ring.inverse (matToUEquiv 𝕜 d A) :=
        (ContinuousLinearMap.mul_def _ _).trans
          (congrArg (· ∘L Ring.inverse (matToUEquiv 𝕜 d A))
            (ContinuousLinearMap.mul_def _ _))
    _ = matToUEquiv 𝕜 d A ∘L Ring.inverse (matToUEquiv 𝕜 d B) ∘L
          Ring.inverse (matToUEquiv 𝕜 d A) :=
        ContinuousLinearMap.comp_assoc _ _ _

/-- **2D Keller–Dykhne–Mendelson Duality for Isotropic Multiphase Conductivity** (`L717–742`):
(i) `L_R U = U`, `L_R E = J`, `L_R J = E`, `L_R Pᵢ = Pᵢ`;
(ii) for all `z ∈ D ⊆ ℂ^ι`, `z⁻¹ ∈ D`, `σ_*(z⁻¹)` is invertible, and
`σ_*(z) = R [σ_*(z⁻¹)]⁻¹ R⁻¹`. -/
theorem cor_periodicKellerDykhneMendelsonDuality (P : PeriodicPhasePartition ι 2) :
    ((rot90Op ℂ '' ((periodicHodgeTriple ℂ 2).U : Set (PeriodicVecL2 ℂ 2)) =
        ((periodicHodgeTriple ℂ 2).U : Set (PeriodicVecL2 ℂ 2))) ∧
      (rot90Op ℂ '' ((periodicHodgeTriple ℂ 2).E : Set (PeriodicVecL2 ℂ 2)) =
        ((periodicHodgeTriple ℂ 2).J : Set (PeriodicVecL2 ℂ 2))) ∧
      (rot90Op ℂ '' ((periodicHodgeTriple ℂ 2).J : Set (PeriodicVecL2 ℂ 2)) =
        ((periodicHodgeTriple ℂ 2).E : Set (PeriodicVecL2 ℂ 2))) ∧
      (∀ i, rot90Op ℂ '' ((periodicPhaseCollection ℂ P).phase i : Set (PeriodicVecL2 ℂ 2)) =
        ((periodicPhaseCollection ℂ P).phase i : Set (PeriodicVecL2 ℂ 2)))) ∧
    ∀ {z : ι → ℂ}, z ∈ rotatedPolyplaneDomain ι →
      let zinv : ι → ℂ := fun i ↦ (z i)⁻¹
      zinv ∈ rotatedPolyplaneDomain ι ∧
      IsUnit (phaseEffectiveTensor P zinv) ∧
      phaseEffectiveTensor P z =
        rot90Matrix ℂ * (phaseEffectiveTensor P zinv)⁻¹ * (rot90Matrix ℂ)⁻¹ := by
  obtain ⟨hsubs, _, hdual⟩ := cor_abstractMultiPhaseKellerDykhneMendelsonDuality
    (periodicPhaseCollection ℂ P) isUnit_rot90Op adjoint_rot90Op ringInverse_rot90Op
    rot90Op_maps_U rot90Op_maps_E_to_J rot90Op_maps_J_to_E (rot90Op_maps_phase P)
  refine ⟨hsubs, fun {z} hz ↦ ?_⟩
  obtain ⟨hzinv, _, hEffUnitC, hEffEqC⟩ := hdual hz
  obtain ⟨hEffUnit, hEffEq⟩ := transport_kdm_duality
    (periodicPhaseCollection_triple (𝕜 := ℂ) P) rot90Op_maps_U hEffUnitC hEffEqC
  have hUnitOp : IsUnit (matToUEquiv ℂ 2 (phaseEffectiveTensor P (fun i ↦ (z i)⁻¹))) := by
    rw [phaseEffectiveTensor_def, matToUEquiv_effectiveTensor]
    exact hEffUnit
  have hUnitMat : IsUnit (phaseEffectiveTensor P (fun i ↦ (z i)⁻¹)) :=
    (matToUEquiv_isUnit_iff _).mpr hUnitOp
  refine ⟨hzinv, hUnitMat, ?_⟩
  apply (matToUEquiv ℂ 2).injective
  have h1 :
      matToUEquiv ℂ 2 (phaseEffectiveTensor P z) =
        effectiveOp (periodicHodgeTriple ℂ 2) ((periodicPhaseCollection ℂ P).phaseOp z) := by
    rw [phaseEffectiveTensor_def, matToUEquiv_effectiveTensor]
  have h2 :
      matToUEquiv ℂ 2 (phaseEffectiveTensor P (fun i ↦ (z i)⁻¹)) =
        effectiveOp (periodicHodgeTriple ℂ 2)
          ((periodicPhaseCollection ℂ P).phaseOp fun i ↦ (z i)⁻¹) := by
    rw [phaseEffectiveTensor_def, matToUEquiv_effectiveTensor]
  have hL :
      matToUEquiv ℂ 2 (phaseEffectiveTensor P z) =
        matToUEquiv ℂ 2 (rot90Matrix ℂ) ∘L
          Ring.inverse (matToUEquiv ℂ 2 (phaseEffectiveTensor P (fun i ↦ (z i)⁻¹))) ∘L
          Ring.inverse (matToUEquiv ℂ 2 (rot90Matrix ℂ)) :=
    calc matToUEquiv ℂ 2 (phaseEffectiveTensor P z)
        = effectiveOp (periodicHodgeTriple ℂ 2) ((periodicPhaseCollection ℂ P).phaseOp z) := h1
      _ = (rot90Op ℂ).restrict rot90Op_maps_U ∘L
            Ring.inverse (effectiveOp (periodicHodgeTriple ℂ 2)
              ((periodicPhaseCollection ℂ P).phaseOp fun i ↦ (z i)⁻¹)) ∘L
            Ring.inverse ((rot90Op ℂ).restrict rot90Op_maps_U) := hEffEq
      _ = matToUEquiv ℂ 2 (rot90Matrix ℂ) ∘L
            Ring.inverse (matToUEquiv ℂ 2 (phaseEffectiveTensor P (fun i ↦ (z i)⁻¹))) ∘L
            Ring.inverse (matToUEquiv ℂ 2 (rot90Matrix ℂ)) :=
          congrArg₂ (fun A B ↦ A ∘L Ring.inverse B ∘L Ring.inverse A)
            matToUEquiv_rot90Matrix_eq_restrict h2.symm
  exact hL.trans
    (matToUEquiv_mul_inv_mul_inv (rot90Matrix ℂ)
      (phaseEffectiveTensor P (fun i ↦ (z i)⁻¹))).symm

end PeriodicDuality2D

/-! ### 3. Classical Wiener Bounds and Monotonicity for Effective Conductivity Tensor -/

section PeriodicWienerBounds

variable {𝕜 ι : Type*} {d : ℕ} [RCLike 𝕜] [Fintype ι]

omit [Fintype ι] in
private theorem matToUEquiv_smul_one (c : 𝕜) :
    matToUEquiv 𝕜 d (c • (1 : Matrix (Fin d) (Fin d) 𝕜)) =
      c • (1 : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U) :=
  ((matToUEquiv 𝕜 d).map_smul c (1 : Matrix (Fin d) (Fin d) 𝕜)).trans
    (congrArg (c • ·) (matToUEquiv_one (𝕜 := 𝕜) (d := d)))

omit [Fintype ι] in
private theorem ringInverse_smul_one_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {c : 𝕜} (hc : c ≠ 0) :
    Ring.inverse (c • (1 : E →L[𝕜] E)) = c⁻¹ • (1 : E →L[𝕜] E) := by
  have hmul : (c • (1 : E →L[𝕜] E)) * (c⁻¹ • 1) = 1 := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_mul, one_smul]
  have hmul' : (c⁻¹ • (1 : E →L[𝕜] E)) * (c • 1) = 1 := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_mul, one_smul]
  have hunit : IsUnit (c • (1 : E →L[𝕜] E)) := isUnit_iff_exists.mpr ⟨c⁻¹ • 1, hmul, hmul'⟩
  have heq : Ring.inverse (c • (1 : E →L[𝕜] E)) * (c • (1 : E →L[𝕜] E)) = 1 :=
    Ring.inverse_mul_cancel _ hunit
  calc Ring.inverse (c • (1 : E →L[𝕜] E))
      = Ring.inverse (c • (1 : E →L[𝕜] E)) * 1 := (mul_one _).symm
    _ = Ring.inverse (c • (1 : E →L[𝕜] E)) * ((c • (1 : E →L[𝕜] E)) * (c⁻¹ • 1)) := by
          rw [hmul]
    _ = (Ring.inverse (c • (1 : E →L[𝕜] E)) * (c • (1 : E →L[𝕜] E))) * (c⁻¹ • 1) := by
          rw [mul_assoc]
    _ = c⁻¹ • (1 : E →L[𝕜] E) := by rw [heq, one_mul]

private theorem transport_wiener_triple {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {T₁ T₂ : OrthogonalTriple 𝕜 H} (hT : T₁ = T₂)
    (P : ι → (H →L[𝕜] H)) (Lz : H →L[𝕜] H) (c₁ c₂ : ι → 𝕜)
    (hlower : Ring.inverse (∑ i, c₁ i • T₁.block00 (P i)) ≤ effectiveOp T₁ Lz)
    (hupper : effectiveOp T₁ Lz ≤ ∑ i, c₂ i • T₁.block00 (P i)) :
    Ring.inverse (∑ i, c₁ i • T₂.block00 (P i)) ≤ effectiveOp T₂ Lz ∧
    effectiveOp T₂ Lz ≤ ∑ i, c₂ i • T₂.block00 (P i) := by
  subst hT
  exact ⟨hlower, hupper⟩

omit [Fintype ι] in
private theorem transport_mono_triple {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {T₁ T₂ : OrthogonalTriple 𝕜 H} (hT : T₁ = T₂) {Lz Lw : H →L[𝕜] H}
    (hle : effectiveOp T₁ Lz ≤ effectiveOp T₁ Lw) :
    effectiveOp T₂ Lz ≤ effectiveOp T₂ Lw := by
  subst hT
  exact hle

/-- **Wiener Bounds and Monotonicity for the Effective Conductivity Tensor**
(`L745–766`, `WienerBdsOpVer`):
(i) For positive phase conductivities `zᵢ > 0`,
`(∑ i, zᵢ⁻¹ fᵢ)⁻¹ I ≤ σ_*(z) ≤ (∑ i, zᵢ fᵢ) I`;
(ii) If `0 < zᵢ ≤ wᵢ` for all `i`, then `σ_*(z) ≤ σ_*(w)`. -/
theorem cor_periodicWienerBounds (P : PeriodicPhasePartition ι d) :
    (∀ z : ι → ℝ, (∀ i, 0 < z i) →
      (((∑ i, (z i)⁻¹ * P.volumeFraction i)⁻¹ : ℝ) : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜) ≤
        phaseEffectiveTensor (𝕜 := 𝕜) P (fun i ↦ (z i : 𝕜)) ∧
      phaseEffectiveTensor (𝕜 := 𝕜) P (fun i ↦ (z i : 𝕜)) ≤
        ((∑ i, z i * P.volumeFraction i : ℝ) : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜)) ∧
    (∀ z w : ι → ℝ, (∀ i, 0 < z i) → (∀ i, z i ≤ w i) →
      phaseEffectiveTensor (𝕜 := 𝕜) P (fun i ↦ (z i : 𝕜)) ≤
        phaseEffectiveTensor (𝕜 := 𝕜) P (fun i ↦ (w i : 𝕜))) := by
  obtain ⟨hW, hM⟩ := cor_abstWienerBounds (periodicPhaseCollection 𝕜 P)
  refine ⟨fun z hz ↦ ?_, fun z w hz hzw ↦ ?_⟩
  · obtain ⟨_, hlowerC, hupperC⟩ := hW z hz
    simp_rw [ZSubspaceCollection.phaseCompression_def,
      periodicPhaseCollection_phaseProj] at hlowerC hupperC
    obtain ⟨hlower, hupper⟩ := transport_wiener_triple
      (periodicPhaseCollection_triple (𝕜 := 𝕜) P) (phaseMulOp 𝕜 P) _ _ _ hlowerC hupperC
    have : Nonempty ι := P.nonempty_index
    have hharm_pos : 0 < ∑ i, (z i)⁻¹ * P.volumeFraction i :=
      Finset.sum_pos (fun i _ ↦ mul_pos (inv_pos.mpr (hz i)) (P.volumeFraction_pos i))
        Finset.univ_nonempty
    have hsum_arith :
        (∑ i, (z i : 𝕜) • (periodicHodgeTriple 𝕜 d).block00 (phaseMulOp 𝕜 P i)) =
          matToUEquiv 𝕜 d (((∑ i, z i * P.volumeFraction i : ℝ) : 𝕜) •
            (1 : Matrix (Fin d) (Fin d) 𝕜)) := by
      have h1 :
          (∑ i, (z i : 𝕜) • (periodicHodgeTriple 𝕜 d).block00 (phaseMulOp 𝕜 P i)) =
            ∑ i, ((z i : 𝕜) * (P.volumeFraction i : 𝕜)) •
              (1 : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [block00_phaseMulOp, smul_smul]
      have h2 :
          (∑ i, ((z i : 𝕜) * (P.volumeFraction i : 𝕜))) •
              (1 : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U) =
            ((∑ i, z i * P.volumeFraction i : ℝ) : 𝕜) •
              (1 : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U) :=
        congrArg (· • (1 : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U))
          (by rw [RCLike.ofReal_sum]
              exact Finset.sum_congr rfl fun i _ ↦ (RCLike.ofReal_mul ..).symm)
      exact h1.trans ((Finset.sum_smul.symm.trans h2).trans (matToUEquiv_smul_one _).symm)
    have hsum_harm :
        (∑ i, ((z i)⁻¹ : 𝕜) • (periodicHodgeTriple 𝕜 d).block00 (phaseMulOp 𝕜 P i)) =
          ((∑ i, (z i)⁻¹ * P.volumeFraction i : ℝ) : 𝕜) •
            (1 : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U) := by
      have h1 :
          (∑ i, ((z i)⁻¹ : 𝕜) • (periodicHodgeTriple 𝕜 d).block00 (phaseMulOp 𝕜 P i)) =
            ∑ i, (((z i)⁻¹ : 𝕜) * (P.volumeFraction i : 𝕜)) •
              (1 : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [block00_phaseMulOp, smul_smul]
      have h2 :
          (∑ i, (((z i)⁻¹ : 𝕜) * (P.volumeFraction i : 𝕜))) •
              (1 : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U) =
            ((∑ i, (z i)⁻¹ * P.volumeFraction i : ℝ) : 𝕜) •
              (1 : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U) :=
        congrArg (· • (1 : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U))
          (by rw [RCLike.ofReal_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by
                rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul])
      exact h1.trans (Finset.sum_smul.symm.trans h2)
    have hinv_eq :
        Ring.inverse (∑ i, ((z i)⁻¹ : 𝕜) •
            (periodicHodgeTriple 𝕜 d).block00 (phaseMulOp 𝕜 P i)) =
          matToUEquiv 𝕜 d ((((∑ i, (z i)⁻¹ * P.volumeFraction i)⁻¹ : ℝ) : 𝕜) •
            (1 : Matrix (Fin d) (Fin d) 𝕜)) :=
      calc Ring.inverse (∑ i, ((z i)⁻¹ : 𝕜) •
              (periodicHodgeTriple 𝕜 d).block00 (phaseMulOp 𝕜 P i))
          = Ring.inverse (((∑ i, (z i)⁻¹ * P.volumeFraction i : ℝ) : 𝕜) •
              (1 : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U)) :=
            congrArg Ring.inverse hsum_harm
        _ = (((∑ i, (z i)⁻¹ * P.volumeFraction i : ℝ) : 𝕜))⁻¹ •
              (1 : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U) :=
            ringInverse_smul_one_clm (RCLike.ofReal_ne_zero.mpr hharm_pos.ne')
        _ = ((((∑ i, (z i)⁻¹ * P.volumeFraction i)⁻¹ : ℝ) : 𝕜)) •
              (1 : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U) :=
            congrArg (· • (1 : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U))
              (RCLike.ofReal_inv _).symm
        _ = matToUEquiv 𝕜 d ((((∑ i, (z i)⁻¹ * P.volumeFraction i)⁻¹ : ℝ) : 𝕜) •
              (1 : Matrix (Fin d) (Fin d) 𝕜)) := (matToUEquiv_smul_one _).symm
    have h_eff :
        effectiveOp (periodicHodgeTriple 𝕜 d)
            ((periodicPhaseCollection 𝕜 P).phaseOp fun i ↦ (z i : 𝕜)) =
          matToUEquiv 𝕜 d (phaseEffectiveTensor (𝕜 := 𝕜) P (fun i ↦ (z i : 𝕜))) := by
      rw [phaseEffectiveTensor_def, matToUEquiv_effectiveTensor]
    have hlower' :
        matToUEquiv 𝕜 d ((((∑ i, (z i)⁻¹ * P.volumeFraction i)⁻¹ : ℝ) : 𝕜) •
          (1 : Matrix (Fin d) (Fin d) 𝕜)) ≤
        matToUEquiv 𝕜 d (phaseEffectiveTensor (𝕜 := 𝕜) P (fun i ↦ (z i : 𝕜))) :=
      hinv_eq.symm.trans_le (hlower.trans_eq h_eff)
    have hupper' :
        matToUEquiv 𝕜 d (phaseEffectiveTensor (𝕜 := 𝕜) P (fun i ↦ (z i : 𝕜))) ≤
        matToUEquiv 𝕜 d (((∑ i, z i * P.volumeFraction i : ℝ) : 𝕜) •
          (1 : Matrix (Fin d) (Fin d) 𝕜)) :=
      h_eff.symm.trans_le (hupper.trans_eq hsum_arith)
    exact ⟨(matToUEquiv_le_iff _ _).mpr hlower', (matToUEquiv_le_iff _ _).mpr hupper'⟩
  · have h_eff_z :
        effectiveOp (periodicHodgeTriple 𝕜 d)
            ((periodicPhaseCollection 𝕜 P).phaseOp fun i ↦ (z i : 𝕜)) =
          matToUEquiv 𝕜 d (phaseEffectiveTensor (𝕜 := 𝕜) P (fun i ↦ (z i : 𝕜))) := by
      rw [phaseEffectiveTensor_def, matToUEquiv_effectiveTensor]
    have h_eff_w :
        effectiveOp (periodicHodgeTriple 𝕜 d)
            ((periodicPhaseCollection 𝕜 P).phaseOp fun i ↦ (w i : 𝕜)) =
          matToUEquiv 𝕜 d (phaseEffectiveTensor (𝕜 := 𝕜) P (fun i ↦ (w i : 𝕜))) := by
      rw [phaseEffectiveTensor_def, matToUEquiv_effectiveTensor]
    have hle :
        matToUEquiv 𝕜 d (phaseEffectiveTensor (𝕜 := 𝕜) P (fun i ↦ (z i : 𝕜))) ≤
        matToUEquiv 𝕜 d (phaseEffectiveTensor (𝕜 := 𝕜) P (fun i ↦ (w i : 𝕜))) :=
      h_eff_z.symm.trans_le
        ((transport_mono_triple (periodicPhaseCollection_triple (𝕜 := 𝕜) P)
          (hM z w hz hzw)).trans_eq h_eff_w)
    exact (matToUEquiv_le_iff _ _).mpr hle

end PeriodicWienerBounds

/-! ### 4. Concrete 2-Phase Periodic Witness -/

section ConcreteWitness

/-- Non-vacuity witness: a genuine 2-phase measurable partition of `𝕋^2` into complementary
positive-measure regions `{x | cos(2π x₀) ≥ 0}` and `{x | cos(2π x₀) < 0}`, jointly inhabiting
`PeriodicPhasePartition`, `cor_periodicKellerDykhneMendelsonDuality`, and
`cor_periodicWienerBounds`. -/
theorem exists_periodicTwoPhase_witness :
    ∃ P : PeriodicPhasePartition (Fin 2) 2,
      0 < P.volumeFraction 0 ∧ 0 < P.volumeFraction 1 ∧
      P.volumeFraction 0 + P.volumeFraction 1 = 1 ∧
      (((((2 : ℝ)⁻¹ * P.volumeFraction 0 + (5 : ℝ)⁻¹ * P.volumeFraction 1)⁻¹ : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ phaseEffectiveTensor P ![2, 5] ∧
        phaseEffectiveTensor P ![2, 5] ≤
          (((2 : ℝ) * P.volumeFraction 0 + (5 : ℝ) * P.volumeFraction 1 : ℝ) : ℂ) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      phaseEffectiveTensor P ![2, 5] =
        rot90Matrix ℂ * (phaseEffectiveTensor P ![2⁻¹, 5⁻¹])⁻¹ * (rot90Matrix ℂ)⁻¹ := by
  let k : Fin 2 → ℤ := Pi.single 0 1
  let f : UnitAddTorus (Fin 2) → ℝ := cosTestFn k
  have hf_cont : Continuous f := (isSmoothRealTorus_cosTestFn k).continuous
  let Ω : Fin 2 → Set (UnitAddTorus (Fin 2)) := ![{x | 0 ≤ f x}, {x | f x < 0}]
  have hΩ0 : Ω 0 = {x | 0 ≤ f x} := rfl
  have hΩ1 : Ω 1 = {x | f x < 0} := rfl
  have hmeas : ∀ i, MeasurableSet (Ω i) := fun i ↦ by
    fin_cases i
    · rw [show Ω ⟨0, by decide⟩ = {x | 0 ≤ f x} from hΩ0]
      exact (isClosed_le continuous_const hf_cont).measurableSet
    · rw [show Ω ⟨1, by decide⟩ = {x | f x < 0} from hΩ1]
      exact (isOpen_lt hf_cont continuous_const).measurableSet
  have hdisj : Pairwise fun i j ↦ Disjoint (Ω i) (Ω j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [show Ω ⟨0, by decide⟩ = {x | 0 ≤ f x} from hΩ0,
        show Ω ⟨1, by decide⟩ = {x | f x < 0} from hΩ1]
      exact Set.disjoint_left.mpr fun x hx0 hx1 ↦ not_lt_of_ge (Set.mem_ofPred_eq.mp hx0) hx1
    · rw [show Ω ⟨0, by decide⟩ = {x | 0 ≤ f x} from hΩ0,
        show Ω ⟨1, by decide⟩ = {x | f x < 0} from hΩ1]
      exact Set.disjoint_left.mpr fun x hx1 hx0 ↦ not_lt_of_ge (Set.mem_ofPred_eq.mp hx0) hx1
    · exact absurd rfl hij
  have hunion : (⋃ i, Ω i) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : 0 ≤ f x
    · exact ⟨0, hx⟩
    · exact ⟨1, lt_of_not_ge hx⟩
  have hpos0 : 0 < (volume : Measure (UnitAddTorus (Fin 2))) (Ω 0) := by
    rw [hΩ0]
    have hsub : {x | 0 < f x} ⊆ {x | 0 ≤ f x} := fun x hx ↦
      Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hx))
    have hopen : IsOpen {x | 0 < f x} := isOpen_lt continuous_const hf_cont
    have hne : ({x | 0 < f x} : Set (UnitAddTorus (Fin 2))).Nonempty := by
      refine ⟨0, ?_⟩
      simp only [Set.mem_ofPred_eq, f, cosTestFn_apply, mFourier]
      simp
    exact lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono hsub)
  have hpos1 : 0 < (volume : Measure (UnitAddTorus (Fin 2))) (Ω 1) := by
    rw [hΩ1]
    have hopen : IsOpen {x | f x < 0} := isOpen_lt hf_cont continuous_const
    have hne : ({x | f x < 0} : Set (UnitAddTorus (Fin 2))).Nonempty := by
      let xhalf : UnitAddTorus (Fin 2) := fun i ↦
        if i = 0 then ((2⁻¹ : ℝ) : AddCircle (1 : ℝ)) else 0
      refine ⟨xhalf, ?_⟩
      simp only [Set.mem_ofPred_eq, f, cosTestFn_apply]
      have harg : mFourier (-k) xhalf = -1 := by
        simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, k, xhalf,
          Pi.neg_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), neg_zero]
        have h0 : fourier (-1 : ℤ) ((2⁻¹ : ℝ) : AddCircle (1 : ℝ)) = -1 := by
          rw [fourier_coe_apply]
          have h1 : (2 : ℂ) * ↑Real.pi * Complex.I * (-1 : ℤ) * (2⁻¹ : ℝ) / (1 : ℝ) =
              -(↑Real.pi * Complex.I) := by push_cast; ring
          rw [h1, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        have h1 : fourier (0 : ℤ) (0 : AddCircle (1 : ℝ)) = 1 := by simp
        simp [h0, h1]
      rw [harg]; norm_num
    exact hopen.measure_pos volume hne
  let P : PeriodicPhasePartition (Fin 2) 2 :=
    { region := Ω, measurable_region := hmeas, pairwise_disjoint := hdisj,
      iUnion_eq_univ := hunion, measure_pos := fun i ↦ by fin_cases i; exacts [hpos0, hpos1] }
  have hsum : P.volumeFraction 0 + P.volumeFraction 1 = 1 := by
    simpa [Fin.sum_univ_two] using P.sum_volumeFraction
  let zR : Fin 2 → ℝ := ![2, 5]
  have hzR : ∀ i, 0 < zR i := fun i ↦ by fin_cases i <;> norm_num [zR]
  have hW := (cor_periodicWienerBounds (𝕜 := ℂ) P).1 zR hzR
  have hzC : (fun i : Fin 2 ↦ (RCLike.ofReal (zR i) : ℂ)) = ![2, 5] := by
    ext i; fin_cases i <;> simp [zR]
  have hzD : (![2, 5] : Fin 2 → ℂ) ∈ rotatedPolyplaneDomain (Fin 2) := by
    rw [← hzC]; exact pos_real_mem_rotatedPolyplaneDomain hzR
  have hD := (cor_periodicKellerDykhneMendelsonDuality P).2 hzD
  have hzinv : (fun i : Fin 2 ↦ ((![2, 5] : Fin 2 → ℂ) i)⁻¹) = ![2⁻¹, 5⁻¹] := by
    ext i; fin_cases i <;> simp
  rw [hzC] at hW
  rw [hzinv] at hD
  refine ⟨P, P.volumeFraction_pos 0, P.volumeFraction_pos 1, hsum, ?_, hD.2.2⟩
  simpa [Fin.sum_univ_two, zR] using hW

end ConcreteWitness

end Papers.arxiv_2512_09860

end
