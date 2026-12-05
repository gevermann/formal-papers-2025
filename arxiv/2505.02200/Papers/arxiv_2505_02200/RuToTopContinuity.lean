module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, "Automatic boundedness of
   some operators between ordered and topological vector spaces", arXiv:2505.02200,
   https://arxiv.org/abs/2505.02200. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import Papers.arxiv_2505_02200.OperatorClasses

/-!
# Order-to-Topology Boundedness and Relative-Uniform-to-Topology Continuity

Formalization of Theorems 2 and 2a and their corollaries from Emelyanov (`arXiv:2505.02200`):

- **Theorem 2 (`theorem 2`)**: every collectively order-to-topology bounded set of operators from
  an ordered vector space `X` to a topological vector space `Y` is collectively `ru`-to-topology
  continuous (`L_{oτb}(X, Y) ⊆ L_{rτc}(X, Y)`), and equality holds whenever `X_+` is generating.
- **Corollary 1 to Theorem 2 (`cor 1 to theorem 2`)**: single-operator equivalence
  `ℒ_{oτb}(X, Y) = ℒ_{rτc}(X, Y)` when `X_+` is generating.
- **Theorem 2a (`theorem 2a`)**: every collectively order-to-topology continuous set of operators
  from an Archimedean ordered vector space `X` with a generating cone to a topological vector
  space `Y` is collectively order-to-topology bounded (`L_{oτc}(X, Y) ⊆ L_{oτb}(X, Y)`).
- **Corollary 1 to Theorem 2a (`cor 1 to theorem 2a`)**: single-operator specialization
  `ℒ_{oτc}(X, Y) ⊆ ℒ_{oτb}(X, Y)`.

## Main declarations

- `isCollRuToTopContinuous_of_isCollOrderToTopBounded`,
  `isCollOrderToTopBounded_of_isCollRuToTopContinuous`,
  `isCollOrderToTopBounded_iff_isCollRuToTopContinuous`
- `isRuToTopContinuous_of_isOrderToTopBounded`,
  `isOrderToTopBounded_iff_isRuToTopContinuous`
- `isCollOrderToTopBounded_of_isCollOrderToTopContinuous`,
  `isOrderToTopBounded_of_isOrderToTopContinuous`

## Source correspondence

- Theorem 2 (`\label{theorem 2}`, `autho-cont-in-OBS-arXiv-11-03-2026.tex`, lines 191–216).
- Corollary 1 to Theorem 2 (`\label{cor 1 to theorem 2}`, lines 218–221).
- Theorem 2a (`\label{theorem 2a}`, lines 226–237).
- Corollary 1 to Theorem 2a (`\label{cor 1 to theorem 2a}`, lines 239–241).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_02200

open Bornology Filter Pointwise Set Topology

/-! ### Theorem 2 and Corollary 1 to Theorem 2 -/

section Theorem2

universe u v

variable {X : Type u} {Y : Type v}
  [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [ContinuousSMul ℝ Y]

/-- Every collectively order-to-topology bounded set `𝒯` of operators from an OVS `X` to a TVS `Y`
is collectively `ru`-to-topology continuous (`L_{oτb}(X, Y) ⊆ L_{rτc}(X, Y)`). -/
theorem isCollRuToTopContinuous_of_isCollOrderToTopBounded {𝒯 : Set (X →ₗ[ℝ] Y)}
    (h𝒯 : IsCollOrderToTopBounded 𝒯) : IsCollRuToTopContinuous 𝒯 := by
  refine isCollRuToTopContinuous_iff.mpr fun {A} _ _ _ x hx ↦ ?_
  refine collTopTendsto_iff.mpr fun U hU ↦ ?_
  obtain ⟨u, hu, α, _, hbound⟩ := ruTendsto_iff.mp hx
  obtain ⟨V, ⟨hV₀, hVbal⟩, hVU⟩ := (nhds_basis_balanced ℝ Y).mem_iff.mp hU
  have hbdd : IsVonNBounded ℝ (⋃ T ∈ 𝒯, T '' Icc (-u) u) :=
    isCollOrderToTopBounded_iff.mp h𝒯 (neg_nonpos.mpr hu |>.trans hu)
  obtain ⟨r, hr⟩ := absorbs_iff_norm.mp (hbdd hV₀)
  obtain ⟨N, hN⟩ := exists_nat_gt (max r 0)
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hNge : r ≤ ‖(N : ℝ) + 1‖ := by
    rw [Real.norm_eq_abs, abs_of_pos hNpos]
    linarith [le_max_left r 0]
  have hsub : (⋃ T ∈ 𝒯, T '' Icc (-u) u) ⊆ ((N : ℝ) + 1) • V := hr ((N : ℝ) + 1) hNge
  refine ⟨α N, fun i hi T ↦ hVU ?_⟩
  have hxi := hbound N i hi
  rw [sub_zero] at hxi
  have hmem_icc : ((N : ℝ) + 1) • x i ∈ Icc (-u) u := by
    constructor
    · have h1 := smul_le_smul_of_nonneg_left hxi.1 hNpos.le
      rw [smul_neg, smul_smul, mul_one_div_cancel hNpos.ne', one_smul] at h1
      exact h1
    · have h2 := smul_le_smul_of_nonneg_left hxi.2 hNpos.le
      rw [smul_smul, mul_one_div_cancel hNpos.ne', one_smul] at h2
      exact h2
  have hTmem : T.1 (((N : ℝ) + 1) • x i) ∈ ((N : ℝ) + 1) • V :=
    hsub (mem_iUnion₂.mpr ⟨T.1, T.2, ((N : ℝ) + 1) • x i, hmem_icc, rfl⟩)
  obtain ⟨v, hvV, hveq⟩ := mem_smul_set.mp hTmem
  rw [map_smul] at hveq
  have hv_eq : T.1 (x i) = v := smul_right_injective Y hNpos.ne' hveq.symm
  rwa [hv_eq]

/-- If `X` has a generating cone, every collectively `ru`-to-topology continuous set `𝒯` is
collectively order-to-topology bounded (`L_{rτc}(X, Y) ⊆ L_{oτb}(X, Y)`). -/
theorem isCollOrderToTopBounded_of_isCollRuToTopContinuous (hgen : IsGeneratingCone X)
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollRuToTopContinuous 𝒯) : IsCollOrderToTopBounded 𝒯 := by
  refine isCollOrderToTopBounded_iff.mpr fun a b hab ↦ ?_
  obtain ⟨a₁, a₂, ha₁, ha₂, rfl⟩ := hgen a
  obtain ⟨b₁, b₂, hb₁, hb₂, rfl⟩ := hgen b
  let u : X := a₁ + a₂ + b₁ + b₂
  have hu : 0 ≤ u := add_nonneg (add_nonneg (add_nonneg ha₁ ha₂) hb₁) hb₂
  have hIcc_sub : Icc (a₁ - a₂) (b₁ - b₂) ⊆ Icc (-u) u := fun z hz ↦ by
    constructor
    · have h1 : -u ≤ -a₂ := neg_le_neg (by
        calc a₂ ≤ a₁ + a₂ := le_add_of_nonneg_left ha₁
          _ ≤ a₁ + a₂ + b₁ := le_add_of_nonneg_right hb₁
          _ ≤ a₁ + a₂ + b₁ + b₂ := le_add_of_nonneg_right hb₂)
      have h2 : -a₂ ≤ a₁ - a₂ := by rw [sub_eq_add_neg]; exact le_add_of_nonneg_left ha₁
      exact h1.trans (h2.trans hz.1)
    · have h1 : b₁ - b₂ ≤ b₁ := sub_le_self b₁ hb₂
      have h2 : b₁ ≤ u := by
        calc b₁ ≤ a₁ + a₂ + b₁ := le_add_of_nonneg_left (add_nonneg ha₁ ha₂)
          _ ≤ a₁ + a₂ + b₁ + b₂ := le_add_of_nonneg_right hb₂
      exact hz.2.trans (h1.trans h2)
  refine isVonNBounded_of_smul_tendsto_zero (ε := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
    (l := atTop) (Eventually.of_forall fun n ↦ by positivity) fun y hy ↦ ?_
  choose T hT x hx hyx using fun n ↦ mem_iUnion₂.mp (hy n)
  let w : ℕ → X := fun n ↦ (1 / ((n : ℝ) + 1)) • x n
  have hw_ru : RuTendsto w 0 := by
    refine ruTendsto_iff.mpr ⟨u, hu, id, monotone_id, fun n i hi ↦ ?_⟩
    have hxi : x i ∈ Icc (-u) u := hIcc_sub (hx i)
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hipos : (0 : ℝ) < (1 : ℝ) / ((i : ℝ) + 1) := by positivity
    have hcast : (n : ℝ) + 1 ≤ (i : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hi 1
    have hinv : (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le hnpos hcast
    have hstep : (1 / ((i : ℝ) + 1)) • u ≤ (1 / ((n : ℝ) + 1)) • u :=
      smul_le_smul_of_nonneg_right hinv hu
    rw [sub_zero]
    constructor
    · have hlow := smul_le_smul_of_nonneg_left hxi.1 hipos.le
      rw [smul_neg] at hlow
      exact (neg_le_neg hstep).trans hlow
    · exact (smul_le_smul_of_nonneg_left hxi.2 hipos.le).trans hstep
  have htend := collTopTendsto_iff.mp (h𝒯.collTopTendsto hw_ru)
  rw [tendsto_nhds]
  intro U hUopen hU0
  obtain ⟨N, hN⟩ := htend U (hUopen.mem_nhds hU0)
  refine mem_atTop_sets.mpr ⟨N, fun n hn ↦ ?_⟩
  have hmem := hN n hn ⟨T n, hT n⟩
  have heq : ((1 : ℝ) / ((n : ℝ) + 1)) • y n = T n (w n) := by
    rw [← hyx n, map_smul]
  change ((1 : ℝ) / ((n : ℝ) + 1)) • y n ∈ U
  rwa [heq]

/-- If `X` is an OVS with a generating cone and `Y` is a TVS, then
`L_{oτb}(X, Y) ↔ L_{rτc}(X, Y)`. -/
theorem isCollOrderToTopBounded_iff_isCollRuToTopContinuous (hgen : IsGeneratingCone X)
    (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollOrderToTopBounded 𝒯 ↔ IsCollRuToTopContinuous 𝒯 :=
  ⟨isCollRuToTopContinuous_of_isCollOrderToTopBounded,
    isCollOrderToTopBounded_of_isCollRuToTopContinuous hgen⟩

/-- Every order-to-topology bounded operator from an OVS `X` to a TVS `Y` is `ru`-to-topology
continuous. -/
theorem isRuToTopContinuous_of_isOrderToTopBounded {T : X →ₗ[ℝ] Y}
    (hT : IsOrderToTopBounded T) : IsRuToTopContinuous T :=
  (isCollRuToTopContinuous_singleton_iff T).mp
    (isCollRuToTopContinuous_of_isCollOrderToTopBounded
      ((isCollOrderToTopBounded_singleton_iff T).mpr hT))

/-- When `X_+` is generating, `ℒ_{oτb}(X, Y) ↔ ℒ_{rτc}(X, Y)`. -/
theorem isOrderToTopBounded_iff_isRuToTopContinuous (hgen : IsGeneratingCone X)
    (T : X →ₗ[ℝ] Y) :
    IsOrderToTopBounded T ↔ IsRuToTopContinuous T := by
  rw [← isCollOrderToTopBounded_singleton_iff, ← isCollRuToTopContinuous_singleton_iff]
  exact isCollOrderToTopBounded_iff_isCollRuToTopContinuous hgen {T}

/-! ### Order-to-Topology Continuity Implies Order-to-Topology Boundedness -/

/-- If `X` is an Archimedean OVS with a generating cone and `Y` is a TVS, then
`L_{oτc}(X, Y) ⊆ L_{oτb}(X, Y)`. -/
theorem isCollOrderToTopBounded_of_isCollOrderToTopContinuous
    (harch : IsArchimedeanOVS X) (hgen : IsGeneratingCone X)
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollOrderToTopContinuous 𝒯) :
    IsCollOrderToTopBounded 𝒯 := by
  refine isCollOrderToTopBounded_of_isCollRuToTopContinuous hgen ?_
  refine isCollRuToTopContinuous_iff.mpr fun {A} _ _ _ x hx ↦ ?_
  exact isCollOrderToTopContinuous_iff.mp h𝒯 x (harch.orderTendsto_of_ruTendsto hx)

/-- Every order-to-topology continuous operator from an Archimedean OVS with a generating cone
to a TVS is order-to-topology bounded. -/
theorem isOrderToTopBounded_of_isOrderToTopContinuous
    (harch : IsArchimedeanOVS X) (hgen : IsGeneratingCone X)
    {T : X →ₗ[ℝ] Y} (hT : IsOrderToTopContinuous T) :
    IsOrderToTopBounded T :=
  (isCollOrderToTopBounded_singleton_iff T).mp
    (isCollOrderToTopBounded_of_isCollOrderToTopContinuous harch hgen
      ((isCollOrderToTopContinuous_singleton_iff T).mpr hT))

end Theorem2

end Papers.arxiv_2505_02200
