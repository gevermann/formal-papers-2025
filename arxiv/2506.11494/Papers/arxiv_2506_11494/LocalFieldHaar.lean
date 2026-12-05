module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf and Humberto Rafeiro,
   "Integral Operators on Generalized Weighted Central Morrey Spaces over Local Fields",
   arXiv:2506.11494 (v1), https://arxiv.org/abs/2506.11494. Original paper copyright (c) 2025 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LocalField.TateIntegral

/-!
# Nonarchimedean Local-Field Valuation Geometry, Shell Integration, and Power Weights

Over a nonarchimedean local field $K$ with finite residue field $\kappa_K$ of prime-power
cardinality $q = \lvert \kappa_K \rvert > 1$, the normalized absolute value
$\lvert \cdot \rvert_K$ (`TauCeti.normalizedAbsoluteValue`) takes values in $q^{\mathbb{Z}} \cup
\{0\}$, satisfies the ultrametric triangle inequality with equality on distinct magnitudes, and is
continuous with respect to the topology of $K$.

With respect to the normalized regular additive Haar measure $\mu_K$ (`TauCeti.localAddHaar`)
giving unit mass to $B^0 = \mathcal{O}_K$, the fractional valuation balls $B^k$
(`TauCeti.valuationBall`) and valuation spheres $S^k = B^k \setminus B^{k+1}$
(`TauCeti.valuationSphere`) form compact clopen measurable families decomposing $K \setminus \{0\}$
and punctured balls into pairwise disjoint shells of real volumes $q^{-k}$ and
$q^{-k}(1 - q^{-1})$. Summing over valuation shells yields Lebesgue and Bochner shell-integration
identities, while left multiplication by $y \in K \setminus \{0\}$ scales Haar integrals by
$\lvert y \rvert_K$.

For a real exponent $\alpha$, the power weight $\omega_\alpha(x) = \lvert x \rvert_K^\alpha$
(`Papers.arxiv_2506_11494.powerWeight`) induces the $\sigma$-finite weighted measure
`Papers.arxiv_2506_11494.powerWeightMeasure`, is locally integrable whenever $\alpha > -1$ (in
particular for all $\alpha > 0$), and satisfies the closed-form ball evaluation
$$\omega_\alpha(B^k) = \int_{B^k} \lvert y \rvert_K^\alpha\,d\mu_K(y)
  = \frac{(q - 1)\,q^{\alpha - k(\alpha + 1)}}{q^{\alpha + 1} - 1}.$$

## Main declarations

* `Papers.arxiv_2506_11494.one_lt_residueCard`,
  `Papers.arxiv_2506_11494.zero_lt_residueCard_real`,
  `Papers.arxiv_2506_11494.one_lt_residueCard_real`,
  `Papers.arxiv_2506_11494.isPrimePow_residueCard`,
  `Papers.arxiv_2506_11494.residueCard_eq_inv_localAddHaar_valuationBall_one`:
  residue-field cardinality bounds, prime-power structure $q = p^c$, and volume formula
  $q = \lvert B^1 \rvert^{-1}$.
* `Papers.arxiv_2506_11494.exists_zpow_normalizedAbsoluteValue_of_ne_zero`,
  `Papers.arxiv_2506_11494.normalizedAbsoluteValue_add_le_max`,
  `Papers.arxiv_2506_11494.normalizedAbsoluteValue_add_eq_max_of_ne`,
  `Papers.arxiv_2506_11494.continuous_coe_normalizedAbsoluteValue`,
  `Papers.arxiv_2506_11494.measurable_coe_normalizedAbsoluteValue`: value group, ultrametric
  inequalities, continuity, and measurability of $\lvert \cdot \rvert_K : K \to \mathbb{R}$.
* `Papers.arxiv_2506_11494.mem_valuationBall_iff_coe_normalizedAbsoluteValue_le`,
  `Papers.arxiv_2506_11494.mem_valuationSphere_iff_coe_normalizedAbsoluteValue_eq`,
  `Papers.arxiv_2506_11494.isOpen_valuationBall`,
  `Papers.arxiv_2506_11494.isCompact_valuationBall`,
  `Papers.arxiv_2506_11494.isClosed_valuationBall`,
  `Papers.arxiv_2506_11494.measurableSet_valuationBall`,
  `Papers.arxiv_2506_11494.valuationBall_antitone`,
  `Papers.arxiv_2506_11494.valuationBall_inter_valuationBall`,
  `Papers.arxiv_2506_11494.iUnion_valuationBall_eq_univ`,
  `Papers.arxiv_2506_11494.iUnion_valuationBall_neg_nat_eq_univ`,
  `Papers.arxiv_2506_11494.exists_subset_valuationBall_of_isCompact`,
  `Papers.arxiv_2506_11494.isOpen_valuationSphere`,
  `Papers.arxiv_2506_11494.isCompact_valuationSphere`,
  `Papers.arxiv_2506_11494.isClosed_valuationSphere`,
  `Papers.arxiv_2506_11494.measurableSet_valuationSphere`,
  `Papers.arxiv_2506_11494.pairwiseDisjoint_valuationSphere`,
  `Papers.arxiv_2506_11494.iUnion_valuationSphere_eq_compl_zero`,
  `Papers.arxiv_2506_11494.valuationBall_diff_zero_eq_iUnion_valuationSphere`,
  `Papers.arxiv_2506_11494.compl_valuationBall_zero_eq_iUnion_valuationSphere_neg`,
  `Papers.arxiv_2506_11494.preimage_mul_valuationBall`,
  `Papers.arxiv_2506_11494.preimage_mul_valuationSphere`,
  `Papers.arxiv_2506_11494.localAddHaar_real_valuationBall_zero`,
  `Papers.arxiv_2506_11494.localAddHaar_real_valuationBall`,
  `Papers.arxiv_2506_11494.localAddHaar_real_valuationSphere`: topology, set decompositions,
  multiplicative preimages, and real Haar volumes of valuation balls and spheres.
* `Papers.arxiv_2506_11494.setLIntegral_compl_zero_localAddHaar`,
  `Papers.arxiv_2506_11494.setIntegral_compl_zero_localAddHaar`,
  `Papers.arxiv_2506_11494.lintegral_localAddHaar_eq_tsum_valuationSphere`,
  `Papers.arxiv_2506_11494.setLIntegral_valuationBall_eq_tsum_valuationSphere`,
  `Papers.arxiv_2506_11494.hasSum_setIntegral_valuationSphere`,
  `Papers.arxiv_2506_11494.integral_localAddHaar_eq_tsum_valuationSphere`,
  `Papers.arxiv_2506_11494.localAddHaar_map_mulLeft`,
  `Papers.arxiv_2506_11494.quasiMeasurePreserving_mulLeft_localAddHaar`,
  `Papers.arxiv_2506_11494.lintegral_localAddHaar_eq_mul_lintegral_mulLeft`,
  `Papers.arxiv_2506_11494.integral_localAddHaar_eq_smul_integral_mulLeft`,
  `Papers.arxiv_2506_11494.integral_localAddHaar_eq_mul_integral_mulLeft`: shell integration and
  multiplicative Haar change of variables.
* `Papers.arxiv_2506_11494.weightMeasureReal`, `Papers.arxiv_2506_11494.powerWeight`,
  `Papers.arxiv_2506_11494.powerWeightMeasure`,
  `Papers.arxiv_2506_11494.sigmaFinite_powerWeightMeasure`,
  `Papers.arxiv_2506_11494.ae_powerWeightMeasure_iff`,
  `Papers.arxiv_2506_11494.integrableOn_valuationBall_powerWeight`,
  `Papers.arxiv_2506_11494.locallyIntegrable_powerWeight`,
  `Papers.arxiv_2506_11494.setLIntegral_valuationBall_powerWeight`,
  `Papers.arxiv_2506_11494.setIntegral_valuationBall_powerWeight`,
  `Papers.arxiv_2506_11494.weightMeasureReal_valuationBall_powerWeight`,
  `Papers.arxiv_2506_11494.div_localAddHaar_valuationBall_powerWeight`: weight set functional
  $\omega(A)$, power weight $\omega_\alpha(x) = \lvert x \rvert_K^\alpha$, weighted measure, local
  integrability, and exact ball power-weight evaluation.

## Source correspondence

* `Central_Morrey_spaces_with_power_weights.tex`
  (`arXiv:2506.11494v1`):
  - Section 2 (`\label{sec:2}`, `\label{Change1}`): residue prime power $q = p^c$, ultrametric
    properties of $\lvert \cdot \rvert_K$, balls $B^k$, spheres $S^k$, normalized Haar volumes
    $\lvert B^k \rvert = q^{-k}$ and $\lvert S^k \rvert = q^{-k}(1 - q^{-1})$, shell series
    decomposition over $S^\gamma$, and multiplicative change of variables.
  - Section 3 (`\label{sec:3}`, `\label{power1}`): weight of a set $\omega(A)$, power weight
    $\omega_\alpha(x) = \lvert x \rvert_K^\alpha$, and closed-form evaluation of
    $\omega_\alpha(B^k)$ and $\omega_\alpha(B^k) / \lvert B^k \rvert$.
-/

public section

open Filter Function MeasureTheory Set Topology ValuativeRel
open scoped ENNReal NNRat NNReal Pointwise WithZero

namespace Papers.arxiv_2506_11494

open scoped Papers.arxiv_2506_11494

/-! ### 1. Residue Cardinality and Prime-Power Structure -/

section ResidueCardinality

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The residue field $\kappa_K$ of a nonarchimedean local field $K$ has cardinality strictly
greater than $1$. -/
theorem one_lt_residueCard : 1 < Nat.card 𝓀[K] :=
  Finite.one_lt_card

/-- As a real number, the residue cardinality $q = \lvert \kappa_K \rvert$ is strictly positive. -/
theorem zero_lt_residueCard_real : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) :=
  Nat.cast_pos.mpr Nat.card_pos

/-- As a real number, the residue cardinality $q = \lvert \kappa_K \rvert$ is strictly greater than
$1$. -/
theorem one_lt_residueCard_real : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
  exact_mod_cast one_lt_residueCard (K := K)

/-- The cardinality $q = \lvert \kappa_K \rvert$ of the residue field of a nonarchimedean local
field is a prime power $p^c$. -/
theorem isPrimePow_residueCard : IsPrimePow (Nat.card 𝓀[K]) := by
  let f : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  rw [@Nat.card_eq_fintype_card 𝓀[K] f]
  exact @FiniteField.isPrimePow_card 𝓀[K] _ f

end ResidueCardinality

/-! ### 2. Normalized Absolute Value Properties -/

section NormalizedAbsoluteValue

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Every nonzero element $x \in K \setminus \{0\}$ has real normalized absolute value equal to an
integer power $q^k$ of the residue cardinality $q = \lvert \kappa_K \rvert$. -/
theorem exists_zpow_normalizedAbsoluteValue_of_ne_zero {x : K} (hx : x ≠ 0) :
    ∃ k : ℤ, (TauCeti.normalizedAbsoluteValue K x : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ k := by
  refine ⟨-(TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd, ?_⟩
  rw [TauCeti.normalizedAbsoluteValue_apply_ne_zero x hx, NNRat.cast_zpow, NNRat.cast_natCast]

/-- Ultrametric triangle inequality for the real-valued normalized absolute value on $K$:
$\lvert x + y \rvert_K \le \max(\lvert x \rvert_K, \lvert y \rvert_K)$. -/
theorem normalizedAbsoluteValue_add_le_max (x y : K) :
    (TauCeti.normalizedAbsoluteValue K (x + y) : ℝ) ≤
      max (TauCeti.normalizedAbsoluteValue K x : ℝ) (TauCeti.normalizedAbsoluteValue K y : ℝ) := by
  exact_mod_cast TauCeti.isNonarchimedean_normalizedAbsoluteValue x y

/-- Ultrametric equality on distinct magnitudes: whenever $\lvert x \rvert_K \ne \lvert y \rvert_K$,
$\lvert x + y \rvert_K = \max(\lvert x \rvert_K, \lvert y \rvert_K)$. -/
theorem normalizedAbsoluteValue_add_eq_max_of_ne {x y : K}
    (hne : (TauCeti.normalizedAbsoluteValue K x : ℝ) ≠ (TauCeti.normalizedAbsoluteValue K y : ℝ)) :
    (TauCeti.normalizedAbsoluteValue K (x + y) : ℝ) =
      max (TauCeti.normalizedAbsoluteValue K x : ℝ) (TauCeti.normalizedAbsoluteValue K y : ℝ) := by
  have hswap : ∀ {a b : K},
      (TauCeti.normalizedAbsoluteValue K b : ℝ) < (TauCeti.normalizedAbsoluteValue K a : ℝ) →
      (TauCeti.normalizedAbsoluteValue K (a + b) : ℝ) =
        max (TauCeti.normalizedAbsoluteValue K a : ℝ)
          (TauCeti.normalizedAbsoluteValue K b : ℝ) := by
    intro a b hlt
    rw [max_eq_left hlt.le]
    refine le_antisymm ?_ ?_
    · exact (normalizedAbsoluteValue_add_le_max a b).trans_eq (max_eq_left hlt.le)
    · have hsub : (TauCeti.normalizedAbsoluteValue K a : ℝ) ≤
          max (TauCeti.normalizedAbsoluteValue K (a + b) : ℝ)
            (TauCeti.normalizedAbsoluteValue K b : ℝ) := by
        have h1 := normalizedAbsoluteValue_add_le_max (a + b) (-b)
        simpa [add_neg_cancel_right] using h1
      rcases le_max_iff.mp hsub with hab | hba
      · exact hab
      · exact absurd hba (not_le_of_gt hlt)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [add_comm, max_comm]
    exact hswap hlt
  · exact hswap hgt

/-- The real-valued normalized absolute value $x \mapsto \lvert x \rvert_K$ is continuous on $K$. -/
@[scoped fun_prop]
theorem continuous_coe_normalizedAbsoluteValue :
    Continuous (fun x : K ↦ (TauCeti.normalizedAbsoluteValue K x : ℝ)) := by
  let _ := TauCeti.normalizedNormedField K
  have hcont : @Continuous K ℝ (TauCeti.normalizedNormedFieldTopology K) _
      (fun x : K ↦ (TauCeti.normalizedAbsoluteValue K x : ℝ)) := continuous_norm
  rwa [TauCeti.normalizedNormedField_topology_eq K] at hcont

/-- On any opens-measurable space structure over $K$, the real-valued normalized absolute value
$x \mapsto \lvert x \rvert_K$ is measurable. -/
@[scoped fun_prop]
theorem measurable_coe_normalizedAbsoluteValue [MeasurableSpace K] [OpensMeasurableSpace K] :
    Measurable (fun x : K ↦ (TauCeti.normalizedAbsoluteValue K x : ℝ)) :=
  continuous_coe_normalizedAbsoluteValue.measurable

end NormalizedAbsoluteValue

/-! ### 3. Valuation Balls and Spheres: Topology, Set Decompositions, and Real Haar Volumes -/

section BallsAndSpheres

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private lemma normalizedValuationWithZero_eq_exp_of_ne_zero {x : K} (hx : x ≠ 0) :
    TauCeti.normalizedValuationWithZero K x =
      WithZero.exp (TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd := by
  have h := TauCeti.normalizedValuationWithZero_coe (Units.mk0 x hx)
  rw [Units.val_mk0] at h
  rw [h, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]

/-- Real absolute-value characterization of fractional valuation balls:
$x \in B^k \iff \lvert x \rvert_K \le q^{-k}$. -/
theorem mem_valuationBall_iff_coe_normalizedAbsoluteValue_le {k : ℤ} {x : K} :
    x ∈ TauCeti.valuationBall K k ↔
      (TauCeti.normalizedAbsoluteValue K x : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) ^ (-k) := by
  rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, ← NNRat.cast_le (K := ℝ),
    NNRat.cast_zpow, NNRat.cast_natCast]

/-- Real absolute-value characterization of valuation spheres:
$x \in S^k \iff \lvert x \rvert_K = q^{-k}$. -/
theorem mem_valuationSphere_iff_coe_normalizedAbsoluteValue_eq {k : ℤ} {x : K} :
    x ∈ TauCeti.valuationSphere K k ↔
      (TauCeti.normalizedAbsoluteValue K x : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ (-k) := by
  rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq, ← NNRat.cast_inj (α := ℝ),
    NNRat.cast_zpow, NNRat.cast_natCast]

/-- Every fractional valuation ball $B^k$ is open in $K$. -/
theorem isOpen_valuationBall (k : ℤ) : IsOpen (TauCeti.valuationBall K k) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [TauCeti.valuationBall_eq_smul_integer hϖ k]
  exact Valuation.isOpen_integer.smul₀ (ϖ ^ k : Kˣ).ne_zero

/-- Every fractional valuation ball $B^k$ is compact in $K$. -/
theorem isCompact_valuationBall (k : ℤ) : IsCompact (TauCeti.valuationBall K k) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [TauCeti.valuationBall_eq_smul_integer hϖ k]
  exact (IsNonarchimedeanLocalField.isCompact_closedBall K 1).image (continuous_const_smul _)

/-- Every fractional valuation ball $B^k$ is closed in $K$. -/
theorem isClosed_valuationBall (k : ℤ) : IsClosed (TauCeti.valuationBall K k) :=
  (isCompact_valuationBall k).isClosed

/-- Every fractional valuation ball $B^k$ is measurable when open sets are measurable. -/
@[scoped measurability]
theorem measurableSet_valuationBall [MeasurableSpace K] [OpensMeasurableSpace K] (k : ℤ) :
    MeasurableSet (TauCeti.valuationBall K k) :=
  (isOpen_valuationBall k).measurableSet

/-- Fractional valuation balls are antitone in the depth parameter: $m \le n \implies B^n \subseteq
B^m$. -/
theorem valuationBall_antitone : Antitone (TauCeti.valuationBall K) := by
  intro m n hmn x hx
  rw [TauCeti.mem_valuationBall_iff] at hx ⊢
  exact hx.imp_right (WithZero.exp_le_exp.mpr hmn).trans

/-- The intersection of two concentric valuation balls $B^\eta$ and $B^k$ is $B^{\max(\eta, k)}$. -/
@[scoped simp, scoped grind =]
theorem valuationBall_inter_valuationBall (η k : ℤ) :
    TauCeti.valuationBall K η ∩ TauCeti.valuationBall K k = TauCeti.valuationBall K (max η k) := by
  rcases le_total η k with hle | hle
  · rw [max_eq_right hle, inter_eq_right.mpr (valuationBall_antitone hle)]
  · rw [max_eq_left hle, inter_eq_left.mpr (valuationBall_antitone hle)]

/-- Increasing valuation balls $B^{-n}$ ($n \in \mathbb{N}$) exhaust all of $K$. -/
theorem iUnion_valuationBall_neg_nat_eq_univ :
    (⋃ n : ℕ, TauCeti.valuationBall K (-(n : ℤ))) = Set.univ := by
  refine eq_univ_of_forall fun x ↦ mem_iUnion.mpr ?_
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, TauCeti.zero_mem_valuationBall _⟩
  · set v := (TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd
    refine ⟨(-v).toNat, TauCeti.mem_valuationBall_iff.mpr (Or.inr ?_)⟩
    rw [normalizedValuationWithZero_eq_exp_of_ne_zero hx, WithZero.exp_le_exp]
    omega

/-- The union of all fractional valuation balls $B^k$ ($k \in \mathbb{Z}$) is $K$. -/
theorem iUnion_valuationBall_eq_univ : (⋃ k : ℤ, TauCeti.valuationBall K k) = Set.univ := by
  refine eq_univ_iff_forall.mpr fun x ↦ ?_
  have hx : x ∈ ⋃ n : ℕ, TauCeti.valuationBall K (-(n : ℤ)) := by
    rw [iUnion_valuationBall_neg_nat_eq_univ]
    trivial
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨-(n : ℤ), hn⟩

/-- Every compact subset $s \subseteq K$ is contained in $B^k$ for some $k \in \mathbb{Z}$. -/
theorem exists_subset_valuationBall_of_isCompact {s : Set K} (hs : IsCompact s) :
    ∃ k : ℤ, s ⊆ TauCeti.valuationBall K k :=
  hs.elim_directed_cover (TauCeti.valuationBall K) isOpen_valuationBall
    (iUnion_valuationBall_eq_univ (K := K) ▸ subset_univ s) valuationBall_antitone.directed_le

/-- Every valuation sphere $S^k$ is contained in the valuation ball $B^k$. -/
theorem valuationSphere_subset_valuationBall (k : ℤ) :
    TauCeti.valuationSphere K k ⊆ TauCeti.valuationBall K k := by
  rw [TauCeti.valuationSphere_eq_sdiff]
  exact sdiff_subset

/-- Every element of a valuation sphere $S^k$ is nonzero. -/
theorem ne_zero_of_mem_valuationSphere {k : ℤ} {x : K} (hx : x ∈ TauCeti.valuationSphere K k) :
    x ≠ 0 := by
  rintro rfl
  exact TauCeti.zero_notMem_valuationSphere k hx

/-- Every nonzero element $x \in K \setminus \{0\}$ belongs to a valuation sphere $S^k$. -/
theorem exists_mem_valuationSphere_of_ne_zero {x : K} (hx : x ≠ 0) :
    ∃ k : ℤ, x ∈ TauCeti.valuationSphere K k :=
  ⟨(TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd,
    TauCeti.mem_valuationSphere_iff.mpr (normalizedValuationWithZero_eq_exp_of_ne_zero hx)⟩

/-- Every valuation sphere $S^k$ is open in $K$. -/
theorem isOpen_valuationSphere (k : ℤ) : IsOpen (TauCeti.valuationSphere K k) := by
  rw [TauCeti.valuationSphere_eq_sdiff]
  exact (isOpen_valuationBall k).sdiff (isClosed_valuationBall (k + 1))

/-- Every valuation sphere $S^k$ is closed in $K$. -/
theorem isClosed_valuationSphere (k : ℤ) : IsClosed (TauCeti.valuationSphere K k) := by
  rw [TauCeti.valuationSphere_eq_sdiff]
  exact (isClosed_valuationBall k).sdiff (isOpen_valuationBall (k + 1))

/-- Every valuation sphere $S^k$ is compact in $K$. -/
theorem isCompact_valuationSphere (k : ℤ) : IsCompact (TauCeti.valuationSphere K k) :=
  (isCompact_valuationBall k).of_isClosed_subset (isClosed_valuationSphere k)
    (valuationSphere_subset_valuationBall k)

/-- Every valuation sphere $S^k$ is measurable when open sets are measurable. -/
@[scoped measurability]
theorem measurableSet_valuationSphere [MeasurableSpace K] [OpensMeasurableSpace K] (k : ℤ) :
    MeasurableSet (TauCeti.valuationSphere K k) :=
  (isOpen_valuationSphere k).measurableSet

/-- Valuation spheres $S^k$ ($k \in \mathbb{Z}$) are pairwise disjoint. -/
theorem pairwiseDisjoint_valuationSphere :
    Pairwise (Disjoint on TauCeti.valuationSphere K) := by
  intro m n hmn
  refine disjoint_left.mpr fun x hm hn ↦ hmn ?_
  rw [TauCeti.mem_valuationSphere_iff] at hm hn
  exact WithZero.exp_injective (hm.symm.trans hn)

/-- The valuation spheres $S^\gamma$ ($\gamma \in \mathbb{Z}$) partition $K \setminus \{0\}$. -/
theorem iUnion_valuationSphere_eq_compl_zero :
    (⋃ γ : ℤ, TauCeti.valuationSphere K γ) = ({0}ᶜ : Set K) := by
  ext x
  simp only [mem_iUnion, mem_compl_iff, mem_singleton_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ ne_zero_of_mem_valuationSphere hx, exists_mem_valuationSphere_of_ne_zero⟩

/-- Decomposition of a punctured valuation ball into valuation spheres:
$B^k \setminus \{0\} = \bigcup_{n \in \mathbb{N}} S^{k + n}$. -/
theorem valuationBall_diff_zero_eq_iUnion_valuationSphere (k : ℤ) :
    TauCeti.valuationBall K k \ {0} = ⋃ n : ℕ, TauCeti.valuationSphere K (k + (n : ℤ)) := by
  ext x
  simp only [Set.mem_sdiff, mem_singleton_iff, mem_iUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨hx_ball, hx0⟩
    rw [TauCeti.mem_valuationBall_iff, or_iff_right hx0,
      normalizedValuationWithZero_eq_exp_of_ne_zero hx0, WithZero.exp_le_exp] at hx_ball
    set v := (TauCeti.normalizedValuation K (Units.mk0 x hx0)).toAdd
    refine ⟨(v - k).toNat, TauCeti.mem_valuationSphere_iff.mpr ?_⟩
    rw [normalizedValuationWithZero_eq_exp_of_ne_zero hx0, WithZero.exp_inj]
    omega
  · rintro ⟨n, hn⟩
    have hx0 : x ≠ 0 := ne_zero_of_mem_valuationSphere hn
    refine ⟨TauCeti.mem_valuationBall_iff.mpr (Or.inr ?_), hx0⟩
    rw [TauCeti.mem_valuationSphere_iff.mp hn, WithZero.exp_le_exp]
    omega

/-- Decomposition of the exterior of the unit valuation ball $B^0$:
$(B^0)^c = \bigcup_{n \in \mathbb{N}} S^{-(n + 1)}$. -/
theorem compl_valuationBall_zero_eq_iUnion_valuationSphere_neg :
    (TauCeti.valuationBall K 0)ᶜ = ⋃ n : ℕ, TauCeti.valuationSphere K (-((n + 1 : ℕ) : ℤ)) := by
  ext x
  simp only [mem_compl_iff, mem_iUnion]
  refine ⟨?_, ?_⟩
  · intro hx_not
    have hx0 : x ≠ 0 := fun h0 ↦ hx_not (h0 ▸ TauCeti.zero_mem_valuationBall 0)
    rw [TauCeti.mem_valuationBall_iff, or_iff_right hx0,
      normalizedValuationWithZero_eq_exp_of_ne_zero hx0, WithZero.exp_le_exp, not_le] at hx_not
    set v := (TauCeti.normalizedValuation K (Units.mk0 x hx0)).toAdd
    refine ⟨(-v - 1).toNat, TauCeti.mem_valuationSphere_iff.mpr ?_⟩
    rw [normalizedValuationWithZero_eq_exp_of_ne_zero hx0, WithZero.exp_inj]
    omega
  · rintro ⟨n, hn⟩ hx_ball
    have hx0 : x ≠ 0 := ne_zero_of_mem_valuationSphere hn
    rw [TauCeti.mem_valuationBall_iff, or_iff_right hx0, TauCeti.mem_valuationSphere_iff.mp hn,
      WithZero.exp_le_exp] at hx_ball
    omega

/-- For $\tau \in S^l$ and $k \in \mathbb{Z}$, the preimage of $B^{k + l}$ under left multiplication
by $\tau$ is $B^k$. -/
theorem preimage_mul_valuationBall {τ : K} {l : ℤ} (hτ : τ ∈ TauCeti.valuationSphere K l)
    (k : ℤ) :
    (fun y ↦ τ * y) ⁻¹' TauCeti.valuationBall K (k + l) = TauCeti.valuationBall K k := by
  have hτ0 : τ ≠ 0 := ne_zero_of_mem_valuationSphere hτ
  have hτ_val : TauCeti.normalizedValuationWithZero K τ = WithZero.exp l :=
    TauCeti.mem_valuationSphere_iff.mp hτ
  ext y
  simp only [mem_preimage]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  · rw [TauCeti.mem_valuationBall_iff, TauCeti.mem_valuationBall_iff,
      or_iff_right (mul_ne_zero hτ0 hy0), or_iff_right hy0, map_mul, hτ_val,
      normalizedValuationWithZero_eq_exp_of_ne_zero hy0, ← WithZero.exp_add,
      WithZero.exp_le_exp, WithZero.exp_le_exp]
    omega

/-- For $\tau \in S^l$ and $k \in \mathbb{Z}$, the preimage of $S^{k + l}$ under left multiplication
by $\tau$ is $S^k$. -/
theorem preimage_mul_valuationSphere {τ : K} {l : ℤ} (hτ : τ ∈ TauCeti.valuationSphere K l)
    (k : ℤ) :
    (fun y ↦ τ * y) ⁻¹' TauCeti.valuationSphere K (k + l) = TauCeti.valuationSphere K k := by
  have hτ_val : TauCeti.normalizedValuationWithZero K τ = WithZero.exp l :=
    TauCeti.mem_valuationSphere_iff.mp hτ
  ext y
  simp only [mem_preimage]
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [mul_zero]
    simp only [TauCeti.zero_notMem_valuationSphere]
  · rw [TauCeti.mem_valuationSphere_iff, TauCeti.mem_valuationSphere_iff, map_mul, hτ_val,
      normalizedValuationWithZero_eq_exp_of_ne_zero hy0, ← WithZero.exp_add,
      WithZero.exp_inj, WithZero.exp_inj]
    omega

end BallsAndSpheres

section RealHaarVolumes

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

private lemma toReal_natCast_zpow (n : ℕ) (m : ℤ) :
    ((n : ℝ≥0∞) ^ m).toReal = (n : ℝ) ^ m := by
  rcases m with k | k
  · simp [ENNReal.toReal_pow]
  · simp [zpow_negSucc, ENNReal.toReal_inv, ENNReal.toReal_pow]

/-- Real normalized Haar volume of a fractional valuation ball:
$\mu_K(B^k) = q^{-k}$ for every $k \in \mathbb{Z}$. -/
@[scoped simp, scoped grind =]
theorem localAddHaar_real_valuationBall (k : ℤ) :
    (TauCeti.localAddHaar K).real (TauCeti.valuationBall K k) =
      (Nat.card 𝓀[K] : ℝ) ^ (-k) := by
  rw [Measure.real, TauCeti.localAddHaar_valuationBall, toReal_natCast_zpow]

/-- Normalization of the real additive Haar measure on the unit valuation ball:
$\mu_K(B^0) = 1$. -/
theorem localAddHaar_real_valuationBall_zero :
    (TauCeti.localAddHaar K).real (TauCeti.valuationBall K 0) = 1 := by
  rw [localAddHaar_real_valuationBall, neg_zero, zpow_zero]

/-- Strictly positive real Haar volume of every fractional valuation ball $B^k$. -/
theorem localAddHaar_real_valuationBall_pos (k : ℤ) :
    0 < (TauCeti.localAddHaar K).real (TauCeti.valuationBall K k) := by
  rw [localAddHaar_real_valuationBall]
  exact zpow_pos zero_lt_residueCard_real (-k)

/-- The residue cardinality satisfies $q = \mu_K(B^1)^{-1}$. -/
theorem residueCard_eq_inv_localAddHaar_valuationBall_one :
    (Nat.card 𝓀[K] : ℝ) = ((TauCeti.localAddHaar K).real (TauCeti.valuationBall K 1))⁻¹ := by
  rw [localAddHaar_real_valuationBall, zpow_neg_one, inv_inv]

/-- Real normalized Haar volume of a valuation sphere:
$\mu_K(S^k) = q^{-k}(1 - q^{-1})$ for every $k \in \mathbb{Z}$. -/
@[scoped simp, scoped grind =]
theorem localAddHaar_real_valuationSphere (k : ℤ) :
    (TauCeti.localAddHaar K).real (TauCeti.valuationSphere K k) =
      (Nat.card 𝓀[K] : ℝ) ^ (-k) * (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) := by
  have hinv_le : (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.card_pos)
  rw [Measure.real, TauCeti.localAddHaar_valuationSphere, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le hinv_le ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, toReal_natCast_zpow, mul_comm]

/-- Strictly positive real Haar volume of every valuation sphere $S^k$. -/
theorem localAddHaar_real_valuationSphere_pos (k : ℤ) :
    0 < (TauCeti.localAddHaar K).real (TauCeti.valuationSphere K k) := by
  rw [localAddHaar_real_valuationSphere]
  refine mul_pos (zpow_pos zero_lt_residueCard_real (-k)) (sub_pos.mpr ?_)
  exact inv_lt_one_of_one_lt₀ one_lt_residueCard_real

end RealHaarVolumes

/-! ### 4. Shell Integration and Multiplicative Change of Variables -/

section ShellIntegrationAndScaling

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma coe_ennreal_normalizedAbsoluteValue_ne_zero {y : K} (hy : y ≠ 0) :
    (TauCeti.normalizedAbsoluteValue K y : ℝ≥0∞) ≠ 0 := by
  have hpos : (0 : ℚ≥0) < TauCeti.normalizedAbsoluteValue K y :=
    (TauCeti.normalizedAbsoluteValue K).pos hy
  change (((TauCeti.normalizedAbsoluteValue K y : ℚ≥0) : ℝ≥0) : ℝ≥0∞) ≠ 0
  exact ENNReal.coe_ne_zero.mpr (by exact_mod_cast hpos.ne')

private lemma coe_ennreal_normalizedAbsoluteValue_inv {y : K} (hy : y ≠ 0) :
    (TauCeti.normalizedAbsoluteValue K y⁻¹ : ℝ≥0∞) =
      (TauCeti.normalizedAbsoluteValue K y : ℝ≥0∞)⁻¹ := by
  have hpos : (0 : ℝ≥0) < (TauCeti.normalizedAbsoluteValue K y : ℝ≥0) := by
    exact_mod_cast (TauCeti.normalizedAbsoluteValue K).pos hy
  change (((TauCeti.normalizedAbsoluteValue K y⁻¹ : ℚ≥0) : ℝ≥0) : ℝ≥0∞) =
    (((TauCeti.normalizedAbsoluteValue K y : ℚ≥0) : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [map_inv₀, NNRat.cast_inv, ENNReal.coe_inv hpos.ne']

section BorelHaar

variable [MeasurableSpace K] [BorelSpace K]

private lemma ae_ne_zero_localAddHaar : ∀ᵐ x ∂(TauCeti.localAddHaar K), x ≠ 0 := by
  rw [ae_iff, show {a : K | ¬ a ≠ 0} = {0} by ext; simp]
  exact TauCeti.addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField (TauCeti.localAddHaar K) 0

private lemma restrict_compl_zero_localAddHaar :
    (TauCeti.localAddHaar K).restrict ({0}ᶜ : Set K) = TauCeti.localAddHaar K :=
  Measure.restrict_eq_self_of_ae_mem ae_ne_zero_localAddHaar

private lemma restrict_diff_zero_localAddHaar (s : Set K) :
    (TauCeti.localAddHaar K).restrict (s \ {0}) = (TauCeti.localAddHaar K).restrict s := by
  apply Measure.restrict_congr_set
  filter_upwards [ae_ne_zero_localAddHaar] with x hx
  simp [hx]

/-- Removing $0$ does not change the lower Lebesgue integral with respect to `localAddHaar K`. -/
@[scoped simp, scoped grind =]
theorem setLIntegral_compl_zero_localAddHaar (g : K → ℝ≥0∞) :
    ∫⁻ x in ({0}ᶜ : Set K), g x ∂(TauCeti.localAddHaar K) =
      ∫⁻ x, g x ∂(TauCeti.localAddHaar K) := by
  rw [restrict_compl_zero_localAddHaar]

/-- Removing $0$ does not change the Bochner integral with respect to `localAddHaar K`. -/
@[scoped simp, scoped grind =]
theorem setIntegral_compl_zero_localAddHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : K → E) :
    ∫ x in ({0}ᶜ : Set K), f x ∂(TauCeti.localAddHaar K) =
      ∫ x, f x ∂(TauCeti.localAddHaar K) := by
  rw [restrict_compl_zero_localAddHaar]

/-- Lower Lebesgue shell-integration formula over all valuation spheres $S^\gamma$ ($\gamma \in
\mathbb{Z}$). -/
theorem lintegral_localAddHaar_eq_tsum_valuationSphere (g : K → ℝ≥0∞) :
    ∫⁻ x, g x ∂(TauCeti.localAddHaar K) =
      ∑' γ : ℤ, ∫⁻ x in TauCeti.valuationSphere K γ, g x ∂(TauCeti.localAddHaar K) := by
  rw [← setLIntegral_compl_zero_localAddHaar, ← iUnion_valuationSphere_eq_compl_zero,
    lintegral_iUnion measurableSet_valuationSphere pairwiseDisjoint_valuationSphere]

/-- Lower Lebesgue shell-integration formula on a fractional valuation ball $B^k$ over spheres
$S^{k + n}$ ($n \in \mathbb{N}$). -/
theorem setLIntegral_valuationBall_eq_tsum_valuationSphere (k : ℤ) (g : K → ℝ≥0∞) :
    ∫⁻ x in TauCeti.valuationBall K k, g x ∂(TauCeti.localAddHaar K) =
      ∑' n : ℕ, ∫⁻ x in TauCeti.valuationSphere K (k + (n : ℤ)), g x ∂(TauCeti.localAddHaar K) := by
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ TauCeti.valuationSphere K (k + (n : ℤ))) :=
    fun _ _ hmn ↦ pairwiseDisjoint_valuationSphere (by omega)
  rw [← restrict_diff_zero_localAddHaar, valuationBall_diff_zero_eq_iUnion_valuationSphere]
  exact lintegral_iUnion (s := fun n : ℕ ↦ TauCeti.valuationSphere K (k + (n : ℤ)))
    (fun n ↦ measurableSet_valuationSphere (k + (n : ℤ))) hdisj g

/-- For an integrable function $f : K \to E$, the Bochner integrals of $f$ over the valuation
spheres $S^\gamma$ ($\gamma \in \mathbb{Z}$) are unconditionally summable to $\int_K f\,d\mu_K$. -/
theorem hasSum_setIntegral_valuationSphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : K → E} (hf : Integrable f (TauCeti.localAddHaar K)) :
    HasSum (fun γ : ℤ ↦ ∫ x in TauCeti.valuationSphere K γ, f x ∂(TauCeti.localAddHaar K))
      (∫ x, f x ∂(TauCeti.localAddHaar K)) := by
  have hint : IntegrableOn f (⋃ γ : ℤ, TauCeti.valuationSphere K γ) (TauCeti.localAddHaar K) := by
    rw [iUnion_valuationSphere_eq_compl_zero]
    exact hf.integrableOn
  simpa only [iUnion_valuationSphere_eq_compl_zero, setIntegral_compl_zero_localAddHaar] using
    hasSum_integral_iUnion measurableSet_valuationSphere pairwiseDisjoint_valuationSphere hint

/-- Bochner shell-integration formula decomposing $\int_K f\,d\mu_K$ over valuation spheres
$S^\gamma$ ($\gamma \in \mathbb{Z}$) for integrable $f$. -/
theorem integral_localAddHaar_eq_tsum_valuationSphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : K → E} (hf : Integrable f (TauCeti.localAddHaar K)) :
    ∫ x, f x ∂(TauCeti.localAddHaar K) =
      ∑' γ : ℤ, ∫ x in TauCeti.valuationSphere K γ, f x ∂(TauCeti.localAddHaar K) :=
  (hasSum_setIntegral_valuationSphere hf).tsum_eq.symm

/-- Pushforward of `localAddHaar K` under left multiplication $x \mapsto y x$ ($y \ne 0$) scales
the measure by $\lvert y \rvert_K^{-1}$. -/
theorem localAddHaar_map_mulLeft {y : K} (hy : y ≠ 0) :
    (TauCeti.localAddHaar K).map (fun x ↦ y * x) =
      ((TauCeti.normalizedAbsoluteValue K y : ℝ≥0∞))⁻¹ • TauCeti.localAddHaar K := by
  ext E hE
  rw [Measure.map_apply (continuous_const_mul y).measurable hE, smul_apply, smul_eq_mul]
  have hpre : (fun x ↦ y * x) ⁻¹' E = y⁻¹ • E := by
    ext x
    simp only [mem_preimage, mem_smul_set, smul_eq_mul]
    exact ⟨fun hx ↦ ⟨y * x, hx, inv_mul_cancel_left₀ hy x⟩,
      by rintro ⟨z, hz, rfl⟩; rwa [mul_inv_cancel_left₀ hy]⟩
  rw [hpre, TauCeti.addHaar_smul_of_isNonarchimedeanLocalField (TauCeti.localAddHaar K) y⁻¹ E,
    coe_ennreal_normalizedAbsoluteValue_inv hy]

/-- Left multiplication $x \mapsto y x$ ($y \ne 0$) is quasi-measure-preserving for
`localAddHaar K`. -/
theorem quasiMeasurePreserving_mulLeft_localAddHaar {y : K} (hy : y ≠ 0) :
    QuasiMeasurePreserving (fun x : K ↦ y * x)
      (TauCeti.localAddHaar K) (TauCeti.localAddHaar K) :=
  ⟨(continuous_const_mul y).measurable.aemeasurable, by
    rw [localAddHaar_map_mulLeft hy]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩

/-- Multiplicative change-of-variables formula for lower Lebesgue integrals on $K$:
$\int_K^- g(x)\,d\mu_K(x) = \lvert y \rvert_K \int_K^- g(y x)\,d\mu_K(x)$ for $y \ne 0$. -/
theorem lintegral_localAddHaar_eq_mul_lintegral_mulLeft {y : K} (hy : y ≠ 0) (g : K → ℝ≥0∞) :
    ∫⁻ x, g x ∂(TauCeti.localAddHaar K) =
      (TauCeti.normalizedAbsoluteValue K y : ℝ≥0∞) *
        ∫⁻ x, g (y * x) ∂(TauCeti.localAddHaar K) := by
  let e : K ≃ᵐ K := (Homeomorph.mulLeft₀ y hy).toMeasurableEquiv
  have hmap : ∫⁻ x, g (y * x) ∂(TauCeti.localAddHaar K) =
      ∫⁻ x, g x ∂((TauCeti.localAddHaar K).map (fun x ↦ y * x)) :=
    (lintegral_map_equiv g e).symm
  rw [hmap, localAddHaar_map_mulLeft hy, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (coe_ennreal_normalizedAbsoluteValue_ne_zero hy) ENNReal.coe_ne_top,
    one_mul]

/-- Multiplicative change-of-variables formula for vector-valued Bochner integrals on $K$:
$\int_K f(x)\,d\mu_K(x) = \lvert y \rvert_K \cdot \int_K f(y x)\,d\mu_K(x)$ for $y \ne 0$. -/
theorem integral_localAddHaar_eq_smul_integral_mulLeft {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {y : K} (hy : y ≠ 0) (f : K → E) :
    ∫ x, f x ∂(TauCeti.localAddHaar K) =
      (TauCeti.normalizedAbsoluteValue K y : ℝ) •
        ∫ x, f (y * x) ∂(TauCeti.localAddHaar K) := by
  let e : K ≃ᵐ K := (Homeomorph.mulLeft₀ y hy).toMeasurableEquiv
  have hmap : ∫ x, f (y * x) ∂(TauCeti.localAddHaar K) =
      ∫ x, f x ∂((TauCeti.localAddHaar K).map (fun x ↦ y * x)) :=
    (integral_map_equiv e f).symm
  have htoReal : (((TauCeti.normalizedAbsoluteValue K y : ℝ≥0∞))⁻¹).toReal =
      (TauCeti.normalizedAbsoluteValue K y : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv]
    rfl
  have hne : (TauCeti.normalizedAbsoluteValue K y : ℝ) ≠ 0 := by
    exact_mod_cast ((TauCeti.normalizedAbsoluteValue K).pos hy).ne'
  rw [hmap, localAddHaar_map_mulLeft hy, integral_smul_measure, htoReal, smul_smul,
    mul_inv_cancel₀ hne, one_smul]

/-- Multiplicative change-of-variables formula for real-valued Bochner integrals on $K$:
$\int_K f(x)\,d\mu_K(x) = \lvert y \rvert_K \int_K f(y x)\,d\mu_K(x)$ for $y \ne 0$. -/
theorem integral_localAddHaar_eq_mul_integral_mulLeft {y : K} (hy : y ≠ 0) (f : K → ℝ) :
    ∫ x, f x ∂(TauCeti.localAddHaar K) =
      (TauCeti.normalizedAbsoluteValue K y : ℝ) *
        ∫ x, f (y * x) ∂(TauCeti.localAddHaar K) := by
  simpa only [smul_eq_mul] using integral_localAddHaar_eq_smul_integral_mulLeft hy f

/-- Set-level multiplicative change of variables on fractional valuation balls for lower Lebesgue
integrals: for $\tau \in S^l$, $\int_{B^k}^- g(\tau y)\,d\mu_K(y) =
\lvert \tau \rvert_K^{-1} \int_{B^{k + l}}^- g(y)\,d\mu_K(y)$. -/
theorem setLIntegral_valuationBall_mulLeft {τ : K} {l : ℤ}
    (hτ : τ ∈ TauCeti.valuationSphere K l) (k : ℤ) (g : K → ℝ≥0∞) :
    ∫⁻ y in TauCeti.valuationBall K k, g (τ * y) ∂(TauCeti.localAddHaar K) =
      ((TauCeti.normalizedAbsoluteValue K τ : ℝ≥0∞))⁻¹ *
        ∫⁻ y in TauCeti.valuationBall K (k + l), g y ∂(TauCeti.localAddHaar K) := by
  have hτ0 : τ ≠ 0 := ne_zero_of_mem_valuationSphere hτ
  have hemb : MeasurableEmbedding (fun y : K ↦ τ * y) :=
    (Homeomorph.mulLeft₀ τ hτ0).toMeasurableEquiv.measurableEmbedding
  rw [← preimage_mul_valuationBall hτ k, ← hemb.lintegral_map, ← hemb.restrict_map,
    localAddHaar_map_mulLeft hτ0, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

/-- Set-level multiplicative change of variables on fractional valuation balls for Bochner
integrals: for $\tau \in S^l$, $\int_{B^k} f(\tau y)\,d\mu_K(y) =
\lvert \tau \rvert_K^{-1} \cdot \int_{B^{k + l}} f(y)\,d\mu_K(y)$. -/
theorem setIntegral_valuationBall_mulLeft {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : K} {l : ℤ} (hτ : τ ∈ TauCeti.valuationSphere K l) (k : ℤ) (f : K → E) :
    ∫ y in TauCeti.valuationBall K k, f (τ * y) ∂(TauCeti.localAddHaar K) =
      (TauCeti.normalizedAbsoluteValue K τ : ℝ)⁻¹ •
        ∫ y in TauCeti.valuationBall K (k + l), f y ∂(TauCeti.localAddHaar K) := by
  have hτ0 : τ ≠ 0 := ne_zero_of_mem_valuationSphere hτ
  have hemb : MeasurableEmbedding (fun y : K ↦ τ * y) :=
    (Homeomorph.mulLeft₀ τ hτ0).toMeasurableEquiv.measurableEmbedding
  have htoReal : (((TauCeti.normalizedAbsoluteValue K τ : ℝ≥0∞))⁻¹).toReal =
      (TauCeti.normalizedAbsoluteValue K τ : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv]
    rfl
  rw [← preimage_mul_valuationBall hτ k, ← hemb.integral_map, ← hemb.restrict_map,
    localAddHaar_map_mulLeft hτ0, Measure.restrict_smul, integral_smul_measure, htoReal]

end BorelHaar

end ShellIntegrationAndScaling

/-! ### 5. Weights, Power Weights, and Ball Evaluation -/

section PowerWeights

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable (K) in
/-- The real weight $\omega(A) = \int_A \omega(x)\,d\mu_K(x)$ assigned to a subset $A \subseteq K$
by a weight function $\omega : K \to \mathbb{R}$ under the normalized additive Haar measure on $K$.
-/
@[expose] noncomputable def weightMeasureReal [MeasurableSpace K] [BorelSpace K]
    (ω : K → ℝ) (A : Set K) : ℝ :=
  ∫ x in A, ω x ∂(TauCeti.localAddHaar K)

/-- Defining formula for `weightMeasureReal`. -/
theorem weightMeasureReal_def [MeasurableSpace K] [BorelSpace K] (ω : K → ℝ) (A : Set K) :
    weightMeasureReal K ω A = ∫ x in A, ω x ∂(TauCeti.localAddHaar K) := rfl

@[simp, grind =]
theorem weightMeasureReal_empty [MeasurableSpace K] [BorelSpace K] (ω : K → ℝ) :
    weightMeasureReal K ω ∅ = 0 := by
  simp [weightMeasureReal_def]

variable (K) in
/-- The power weight $\omega_\alpha(x) = \lvert x \rvert_K^\alpha$ on a nonarchimedean local field
$K$ with real exponent $\alpha \in \mathbb{R}$. -/
@[expose] noncomputable def powerWeight (α : ℝ) (x : K) : ℝ :=
  (TauCeti.normalizedAbsoluteValue K x : ℝ) ^ α

/-- Defining formula for `powerWeight`. -/
theorem powerWeight_def (α : ℝ) (x : K) :
    powerWeight K α x = (TauCeti.normalizedAbsoluteValue K x : ℝ) ^ α := rfl

/-- For $\alpha > 0$, the power weight vanishes at $0$: $\omega_\alpha(0) = 0$. -/
@[simp, grind =]
theorem powerWeight_zero {α : ℝ} (hα : 0 < α) : powerWeight K α 0 = 0 := by
  rw [powerWeight_def, map_zero, NNRat.cast_zero, Real.zero_rpow hα.ne']

/-- At $1 \in K$, the power weight equals $1$ for every $\alpha \in \mathbb{R}$. -/
@[simp, grind =]
theorem powerWeight_one (α : ℝ) : powerWeight K α 1 = 1 := by
  rw [powerWeight_def, map_one, NNRat.cast_one, Real.one_rpow]

/-- Multiplicativity of the power weight: $\omega_\alpha(x y) = \omega_\alpha(x)\,\omega_\alpha(y)$.
-/
theorem powerWeight_mul (α : ℝ) (x y : K) :
    powerWeight K α (x * y) = powerWeight K α x * powerWeight K α y := by
  rw [powerWeight_def, powerWeight_def, powerWeight_def, map_mul, NNRat.cast_mul]
  exact Real.mul_rpow (by positivity) (by positivity)

/-- Nonnegativity of the power weight: $0 \le \omega_\alpha(x)$ for all $\alpha \in \mathbb{R}$ and
$x \in K$. -/
theorem powerWeight_nonneg (α : ℝ) (x : K) : 0 ≤ powerWeight K α x := by
  rw [powerWeight_def]
  positivity

/-- Strict positivity of the power weight away from $0$: $0 < \omega_\alpha(x)$ whenever $x \ne 0$.
-/
theorem powerWeight_pos_of_ne_zero (α : ℝ) {x : K} (hx : x ≠ 0) : 0 < powerWeight K α x := by
  rw [powerWeight_def]
  have hpos : (0 : ℝ) < (TauCeti.normalizedAbsoluteValue K x : ℝ) := by
    exact_mod_cast (TauCeti.normalizedAbsoluteValue K).pos hx
  exact Real.rpow_pos_of_pos hpos α

/-- For $\alpha > 0$, the power weight $\omega_\alpha : K \to \mathbb{R}$ is continuous on $K$. -/
theorem continuous_powerWeight {α : ℝ} (hα : 0 < α) : Continuous (powerWeight K α) := by
  unfold powerWeight
  exact continuous_coe_normalizedAbsoluteValue.rpow_const fun _ ↦ Or.inr hα.le

/-- For every $\alpha \in \mathbb{R}$, the power weight $\omega_\alpha : K \to \mathbb{R}$ is
measurable when open sets are measurable. -/
@[fun_prop]
theorem measurable_powerWeight [MeasurableSpace K] [OpensMeasurableSpace K] (α : ℝ) :
    Measurable (powerWeight K α) := by
  unfold powerWeight
  fun_prop

/-- Constant value of the power weight on a valuation sphere: for $x \in S^k$,
$\omega_\alpha(x) = q^{-k\alpha}$. -/
theorem powerWeight_eq_on_valuationSphere (α : ℝ) {k : ℤ} {x : K}
    (hx : x ∈ TauCeti.valuationSphere K k) :
    powerWeight K α x = (Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) * α) := by
  rw [powerWeight_def, mem_valuationSphere_iff_coe_normalizedAbsoluteValue_eq.mp hx,
    ← Real.rpow_intCast, Int.cast_neg, ← Real.rpow_mul zero_lt_residueCard_real.le]

section WeightedHaarAndEvaluation

variable [MeasurableSpace K] [BorelSpace K]

variable (K) in
/-- The power-weighted Borel measure $\omega_\alpha\,d\mu_K$ on a nonarchimedean local field $K$,
defined via `Measure.withDensity` with density $y \mapsto \mathrm{ofReal}(\omega_\alpha(y))$. -/
@[expose] noncomputable def powerWeightMeasure (α : ℝ) : Measure K :=
  (TauCeti.localAddHaar K).withDensity (fun y ↦ ENNReal.ofReal (powerWeight K α y))

/-- Defining formula for `powerWeightMeasure`. -/
theorem powerWeightMeasure_def (α : ℝ) :
    powerWeightMeasure K α =
      (TauCeti.localAddHaar K).withDensity (fun y ↦ ENNReal.ofReal (powerWeight K α y)) := rfl

/-- `powerWeightMeasure K α` is $\sigma$-finite for every $\alpha \in \mathbb{R}$. -/
instance instSigmaFinitePowerWeightMeasure (α : ℝ) : SigmaFinite (powerWeightMeasure K α) := by
  rw [powerWeightMeasure_def]
  infer_instance

/-- Mutual absolute continuity of `powerWeightMeasure K α` and `localAddHaar K` for $\alpha > 0$:
almost-everywhere validity coincides for both measures. -/
theorem ae_powerWeightMeasure_iff {P : K → Prop} {α : ℝ} (hα : 0 < α) :
    (∀ᵐ y ∂(powerWeightMeasure K α), P y) ↔ (∀ᵐ y ∂(TauCeti.localAddHaar K), P y) := by
  rw [powerWeightMeasure_def,
    ae_withDensity_iff (continuous_powerWeight hα).measurable.ennreal_ofReal]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hP _ ↦ hP⟩
  filter_upwards [h, ae_ne_zero_localAddHaar] with y hy hy0
  exact hy (ENNReal.ofReal_pos.mpr (powerWeight_pos_of_ne_zero α hy0)).ne'

private lemma powerWeight_ball_closed_form {q α : ℝ} (hq : 1 < q) (hα : -1 < α) (k : ℤ) :
    (1 - q⁻¹) * q ^ (-(k : ℝ) * (α + 1)) * (1 - q ^ (-(α + 1)))⁻¹ =
      (q - 1) * q ^ (α - (k : ℝ) * (α + 1)) / (q ^ (α + 1) - 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hα1 : 0 < α + 1 := by linarith
  have hqα1_ne : q ^ (α + 1) - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow hq hα1).ne'
  have h1_sub_ne : 1 - q ^ (-(α + 1)) ≠ 0 :=
    sub_ne_zero.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hα1)).ne'
  have hdenom : (1 - q ^ (-(α + 1))) * q ^ (α + 1) = q ^ (α + 1) - 1 := by
    rw [sub_mul, one_mul, ← Real.rpow_add hq0, neg_add_cancel, Real.rpow_zero]
  have hnum : (1 - q⁻¹) * q ^ (-(k : ℝ) * (α + 1)) * q ^ (α + 1) =
      (q - 1) * q ^ (α - (k : ℝ) * (α + 1)) := by
    have hq_sub : (1 - q⁻¹) * q = q - 1 := by rw [sub_mul, one_mul, inv_mul_cancel₀ hq0.ne']
    have hsplit : q ^ (α + 1) = q * q ^ α := by rw [add_comm α 1, Real.rpow_add hq0, Real.rpow_one]
    calc (1 - q⁻¹) * q ^ (-(k : ℝ) * (α + 1)) * q ^ (α + 1)
        = ((1 - q⁻¹) * q) * (q ^ α * q ^ (-(k : ℝ) * (α + 1))) := by rw [hsplit]; ring
      _ = (q - 1) * q ^ (α - (k : ℝ) * (α + 1)) := by
        rw [hq_sub, ← Real.rpow_add hq0]; congr 2; ring
  rw [eq_div_iff hqα1_ne, ← hdenom, mul_assoc ((1 - q⁻¹) * q ^ (-(k : ℝ) * (α + 1))),
    inv_mul_cancel_left₀ h1_sub_ne, hnum]

/-- Exact lower-Lebesgue ball evaluation of the power weight for every $\alpha > -1$:
$$\int_{B^k}^- \mathrm{ofReal}(\omega_\alpha(y))\,d\mu_K(y)
  = \mathrm{ofReal}\!\left(\frac{(q - 1)\,q^{\alpha - k(\alpha + 1)}}{q^{\alpha + 1} - 1}\right).$$
-/
theorem setLIntegral_valuationBall_powerWeight_of_neg_one_lt {α : ℝ} (hα : -1 < α) (k : ℤ) :
    ∫⁻ y in TauCeti.valuationBall K k, ENNReal.ofReal (powerWeight K α y)
      ∂(TauCeti.localAddHaar K) =
      ENNReal.ofReal
        (((Nat.card 𝓀[K] : ℝ) - 1) * (Nat.card 𝓀[K] : ℝ) ^ (α - (k : ℝ) * (α + 1)) /
          ((Nat.card 𝓀[K] : ℝ) ^ (α + 1) - 1)) := by
  set q : ℝ := (Nat.card 𝓀[K] : ℝ)
  have hq1 : 1 < q := one_lt_residueCard_real
  have hq0 : 0 < q := zero_lt_residueCard_real
  have hinv_le : 0 ≤ 1 - q⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hq1.le)
  rw [setLIntegral_valuationBall_eq_tsum_valuationSphere]
  have hshell (n : ℕ) :
      ∫⁻ y in TauCeti.valuationSphere K (k + (n : ℤ)),
        ENNReal.ofReal (powerWeight K α y) ∂(TauCeti.localAddHaar K) =
        ENNReal.ofReal
          (((1 - q⁻¹) * q ^ (-(k : ℝ) * (α + 1))) * (q ^ (-(α + 1))) ^ n) := by
    have hmeas := measurableSet_valuationSphere (K := K) (k + (n : ℤ))
    have hfin : TauCeti.localAddHaar K (TauCeti.valuationSphere K (k + (n : ℤ))) ≠ ∞ := by
      rw [TauCeti.localAddHaar_valuationSphere]
      exact ENNReal.mul_ne_top (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
        (ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
          (ENNReal.natCast_ne_top _) _)
    rw [setLIntegral_congr_fun hmeas fun y hy ↦ by
        rw [powerWeight_eq_on_valuationSphere α hy],
      setLIntegral_const, ← ENNReal.ofReal_toReal hfin,
      show (TauCeti.localAddHaar K (TauCeti.valuationSphere K (k + (n : ℤ)))).toReal =
        (TauCeti.localAddHaar K).real (TauCeti.valuationSphere K (k + (n : ℤ))) from rfl,
      localAddHaar_real_valuationSphere, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.rpow_intCast q (-(k + (n : ℤ))), Int.cast_neg, Int.cast_add, Int.cast_natCast,
      ← Real.rpow_natCast (q ^ (-(α + 1))) n, ← Real.rpow_mul hq0.le]
    have hexp : q ^ (-((k : ℝ) + (n : ℝ)) * α) * (q ^ (-((k : ℝ) + (n : ℝ))) * (1 - q⁻¹)) =
        (1 - q⁻¹) * (q ^ (-((k : ℝ) + (n : ℝ)) * α) * q ^ (-((k : ℝ) + (n : ℝ)))) := by ring
    rw [hexp, ← Real.rpow_add hq0, mul_assoc]
    congr 1
    rw [← Real.rpow_add hq0]
    congr 1
    ring
  simp_rw [hshell]
  have hr0 : 0 ≤ q ^ (-(α + 1)) := Real.rpow_nonneg hq0.le _
  have hr1 : q ^ (-(α + 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr (by linarith))
  have hsum : HasSum (fun n : ℕ ↦ ((1 - q⁻¹) * q ^ (-(k : ℝ) * (α + 1))) * (q ^ (-(α + 1))) ^ n)
      (((1 - q⁻¹) * q ^ (-(k : ℝ) * (α + 1))) * (1 - q ^ (-(α + 1)))⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum.summable, hsum.tsum_eq,
    powerWeight_ball_closed_form hq1 hα k]

/-- Exact lower-Lebesgue ball evaluation of the power weight $\omega_\alpha$ for $\alpha > 0$. -/
theorem setLIntegral_valuationBall_powerWeight {α : ℝ} (hα : 0 < α) (k : ℤ) :
    ∫⁻ y in TauCeti.valuationBall K k, ENNReal.ofReal (powerWeight K α y)
      ∂(TauCeti.localAddHaar K) =
      ENNReal.ofReal
        (((Nat.card 𝓀[K] : ℝ) - 1) * (Nat.card 𝓀[K] : ℝ) ^ (α - (k : ℝ) * (α + 1)) /
          ((Nat.card 𝓀[K] : ℝ) ^ (α + 1) - 1)) :=
  setLIntegral_valuationBall_powerWeight_of_neg_one_lt (by linarith) k

/-- For every $\alpha > -1$ and $k \in \mathbb{Z}$, the power weight $\omega_\alpha$ is Bochner
integrable on the valuation ball $B^k$. -/
theorem integrableOn_valuationBall_powerWeight_of_neg_one_lt {α : ℝ} (hα : -1 < α) (k : ℤ) :
    IntegrableOn (powerWeight K α) (TauCeti.valuationBall K k) (TauCeti.localAddHaar K) := by
  refine ⟨(measurable_powerWeight α).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : ∀ y : K, ‖powerWeight K α y‖ₑ = ENNReal.ofReal (powerWeight K α y) := fun y ↦ by
    rw [Real.eNorm_eq_ofReal (powerWeight_nonneg α y)]
  simp_rw [hnorm]
  rw [setLIntegral_valuationBall_powerWeight_of_neg_one_lt hα k]
  exact ENNReal.ofReal_lt_top

/-- For $\alpha > 0$ and $k \in \mathbb{Z}$, the power weight $\omega_\alpha$ is Bochner integrable
on the valuation ball $B^k$. -/
theorem integrableOn_valuationBall_powerWeight {α : ℝ} (hα : 0 < α) (k : ℤ) :
    IntegrableOn (powerWeight K α) (TauCeti.valuationBall K k) (TauCeti.localAddHaar K) :=
  integrableOn_valuationBall_powerWeight_of_neg_one_lt (by linarith) k

/-- For every $\alpha > -1$, the power weight $\omega_\alpha$ is locally integrable on $K$ with
respect to `localAddHaar K`. -/
theorem locallyIntegrable_powerWeight_of_neg_one_lt {α : ℝ} (hα : -1 < α) :
    LocallyIntegrable (powerWeight K α) (TauCeti.localAddHaar K) := by
  rw [locallyIntegrable_iff]
  intro s hs
  obtain ⟨k, hsk⟩ := exists_subset_valuationBall_of_isCompact hs
  exact (integrableOn_valuationBall_powerWeight_of_neg_one_lt hα k).mono_set hsk

/-- For $\alpha > 0$, the power weight $\omega_\alpha$ is locally integrable on $K$ with respect to
`localAddHaar K`, hence defines a genuine weight function on $K$. -/
theorem locallyIntegrable_powerWeight {α : ℝ} (hα : 0 < α) :
    LocallyIntegrable (powerWeight K α) (TauCeti.localAddHaar K) :=
  locallyIntegrable_powerWeight_of_neg_one_lt (by linarith)

/-- Exact Bochner ball integral of the power weight for every $\alpha > -1$:
$$\int_{B^k} \lvert y \rvert_K^\alpha\,d\mu_K(y)
  = \frac{(q - 1)\,q^{\alpha - k(\alpha + 1)}}{q^{\alpha + 1} - 1}.$$ -/
theorem setIntegral_valuationBall_powerWeight_of_neg_one_lt {α : ℝ} (hα : -1 < α) (k : ℤ) :
    ∫ y in TauCeti.valuationBall K k, powerWeight K α y ∂(TauCeti.localAddHaar K) =
      ((Nat.card 𝓀[K] : ℝ) - 1) * (Nat.card 𝓀[K] : ℝ) ^ (α - (k : ℝ) * (α + 1)) /
        ((Nat.card 𝓀[K] : ℝ) ^ (α + 1) - 1) := by
  have hq1 : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := one_lt_residueCard_real
  have hq0 : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := zero_lt_residueCard_real
  have hden : 0 < (Nat.card 𝓀[K] : ℝ) ^ (α + 1) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow hq1 (by linarith))
  have hrhs_nonneg : 0 ≤ ((Nat.card 𝓀[K] : ℝ) - 1) *
      (Nat.card 𝓀[K] : ℝ) ^ (α - (k : ℝ) * (α + 1)) /
        ((Nat.card 𝓀[K] : ℝ) ^ (α + 1) - 1) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) (Real.rpow_nonneg hq0.le _)) hden.le
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (powerWeight_nonneg α))
      (measurable_powerWeight α).aestronglyMeasurable,
    setLIntegral_valuationBall_powerWeight_of_neg_one_lt hα k,
    ENNReal.toReal_ofReal hrhs_nonneg]

/-- Exact Bochner ball integral of the power weight $\omega_\alpha$ for $\alpha > 0$:
$$\int_{B^k} \lvert y \rvert_K^\alpha\,d\mu_K(y)
  = \frac{(q - 1)\,q^{\alpha - k(\alpha + 1)}}{q^{\alpha + 1} - 1}.$$ -/
theorem setIntegral_valuationBall_powerWeight {α : ℝ} (hα : 0 < α) (k : ℤ) :
    ∫ y in TauCeti.valuationBall K k, powerWeight K α y ∂(TauCeti.localAddHaar K) =
      ((Nat.card 𝓀[K] : ℝ) - 1) * (Nat.card 𝓀[K] : ℝ) ^ (α - (k : ℝ) * (α + 1)) /
        ((Nat.card 𝓀[K] : ℝ) ^ (α + 1) - 1) :=
  setIntegral_valuationBall_powerWeight_of_neg_one_lt (by linarith) k

/-- Closed-form power-weight mass $\omega_\alpha(B^k)$ for $\alpha > 0$ and $k \in \mathbb{Z}$. -/
@[simp, grind =]
theorem weightMeasureReal_valuationBall_powerWeight {α : ℝ} (hα : 0 < α) (k : ℤ) :
    weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K k) =
      ((Nat.card 𝓀[K] : ℝ) - 1) * (Nat.card 𝓀[K] : ℝ) ^ (α - (k : ℝ) * (α + 1)) /
        ((Nat.card 𝓀[K] : ℝ) ^ (α + 1) - 1) := by
  rw [weightMeasureReal_def, setIntegral_valuationBall_powerWeight hα k]

/-- For $\alpha > 0$, `powerWeightMeasure K α` is $\sigma$-finite, witnessed explicitly by the
exhausting family of fractional valuation balls $B^{-n}$ ($n \in \mathbb{N}$). -/
theorem sigmaFinite_powerWeightMeasure {α : ℝ} (hα : 0 < α) :
    SigmaFinite (powerWeightMeasure K α) :=
  ⟨⟨{ set := fun n : ℕ ↦ TauCeti.valuationBall K (-(n : ℤ))
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ by
        rw [powerWeightMeasure_def,
          withDensity_apply _ (measurableSet_valuationBall (-(n : ℤ))),
          setLIntegral_valuationBall_powerWeight hα (-(n : ℤ))]
        exact ENNReal.ofReal_lt_top
      spanning := iUnion_valuationBall_neg_nat_eq_univ }⟩⟩

/-- Closed-form ball-average of the power weight $\omega_\alpha(B^k) / \mu_K(B^k)$ for every
$\alpha > -1$ and $k \in \mathbb{Z}$:
$$\frac{1}{\mu_K(B^k)} \int_{B^k} \lvert y \rvert_K^\alpha\,d\mu_K(y)
  = \frac{(q - 1)\,q^\alpha}{q^{\alpha + 1} - 1}\,q^{-k\alpha}.$$ -/
theorem div_localAddHaar_valuationBall_powerWeight_of_neg_one_lt {α : ℝ} (hα : -1 < α) (k : ℤ) :
    (∫ y in TauCeti.valuationBall K k, powerWeight K α y ∂(TauCeti.localAddHaar K)) /
        (TauCeti.localAddHaar K).real (TauCeti.valuationBall K k) =
      ((Nat.card 𝓀[K] : ℝ) - 1) * (Nat.card 𝓀[K] : ℝ) ^ α /
        ((Nat.card 𝓀[K] : ℝ) ^ (α + 1) - 1) * (Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) * α) := by
  set q : ℝ := (Nat.card 𝓀[K] : ℝ)
  have hq0 : 0 < q := zero_lt_residueCard_real
  rw [setIntegral_valuationBall_powerWeight_of_neg_one_lt hα k, localAddHaar_real_valuationBall,
    ← Real.rpow_intCast q (-k), Int.cast_neg, div_right_comm, mul_div_assoc,
    ← Real.rpow_sub hq0, show α - (k : ℝ) * (α + 1) - -(k : ℝ) = α + -(k : ℝ) * α by ring,
    Real.rpow_add hq0, ← mul_assoc, mul_div_right_comm]

/-- Closed-form ball-average of the power weight $\omega_\alpha(B^k) / \mu_K(B^k)$ for $\alpha > 0$
and $k \in \mathbb{Z}$:
$$\frac{1}{\mu_K(B^k)} \int_{B^k} \lvert y \rvert_K^\alpha\,d\mu_K(y)
  = \frac{(q - 1)\,q^\alpha}{q^{\alpha + 1} - 1}\,q^{-k\alpha}.$$ -/
theorem div_localAddHaar_valuationBall_powerWeight {α : ℝ} (hα : 0 < α) (k : ℤ) :
    (∫ y in TauCeti.valuationBall K k, powerWeight K α y ∂(TauCeti.localAddHaar K)) /
        (TauCeti.localAddHaar K).real (TauCeti.valuationBall K k) =
      ((Nat.card 𝓀[K] : ℝ) - 1) * (Nat.card 𝓀[K] : ℝ) ^ α /
        ((Nat.card 𝓀[K] : ℝ) ^ (α + 1) - 1) * (Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) * α) :=
  div_localAddHaar_valuationBall_powerWeight_of_neg_one_lt (by linarith) k

end WeightedHaarAndEvaluation

/-! ### 6. Concrete Non-Vacuity Evaluation on $\mathbb{Q}_2$ -/

/-- Non-vacuity benchmark on $\mathbb{Q}_2$: $\omega_1$ is locally integrable and its integral over
the unit $2$-adic ball $\mathbb{Z}_2 = B^0$ evaluates to $2 / 3$. -/
theorem setIntegral_valuationBall_zero_powerWeight_padic_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    LocallyIntegrable (powerWeight ℚ_[2] 1) (TauCeti.localAddHaar ℚ_[2]) ∧
      ∫ y in TauCeti.valuationBall ℚ_[2] 0, powerWeight ℚ_[2] 1 y ∂(TauCeti.localAddHaar ℚ_[2]) =
        2 / 3 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]; have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  refine ⟨locallyIntegrable_powerWeight one_pos, ?_⟩
  rw [setIntegral_valuationBall_powerWeight one_pos 0, Padic.natCard_residueField 2]
  norm_num

end PowerWeights
end Papers.arxiv_2506_11494
