module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Jackson, "The Chromatic Tiling
   Theorem: Scaling Laws and the Separation Dimension of Fractal Partitions", arXiv:2501.00892,
   https://arxiv.org/abs/2501.00892. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2501_00892.CarpetTiling
public import Papers.arxiv_2501_00892.PetalFamily

import Papers.arxiv_2501_00892.CarpetSeparation

/-!
# Counterexamples and Statement Discrepancies for Fractal Partition Scaling Laws

Counterexamples on genuine Euclidean carriers satisfying every standing assumption of Robin
Jackson, *The Chromatic Tiling Theorem: Scaling Laws and the Separation Dimension of Fractal
Partitions* (`arXiv:2501.00892`), documenting three statement discrepancies in the compiled
preprint under standard Lean axioms:

1. **Canonical Sierpiński carpet partitions**: for $k \ge 1$, the
   canonical $8^k$-tile partition $\mathcal{T}_k$ of `sierpinskiCarpetEuc` satisfies Hausdorff
   Ahlfors $(\log 8 / \log 3)$-regularity, the tile-partition axioms, uniform geometric regularity,
   and Hausdorff Ahlfors $1$-regularity of $S(\mathcal{T}_k)$, yet fails literal interface
   substantiality at corner-adjacent tiles; moreover $S(\mathcal{T}_k)$ contains full closed line
   segments of length $3^{-k}$.
2. **Planar $m$-petal family**: the compact connected $m$-petal union `petalSet m` ($m \ge 2$) in
   $\mathbb{R}^2$ is Hausdorff Ahlfors $2$-regular with uniform constants independent of $m$,
   while `petalTiling m` is a geometrically regular partition with two-point separation set
   $\{(0, 0), (2, 0)\}$ ($d_{\mathrm{sep}} = 0$, $C_1 = 1$, $C_2 = 2$, $c = 1$,
   $r_{\min} = 1 / (8m)$, $r_{\max} = 2$) and complete partition graph $K_m$ of chromatic number
   $m$, whereas $(r_{\max} / r_{\min})^{d_{\mathrm{sep}}} = 1$; for $m = 4$, any choice of
   interface balls around a fixed tile's three neighbors overlaps on the two-point separation set.
3. **Minimal separation dimension without nontriviality**: because the
   single-tile partition $\{F\}$ of any compact connected set $F$ is a geometrically regular
   partition with empty separation set, `minimalSeparationDim` vanishes on `sierpinskiCarpetEuc`,
   motivating the two-tile condition in `nontrivialMinimalSeparationDim`.

## Main declarations

- **Erratum 1 (Sierpiński carpet tilings)**:
  `Papers.arxiv_2501_00892.erratum1_sierpinskiCarpetTiling_not_grp`,
  `Papers.arxiv_2501_00892.erratum1_sierpinskiCarpet_full_assumptions`,
  `Papers.arxiv_2501_00892.erratum1_separationSet_contains_segment`.
- **Erratum 2 (planar $m$-petal counterexamples)**:
  `Papers.arxiv_2501_00892.erratum2_main_theorem_counterexample`,
  `Papers.arxiv_2501_00892.erratum2_proof_disjoint_balls_false`.
- **Erratum 3 (minimal separation dimension)**:
  `Papers.arxiv_2501_00892.erratum3_minimalSeparationDim_sierpinskiCarpet_eq_zero`,
  `Papers.arxiv_2501_00892.erratum3_sierpinskiCarpet_singleton_grp`.

## Source correspondence

- `Chromatic_Tiling_Theorem.tex`:
  `\label{prop:carpet_is_grp}` (lines 175–187), `\label{thm:main_theorem}` (lines 195–200),
  `\label{prop:constant_C}` (lines 202–205), `\label{sec:proof}` (lines 213–232),
  `\label{sec:discussion}` (lines 253–259).

## Formalization Notes

Formalizes the counterexamples for the three statement discrepancies documented in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_00892

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

private noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

@[simp] private lemma vec2_apply_zero (x y : ℝ) : (vec2 x y) 0 = x := rfl
@[simp] private lemma vec2_apply_one (x y : ℝ) : (vec2 x y) 1 = y := rfl

private lemma euc2_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-! ### Erratum 1: Canonical Sierpiński Carpet Partitions -/

section Erratum1

/-- For every level $k \ge 1$, the canonical $8^k$-tile partition $\mathcal{T}_k$ of the planar
Sierpiński carpet is not a geometrically regular partition (`IsGeomRegularPartition`), as
corner-adjacent tiles meet at a single vertex and fail literal interface substantiality. -/
theorem erratum1_sierpinskiCarpetTiling_not_grp {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsGeomRegularPartition sierpinskiCarpetEuc (sierpinskiCarpetTiling k) :=
  not_isGeomRegularPartition_sierpinskiCarpetTiling hk

/-- For every level $k \ge 1$, the planar Sierpiński carpet and its canonical $8^k$-tile partition
$\mathcal{T}_k$ satisfy Hausdorff Ahlfors $(\log 8 / \log 3)$-regularity, the tile-partition
axioms, uniform geometric regularity of tiles, and Hausdorff Ahlfors $1$-regularity of the
separation set, while failing `IsGeomRegularPartition`. -/
theorem erratum1_sierpinskiCarpet_full_assumptions {k : ℕ} (hk : 1 ≤ k) :
    IsHausdorffAhlforsRegular (Real.log 8 / Real.log 3) sierpinskiCarpetEuc ∧
      IsTilePartition sierpinskiCarpetEuc (sierpinskiCarpetTiling k) ∧
      (sierpinskiCarpetTiling k).ncard = 8 ^ k ∧
      (∀ t ∈ sierpinskiCarpetTiling k, ∃ x ∈ t,
        sierpinskiCarpetEuc ∩ ball x ((3 : ℝ) ^ (-(k + 1 : ℤ))) ⊆ t ∧
          t ⊆ sierpinskiCarpetEuc ∩ ball x ((3 : ℝ) ^ (-(k : ℤ)))) ∧
      IsHausdorffAhlforsRegular 1
        (separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k)) ∧
      ¬ IsGeomRegularPartition sierpinskiCarpetEuc (sierpinskiCarpetTiling k) :=
  ⟨isHausdorffAhlforsRegular_sierpinskiCarpetEuc,
    isTilePartition_sierpinskiCarpetTiling k,
    card_sierpinskiCarpetTiling k,
    sierpinskiCarpetTiling_uniformRegular k,
    isHausdorffAhlforsRegular_separationSet_sierpinskiCarpetTiling hk,
    not_isGeomRegularPartition_sierpinskiCarpetTiling hk⟩

/-- For every level $k \ge 1$, the separation set $S(\mathcal{T}_k)$ of the canonical Sierpiński
carpet partition contains the compact connected vertical line segment of length $3^{-k}$ between
$(3^{-k}, 0)$ and $(3^{-k}, 3^{-k})$ rather than a Cantor set. -/
theorem erratum1_separationSet_contains_segment {k : ℕ} (hk : 1 ≤ k) :
    dist (!₂[(3 : ℝ) ^ (-(k : ℤ)), 0] : EuclideanSpace ℝ (Fin 2))
        (!₂[(3 : ℝ) ^ (-(k : ℤ)), (3 : ℝ) ^ (-(k : ℤ))] : EuclideanSpace ℝ (Fin 2)) =
      (3 : ℝ) ^ (-(k : ℤ)) ∧
      IsCompact (segment ℝ (!₂[(3 : ℝ) ^ (-(k : ℤ)), 0] : EuclideanSpace ℝ (Fin 2))
        !₂[(3 : ℝ) ^ (-(k : ℤ)), (3 : ℝ) ^ (-(k : ℤ))]) ∧
      IsConnected (segment ℝ (!₂[(3 : ℝ) ^ (-(k : ℤ)), 0] : EuclideanSpace ℝ (Fin 2))
        !₂[(3 : ℝ) ^ (-(k : ℤ)), (3 : ℝ) ^ (-(k : ℤ))]) ∧
      segment ℝ (!₂[(3 : ℝ) ^ (-(k : ℤ)), 0] : EuclideanSpace ℝ (Fin 2))
          !₂[(3 : ℝ) ^ (-(k : ℤ)), (3 : ℝ) ^ (-(k : ℤ))] ⊆
        separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k) := by
  let s : ℝ := (3 : ℝ) ^ (-(k : ℤ)); let r3 : ℝ := 1 / 3 ^ k
  have hr3_pos : 0 < r3 := by positivity
  have hs_eq : s = r3 := by dsimp [s, r3]; rw [zpow_neg, zpow_natCast, one_div]
  have hs_pos : 0 < s := hs_eq ▸ hr3_pos
  let p : EuclideanSpace ℝ (Fin 2) := vec2 s 0; let q : EuclideanSpace ℝ (Fin 2) := vec2 s s
  have hcont : Continuous (fun t : ℝ ↦ (1 - t) • p + t • q) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  change dist p q = s ∧ IsCompact (segment ℝ p q) ∧ IsConnected (segment ℝ p q) ∧
    segment ℝ p q ⊆ separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k)
  refine ⟨?_, segment_eq_image ℝ p q ▸ isCompact_Icc.image hcont,
    segment_eq_image ℝ p q ▸ (isConnected_Icc zero_le_one).image _ hcont.continuousOn, ?_⟩
  · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have h0 : dist (p 0) (q 0) = 0 := by simp [p, q]
    have h1 : dist (p 1) (q 1) = s := by
      simp only [p, q, vec2_apply_one, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hs_pos]
    rw [h0, h1, show (0 : ℝ) ^ 2 + s ^ 2 = s ^ 2 by ring, Real.sqrt_sq hs_pos.le]
  · have hadm00 : IsAdmissibleCarpetCell k 0 0 := isAdmissibleCarpetCell_zero_zero k
    have hadm10 : IsAdmissibleCarpetCell k 1 0 := isAdmissibleCarpetCell_iff.mpr
      ⟨one_lt_pow₀ (by norm_num) (by omega), by positivity, fun _ _ h ↦ by simp at h⟩
    refine Subset.trans ?_
      (segment_subset_separationSet_sierpinskiCarpetTiling hadm00 hadm10 (by simp))
    rw [segment_eq_image]
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    let w : ℂ := (r3 : ℂ) + ((t * r3 : ℝ) : ℂ) * I
    have hre : w.re = r3 := by simp [w]
    have him : w.im = t * r3 := by simp [w]
    have hpow : (0 : ℝ) < 3 ^ k := by positivity
    have h01 : ((0 + 1 : ℕ) : ℝ) / 3 ^ k = r3 := by dsimp [r3]; push_cast; ring
    have h00 : ((0 : ℕ) : ℝ) / 3 ^ k = 0 := by simp
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_carpetCell_iff, hre, him, h00, h01]
      exact ⟨⟨hr3_pos.le, le_rfl⟩,
        ⟨mul_nonneg ht0 hr3_pos.le, mul_le_of_le_one_left hr3_pos.le ht1⟩⟩
    · rw [mem_carpetCell_iff, hre, him, h00, h01]
      refine ⟨⟨by dsimp [r3]; norm_num, ?_⟩,
        ⟨mul_nonneg ht0 hr3_pos.le, mul_le_of_le_one_left hr3_pos.le ht1⟩⟩
      dsimp [r3]; exact div_le_div_of_nonneg_right (by norm_num) hpow.le
    · refine euc2_ext ?_ ?_
      · simp only [complexEuclideanEquiv_apply_zero, hre, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, p, q, vec2_apply_zero, ← hs_eq]; ring
      · simp only [complexEuclideanEquiv_apply_one, him, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, p, q, vec2_apply_one, ← hs_eq]; ring

end Erratum1

/-! ### Erratum 2: Planar `m`-Petal Counterexamples -/

section Erratum2

/-- Counterexample to the Chromatic Tiling Theorem and its constant-dependence proposition:
in $\mathbb{R}^2$, the connected sets `petalSet m` ($m \ge 2$) satisfy Hausdorff Ahlfors
$2$-regularity with uniform constants $C_{1, F}, C_{2, F} > 0$ independent of $m$, while
`petalTiling m` is a geometrically regular partition with $d_{\mathrm{sep}} = 0$, uniform
separation-set constants $C_1 = 1, C_2 = 2$, $c = 1$, $r_{\min} = 1 / (8m)$, $r_{\max} = 2$, and
chromatic number $\chi(\mathcal{T}_m) = m$, refuting the existence of any uniform constant
$C > 0$ satisfying $\chi(\mathcal{T}_m) \le C (r_{\max} / r_{\min})^{d_{\mathrm{sep}}}$. -/
theorem erratum2_main_theorem_counterexample :
    (∃ C₁F C₂F : ℝ, 0 < C₁F ∧ 0 < C₂F ∧
      ∀ m : ℕ, 2 ≤ m →
        IsConnected (petalSet m) ∧
        IsHausdorffAhlforsRegularWith 2 C₁F C₂F (petalSet m) ∧
        IsHausdorffAhlforsRegularWith 0 1 2 (separationSet (petalSet m) (petalTiling m)) ∧
        IsGeomRegularPartitionWith (petalSet m) (petalTiling m) (1 / (8 * (m : ℝ))) 2 1 0 ∧
        separationDim (petalSet m) (petalTiling m) = 0 ∧
        partitionChromaticNumber (petalSet m) (petalTiling m) (1 / (8 * (m : ℝ))) 1 = m) ∧
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m →
        ((partitionChromaticNumber (petalSet m) (petalTiling m)
          (1 / (8 * (m : ℝ))) 1).toNat : ℝ) ≤
          C * (2 / (1 / (8 * (m : ℝ)))) ^ separationDim (petalSet m) (petalTiling m) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C₁F, C₂F, hC₁, hC₂, hreg⟩ := isHausdorffAhlforsRegularWith_petalSet
    exact ⟨C₁F, C₂F, hC₁, hC₂, fun m hm ↦ ⟨isConnected_petalSet (by omega), hreg m hm,
      isHausdorffAhlforsRegularWith_separationSet_petalTiling hm,
      isGeomRegularPartitionWith_petalTiling hm,
      separationDim_petalTiling_eq_zero hm, partitionChromaticNumber_petalTiling m⟩⟩
  · rintro ⟨C, _, hbound⟩
    let m : ℕ := max 2 (⌊C⌋₊ + 1)
    have hm : 2 ≤ m := le_max_left _ _
    have hle := hbound m hm
    rw [partitionChromaticNumber_petalTiling m, ENat.toNat_natCast,
      separationDim_petalTiling_eq_zero hm, Real.rpow_zero, mul_one] at hle
    have hm_cast : ((⌊C⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 2 (⌊C⌋₊ + 1)
    push_cast at hm_cast
    linarith [Nat.lt_floor_add_one C]

/-- Counterexample to the disjoint-interface-balls step in the packing proof: for $m = 4$, the
tile `petalTile 4 0` has three distinct neighbors in `partitionGraph`, while
$S(\mathcal{T}_4) = \{(0, 0), (2, 0)\}$ has only two points; hence for **every** assignment of
interface centers $z_{t'} \in S(\mathcal{T}_4)$ to neighbors of `petalTile 4 0`, at least two
distinct neighbors have intersecting interface balls. -/
theorem erratum2_proof_disjoint_balls_false :
    ∃ t₀ : petalTiling 4,
      ∀ z : petalTiling 4 → EuclideanSpace ℝ (Fin 2),
        (∀ t' : petalTiling 4,
          (partitionGraph (petalSet 4) (petalTiling 4) (1 / (8 * (4 : ℝ))) 1).Adj t₀ t' →
            z t' ∈ separationSet (petalSet 4) (petalTiling 4) ∧
              separationSet (petalSet 4) (petalTiling 4) ∩
                ball (z t') (1 * (1 / (8 * (4 : ℝ)))) ⊆
                closure (t₀ : Set (EuclideanSpace ℝ (Fin 2))) ∩
                  closure (t' : Set (EuclideanSpace ℝ (Fin 2)))) →
        ∃ t₁ t₂ : petalTiling 4,
          (partitionGraph (petalSet 4) (petalTiling 4) (1 / (8 * (4 : ℝ))) 1).Adj t₀ t₁ ∧
          (partitionGraph (petalSet 4) (petalTiling 4) (1 / (8 * (4 : ℝ))) 1).Adj t₀ t₂ ∧
          t₁ ≠ t₂ ∧
          ((separationSet (petalSet 4) (petalTiling 4) ∩
              ball (z t₁) (1 * (1 / (8 * (4 : ℝ))))) ∩
            (separationSet (petalSet 4) (petalTiling 4) ∩
              ball (z t₂) (1 * (1 / (8 * (4 : ℝ)))))).Nonempty := by
  let mkTile (i : Fin 4) : petalTiling 4 := ⟨petalTile 4 i, mem_petalTiling_iff.mpr ⟨i, rfl⟩⟩
  have hmk_inj : Function.Injective mkTile := fun i j h ↦
    petalTile_injective 4 (congrArg Subtype.val h)
  let t₀ := mkTile 0; let u₁ := mkTile 1; let u₂ := mkTile 2; let u₃ := mkTile 3
  refine ⟨t₀, fun z hz ↦ ?_⟩
  have hadj (i : Fin 4) (hi : (0 : Fin 4) ≠ i) :
      (partitionGraph (petalSet 4) (petalTiling 4) (1 / (8 * (4 : ℝ))) 1).Adj t₀ (mkTile i) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, partitionGraph_petalTiling_eq_top 4]
    exact fun h ↦ hi (hmk_inj h)
  have hadj₁ := hadj 1 (by decide); have hadj₂ := hadj 2 (by decide)
  have hadj₃ := hadj 3 (by decide)
  have hz₁ := (hz u₁ hadj₁).1; have hz₂ := (hz u₂ hadj₂).1; have hz₃ := (hz u₃ hadj₃).1
  have hS_eq := separationSet_petalTiling_eq (m := 4) (by norm_num)
  have h1 := hS_eq ▸ hz₁; have h2 := hS_eq ▸ hz₂; have h3 := hS_eq ▸ hz₃
  have hr_pos : 0 < (1 : ℝ) * (1 / (8 * (4 : ℝ))) := by positivity
  have hne12 : u₁ ≠ u₂ := fun h ↦ absurd (hmk_inj h) (by decide)
  have hne13 : u₁ ≠ u₃ := fun h ↦ absurd (hmk_inj h) (by decide)
  have hne23 : u₂ ≠ u₃ := fun h ↦ absurd (hmk_inj h) (by decide)
  have hpair {v₁ v₂ : petalTiling 4}
      (ha : (partitionGraph (petalSet 4) (petalTiling 4) (1 / (8 * (4 : ℝ))) 1).Adj t₀ v₁)
      (hb : (partitionGraph (petalSet 4) (petalTiling 4) (1 / (8 * (4 : ℝ))) 1).Adj t₀ v₂)
      (hne : v₁ ≠ v₂) (hzv : z v₁ ∈ separationSet (petalSet 4) (petalTiling 4))
      (heq : z v₁ = z v₂) :
      ∃ t₁ t₂ : petalTiling 4,
        (partitionGraph (petalSet 4) (petalTiling 4) (1 / (8 * (4 : ℝ))) 1).Adj t₀ t₁ ∧
        (partitionGraph (petalSet 4) (petalTiling 4) (1 / (8 * (4 : ℝ))) 1).Adj t₀ t₂ ∧
        t₁ ≠ t₂ ∧
        ((separationSet (petalSet 4) (petalTiling 4) ∩ ball (z t₁) (1 * (1 / (8 * (4 : ℝ))))) ∩
          (separationSet (petalSet 4) (petalTiling 4) ∩
            ball (z t₂) (1 * (1 / (8 * (4 : ℝ)))))).Nonempty :=
    ⟨v₁, v₂, ha, hb, hne, ⟨z v₁, ⟨hzv, mem_ball_self hr_pos⟩, ⟨hzv, heq ▸ mem_ball_self hr_pos⟩⟩⟩
  rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;> rcases h3 with e3 | e3
  · exact hpair hadj₁ hadj₂ hne12 hz₁ (e1.trans e2.symm)
  · exact hpair hadj₁ hadj₂ hne12 hz₁ (e1.trans e2.symm)
  · exact hpair hadj₁ hadj₃ hne13 hz₁ (e1.trans e3.symm)
  · exact hpair hadj₂ hadj₃ hne23 hz₂ (e2.trans e3.symm)
  · exact hpair hadj₂ hadj₃ hne23 hz₂ (e2.trans e3.symm)
  · exact hpair hadj₁ hadj₃ hne13 hz₁ (e1.trans e3.symm)
  · exact hpair hadj₁ hadj₂ hne12 hz₁ (e1.trans e2.symm)
  · exact hpair hadj₁ hadj₂ hne12 hz₁ (e1.trans e2.symm)

end Erratum2

/-! ### Erratum 3: Minimal Separation Dimension Without Nontriviality -/

section Erratum3

/-- Because `{sierpinskiCarpetEuc}` is a single-tile geometrically regular partition with empty
separation set, the unguarded `minimalSeparationDim` of the planar Sierpiński carpet vanishes. -/
theorem erratum3_minimalSeparationDim_sierpinskiCarpet_eq_zero :
    minimalSeparationDim sierpinskiCarpetEuc = 0 :=
  minimalSeparationDim_eq_zero_of_isConnected
    isCompact_sierpinskiCarpetEuc isConnected_sierpinskiCarpetEuc

/-- Complete witness for the singleton-GRP collapse on `sierpinskiCarpetEuc`: the carpet is
Hausdorff Ahlfors $(\log 8 / \log 3)$-regular and connected, `{sierpinskiCarpetEuc}` is a valid
geometrically regular partition with empty separation set and separation dimension $0$, and
consequently `minimalSeparationDim sierpinskiCarpetEuc = 0`. -/
theorem erratum3_sierpinskiCarpet_singleton_grp :
    IsHausdorffAhlforsRegular (Real.log 8 / Real.log 3) sierpinskiCarpetEuc ∧
      IsConnected sierpinskiCarpetEuc ∧
      IsGeomRegularPartition sierpinskiCarpetEuc {sierpinskiCarpetEuc} ∧
      separationSet sierpinskiCarpetEuc {sierpinskiCarpetEuc} = ∅ ∧
      separationDim sierpinskiCarpetEuc {sierpinskiCarpetEuc} = 0 ∧
      minimalSeparationDim sierpinskiCarpetEuc = 0 := by
  have hsep : separationSet sierpinskiCarpetEuc {sierpinskiCarpetEuc} = ∅ := by
    rw [separationSet_def, biUnion_singleton, relInterior_self, sdiff_self]
  refine ⟨isHausdorffAhlforsRegular_sierpinskiCarpetEuc,
    isConnected_sierpinskiCarpetEuc,
    isGeomRegularPartition_singleton
      isCompact_sierpinskiCarpetEuc isConnected_sierpinskiCarpetEuc,
    hsep, ?_, erratum3_minimalSeparationDim_sierpinskiCarpet_eq_zero⟩
  rw [separationDim_def, hsep, dimH_empty, ENNReal.toReal_zero]

end Erratum3

end Papers.arxiv_2501_00892
