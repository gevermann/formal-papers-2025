module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, "Assouad dimension of the Takagi
   function", arXiv:2502.01140, https://arxiv.org/abs/2502.01140. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01140.BoxDimensionSupercritical
public import Papers.arxiv_2502_01140.MeshOscillationAndKeyLemma


/-!
# Main Assouad Dimension Theorems for Takagi Functions

This module establishes the main Assouad, Hausdorff, and box-counting dimension results of Lai
Jiang's *Assouad dimension of the Takagi function* (`arXiv:2502.01140`), proved in Lean with
standard axioms:

1. For every integer $b \ge 2$ and sequence $c$ satisfying $\limsup_{k \to \infty} b^k |c_k| <
   \infty$, the unit graph $\mathcal{G} f_{\mathbf{c}, b}$ is bounded and has Assouad,
   Hausdorff, lower box, and upper box dimensions all equal to $1$.
2. As consequences, the generalized Takagi-van der Waerden graphs $\mathcal{G} T_b$ ($b \ge 2$)
   and the classical Takagi graph $\mathcal{G} T$ have Assouad (and Hausdorff/box) dimension $1$.
3. For the two-parameter Takagi function $T_{a, b}$ with $b \ge 2$ and $0 \le a < 1$,
   $\dim_{\mathrm{A}}(\mathcal{G} T_{a, b}) = 1 \iff a \le b^{-1}$.
4. Every signed Takagi function $f_{\mathbf{r}}$ with $r_n \in \{1, -1\}$ satisfies
   $\dim_{\mathrm{A}}(\mathcal{G} f_{\mathbf{r}}) = 1$, including the alternating example
   $r_n = (-1)^n$.
5. Concrete intended-domain witnesses (`takagiGen 10`, `takagiTwoParam (1 / 2) 3`, and
   `counterexampleSeq` at $b = 2$) verify joint non-vacuity across all parameter regimes.

## Main declarations

* `isBounded_unitGraph_takagiClass`, `assouadDim_unitGraph_takagiClass_eq_one`,
  `dimH_unitGraph_takagiClass_eq_one`, `lowerBoxDim_unitGraph_takagiClass_eq_one`,
  `upperBoxDim_unitGraph_takagiClass_eq_one`: main Assouad dimension theorem and dimension
  hierarchy corollaries for the Takagi class $f_{\mathbf{c}, b}$.
* `assouadDim_unitGraph_takagiGen_eq_one`, `dimH_unitGraph_takagiGen_eq_one`,
  `lowerBoxDim_unitGraph_takagiGen_eq_one`, `upperBoxDim_unitGraph_takagiGen_eq_one`,
  `assouadDim_unitGraph_takagiClassical_eq_one`: generalized and classical Takagi corollaries.
* `assouadDim_unitGraph_takagiTwoParam_eq_one_of_abs_le`,
  `assouadDim_unitGraph_takagiTwoParam_eq_one_iff`,
  `assouadDim_unitGraph_takagiTwoParam_eq_one_iff_pos`: two-parameter Assouad characterization.
* `assouadDim_unitGraph_signedTakagi_eq_one`, `alternatingSign_eta_and_assouadDim`: signed Takagi
  dimension theorem and alternating-sign example.
* `witness_vanDerWaerden_assouadDim`, `witness_supercritical_takagiTwoParam`,
  `witness_critical_and_earlySpike`: concrete non-degenerate witnesses.

## Source correspondence

Read against `Takagi-Assouad-0314.tex`:
* `thm:assouad`, Eq. (1.3) (`eq:dim_H<B<F`), and proof (lines 255–257, 277–281, 583–630):
  `isBounded_unitGraph_takagiClass`, `assouadDim_unitGraph_takagiClass_eq_one`,
  `dimH_unitGraph_takagiClass_eq_one`, `lowerBoxDim_unitGraph_takagiClass_eq_one`,
  `upperBoxDim_unitGraph_takagiClass_eq_one`.
* `cor:assouad-old` and Section 1.3 (lines 268–271, 283–286):
  `assouadDim_unitGraph_takagiGen_eq_one`, `dimH_unitGraph_takagiGen_eq_one`,
  `lowerBoxDim_unitGraph_takagiGen_eq_one`, `upperBoxDim_unitGraph_takagiGen_eq_one`,
  `assouadDim_unitGraph_takagiClassical_eq_one`.
* `cor:assouad` and Abstract (lines 154–162, 294–298):
  `assouadDim_unitGraph_takagiTwoParam_eq_one_of_abs_le`,
  `assouadDim_unitGraph_takagiTwoParam_eq_one_iff`,
  `assouadDim_unitGraph_takagiTwoParam_eq_one_iff_pos`.
* Section 2 `exam` (lines 635–651): `assouadDim_unitGraph_signedTakagi_eq_one`,
  `alternatingSign_eta_and_assouadDim`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_01140

noncomputable section

open Bornology Filter Set
open scoped ENNReal NNReal

/-! ### Main Theorem for the Takagi Class and Dimension Hierarchy -/

/-- Under `2 ≤ b` and `HasGrowthBound c b`, the unit graph `unitGraph (takagiClass c b)` is a
bounded subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_unitGraph_takagiClass {c : ℕ → ℝ} {b : ℕ}
    (hb : 2 ≤ b) (hc : HasGrowthBound c b) :
    Bornology.IsBounded (unitGraph (takagiClass c b)) := by
  let η : ℝ := etaSup c b
  have hsub : unitGraph (takagiClass c b) ⊆
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (-η) η} := by
    intro p hp
    rw [mem_unitGraph_iff] at hp
    refine ⟨hp.1, abs_le.mp ?_⟩
    rw [hp.2]
    exact takagiClass_bound_of_hasGrowthBound hb hc (p 0)
  exact (isBounded_euclideanPair_prod (Metric.isBounded_Icc 0 1)
    (Metric.isBounded_Icc (-η) η)).subset hsub

/-- For any integer `b ≥ 2` and coefficient sequence `c` satisfying `HasGrowthBound c b`, the
Assouad dimension of the unit graph `unitGraph (takagiClass c b)` equals `1`. -/
theorem assouadDim_unitGraph_takagiClass_eq_one {c : ℕ → ℝ} {b : ℕ}
    (hb : 2 ≤ b) (hc : HasGrowthBound c b) :
    Metric.assouadDim (unitGraph (takagiClass c b)) = 1 := by
  refine le_antisymm ?_ (one_le_assouadDim_unitGraph (takagiClass c b))
  refine le_of_forall_gt fun t ht ↦ ?_
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp ht with ⟨s, hs1, hst⟩
  have hs1_nn : (1 : ℝ≥0) < s := by exact_mod_cast hs1
  let ε : ℝ≥0 := s - 1
  have hε_pos : 0 < ε := tsub_pos_of_lt hs1_nn
  have h1ε : 1 + ε = s := add_tsub_cancel_of_le hs1_nn.le
  let η : ℝ := etaSup c b
  have hη_ge : 1 ≤ η := one_le_etaSup c b
  have hη_pos : 0 < η := zero_lt_one.trans_le hη_ge
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb1
  let εr : ℝ := (ε : ℝ)
  have hεr_pos : 0 < εr := NNReal.coe_pos.mpr hε_pos
  have hbε_gt : 1 < (b : ℝ) ^ εr := Real.one_lt_rpow hb1 hεr_pos
  let δ : ℝ := (b : ℝ) ^ εr - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hbε_gt
  let C : ℝ≥0 := Real.toNNReal (3 * (10 * η + 4 + η / δ))
  have hC_nn : 0 ≤ 3 * (10 * η + 4 + η / δ) := by positivity
  have hC_coe : (C : ℝ) = 3 * (10 * η + 4 + η / δ) := Real.coe_toNNReal _ hC_nn
  have hbound_assouad :
      Metric.assouadDim (unitGraph (takagiClass c b)) ≤ ((1 + ε : ℝ≥0) : ℝ≥0∞) := by
    refine assouadDim_le_of_meshCover_bound hb (isBounded_unitGraph_takagiClass hb hc)
      (α := 1 + ε) (by positivity) ⟨C, fun x hx n m _hn hm ↦ ?_⟩
    rw [mem_unitGraph_iff] at hx
    let i : ℤ := ⌊x 0 * (b : ℝ) ^ n⌋
    have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hb0 n
    have hzpow_n : (b : ℝ) ^ (-(n : ℤ)) = 1 / (b : ℝ) ^ n := by
      rw [zpow_neg, zpow_natCast, one_div]
    have hi_le : (i : ℝ) / (b : ℝ) ^ n ≤ x 0 :=
      (div_le_iff₀ hbn_pos).mpr (Int.floor_le (x 0 * (b : ℝ) ^ n))
    have hx_lt : x 0 < ((i : ℝ) + 1) / (b : ℝ) ^ n :=
      (lt_div_iff₀ hbn_pos).mpr (Int.lt_floor_add_one (x 0 * (b : ℝ) ^ n))
    let E : ℤ → Set (EuclideanSpace ℝ (Fin 2)) := fun ℓ ↦
      stripSet c b η (n + m) ∩
        {p : EuclideanSpace ℝ (Fin 2) |
          ((ℓ : ℝ) - 1) / (b : ℝ) ^ n ≤ p 0 ∧ p 0 ≤ (ℓ : ℝ) / (b : ℝ) ^ n ∧
          x 1 - η * (b : ℝ) ^ (-(n : ℤ)) ≤ p 1 ∧ p 1 ≤ x 1 + η * (b : ℝ) ^ (-(n : ℤ))}
    have hsub_union :
        closedCube x ((b : ℝ) ^ (-(n : ℤ))) ∩ unitGraph (takagiClass c b) ⊆
          E i ∪ (E (i + 1) ∪ E (i + 2)) := by
      intro p ⟨hp_cube, hp_gr⟩
      rw [mem_closedCube_iff] at hp_cube
      rw [mem_unitGraph_iff] at hp_gr
      have hp_strip : p ∈ stripSet c b η (n + m) :=
        takagiClass_graph_subset_stripSet hb hc (n + m) hp_gr
      have hp0 := hp_cube 0
      have hp1 := hp_cube 1
      have hbn_inv_nn : 0 ≤ (b : ℝ) ^ (-(n : ℤ)) := zpow_nonneg hb0.le _
      have hbn_le_eta : (b : ℝ) ^ (-(n : ℤ)) ≤ η * (b : ℝ) ^ (-(n : ℤ)) :=
        le_mul_of_one_le_left hbn_inv_nn hη_ge
      have hp1_lo : x 1 - η * (b : ℝ) ^ (-(n : ℤ)) ≤ p 1 := by linarith [hp1.1]
      have hp1_hi : p 1 ≤ x 1 + η * (b : ℝ) ^ (-(n : ℤ)) := by linarith [hp1.2]
      have hp0_lo : ((i : ℝ) - 1) / (b : ℝ) ^ n ≤ p 0 := by
        have h1 : ((i : ℝ) - 1) / (b : ℝ) ^ n = (i : ℝ) / (b : ℝ) ^ n - 1 / (b : ℝ) ^ n := by
          ring
        linarith [hp0.1]
      have hp0_hi : p 0 ≤ ((i : ℝ) + 2) / (b : ℝ) ^ n := by
        have h1 : ((i : ℝ) + 2) / (b : ℝ) ^ n = ((i : ℝ) + 1) / (b : ℝ) ^ n + 1 / (b : ℝ) ^ n := by
          ring
        linarith [hp0.2]
      rcases le_or_gt (p 0) ((i : ℝ) / (b : ℝ) ^ n) with hle1 | hgt1
      · exact Or.inl ⟨hp_strip, hp0_lo, hle1, hp1_lo, hp1_hi⟩
      · rcases le_or_gt (p 0) (((i : ℝ) + 1) / (b : ℝ) ^ n) with hle2 | hgt2
        · refine Or.inr (Or.inl ⟨hp_strip, ?_, ?_, hp1_lo, hp1_hi⟩)
          · push_cast; rw [add_sub_cancel_right]; exact hgt1.le
          · push_cast; exact hle2
        · refine Or.inr (Or.inr ⟨hp_strip, ?_, ?_, hp1_lo, hp1_hi⟩)
          · push_cast; rw [show (i : ℝ) + 2 - 1 = (i : ℝ) + 1 by ring]; exact hgt2.le
          · push_cast; exact hp0_hi
    let δmesh : ℝ := (b : ℝ) ^ (-(n + m : ℤ))
    have hcov_union :
        (meshCoverNumber δmesh
            (closedCube x ((b : ℝ) ^ (-(n : ℤ))) ∩ unitGraph (takagiClass c b)) : ℝ≥0∞) ≤
          (meshCoverNumber δmesh (E i) : ℝ≥0∞) +
            ((meshCoverNumber δmesh (E (i + 1)) : ℝ≥0∞) +
              (meshCoverNumber δmesh (E (i + 2)) : ℝ≥0∞)) := by
      have h1 : meshCoverNumber δmesh
            (closedCube x ((b : ℝ) ^ (-(n : ℤ))) ∩ unitGraph (takagiClass c b)) ≤
          meshCoverNumber δmesh (E i) +
            (meshCoverNumber δmesh (E (i + 1)) + meshCoverNumber δmesh (E (i + 2))) :=
        (meshCoverNumber_mono hsub_union).trans
          ((meshCoverNumber_union_le δmesh (E i) (E (i + 1) ∪ E (i + 2))).trans
            (add_le_add le_rfl (meshCoverNumber_union_le δmesh (E (i + 1)) (E (i + 2)))))
      simpa only [ENat.toENNReal_add] using ENat.toENNReal_mono h1
    let A : ℝ := (10 * η + (m : ℝ) * η + 4) * (b : ℝ) ^ m
    have hA_nn : 0 ≤ A := by positivity
    have hE_le : ∀ ℓ : ℤ, (meshCoverNumber δmesh (E ℓ) : ℝ≥0∞) ≤ ENNReal.ofReal A := fun ℓ ↦
      meshCoverNumber_stripSet_inter_le c hb hc n hm ℓ (x 1)
    have hsum_le :
        (meshCoverNumber δmesh (E i) : ℝ≥0∞) +
          ((meshCoverNumber δmesh (E (i + 1)) : ℝ≥0∞) +
            (meshCoverNumber δmesh (E (i + 2)) : ℝ≥0∞)) ≤
          ENNReal.ofReal (3 * A) := by
      have h3 :
          ENNReal.ofReal A + (ENNReal.ofReal A + ENNReal.ofReal A) = ENNReal.ofReal (3 * A) := by
        rw [← ENNReal.ofReal_add hA_nn hA_nn, ← ENNReal.ofReal_add hA_nn (add_nonneg hA_nn hA_nn)]
        ring_nf
      exact (add_le_add (hE_le i) (add_le_add (hE_le (i + 1)) (hE_le (i + 2)))).trans_eq h3
    have hbern : 1 + (m : ℝ) * δ ≤ (b : ℝ) ^ (εr * (m : ℝ)) := by
      have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) m
      have hpow : (1 + δ) ^ m = (b : ℝ) ^ (εr * (m : ℝ)) := by
        have h1δ : 1 + δ = (b : ℝ) ^ εr := by dsimp [δ]; ring
        rw [h1δ, ← Real.rpow_natCast ((b : ℝ) ^ εr) m, ← Real.rpow_mul hb0.le εr (m : ℝ)]
      exact h1.trans_eq hpow
    have h1_le_pow : 1 ≤ (b : ℝ) ^ (εr * (m : ℝ)) :=
      Real.one_le_rpow hb1.le (mul_nonneg hεr_pos.le (Nat.cast_nonneg m))
    have hm_le_pow : (m : ℝ) ≤ (b : ℝ) ^ (εr * (m : ℝ)) / δ := by
      refine (le_div_iff₀ hδ_pos).mpr ?_
      linarith
    have hpoly_le : 3 * (10 * η + (m : ℝ) * η + 4) ≤ (C : ℝ) * (b : ℝ) ^ (εr * (m : ℝ)) := by
      calc
        3 * (10 * η + (m : ℝ) * η + 4)
          = 3 * (10 * η + 4) * 1 + 3 * η * (m : ℝ) := by ring
        _ ≤ 3 * (10 * η + 4) * (b : ℝ) ^ (εr * (m : ℝ)) +
            3 * η * ((b : ℝ) ^ (εr * (m : ℝ)) / δ) :=
          add_le_add (mul_le_mul_of_nonneg_left h1_le_pow (by positivity))
            (mul_le_mul_of_nonneg_left hm_le_pow (by positivity))
        _ = (C : ℝ) * (b : ℝ) ^ (εr * (m : ℝ)) := by
          rw [hC_coe]
          ring
    have h3A_le : 3 * A ≤ (C : ℝ) * (b : ℝ) ^ (((1 + ε : ℝ≥0) : ℝ) * (m : ℝ)) := by
      calc
        3 * A = (3 * (10 * η + (m : ℝ) * η + 4)) * (b : ℝ) ^ m := by dsimp [A]; ring
        _ ≤ ((C : ℝ) * (b : ℝ) ^ (εr * (m : ℝ))) * (b : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hpoly_le (pow_nonneg hb0.le m)
        _ = (C : ℝ) * ((b : ℝ) ^ (εr * (m : ℝ)) * (b : ℝ) ^ (m : ℝ)) := by
          rw [Real.rpow_natCast]; ring
        _ = (C : ℝ) * (b : ℝ) ^ (((1 + ε : ℝ≥0) : ℝ) * (m : ℝ)) := by
          rw [← Real.rpow_add hb0]
          congr 2
          push_cast [εr]
          ring
    have hfinal :
        ENNReal.ofReal (3 * A) ≤ ↑(C * (b : ℝ≥0) ^ (((1 + ε : ℝ≥0) : ℝ) * m)) := by
      have hrhs :
          ENNReal.ofReal ((C : ℝ) * (b : ℝ) ^ (((1 + ε : ℝ≥0) : ℝ) * (m : ℝ))) =
            ↑(C * (b : ℝ≥0) ^ (((1 + ε : ℝ≥0) : ℝ) * m)) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        push_cast
        rfl
      exact (ENNReal.ofReal_le_ofReal h3A_le).trans_eq hrhs
    exact hcov_union.trans (hsum_le.trans hfinal)
  exact hbound_assouad.trans_lt (by rwa [h1ε])

/-- Under `2 ≤ b` and `HasGrowthBound c b`, the Hausdorff dimension of
`unitGraph (takagiClass c b)` equals `1`. -/
theorem dimH_unitGraph_takagiClass_eq_one {c : ℕ → ℝ} {b : ℕ}
    (hb : 2 ≤ b) (hc : HasGrowthBound c b) :
    dimH (unitGraph (takagiClass c b)) = 1 := by
  have ⟨hHL, hLU, hUA⟩ := dim_hierarchy_of_isBounded (isBounded_unitGraph_takagiClass hb hc)
  have hA := assouadDim_unitGraph_takagiClass_eq_one hb hc
  exact le_antisymm (hHL.trans (hLU.trans (hUA.trans_eq hA)))
    (one_le_dimH_unitGraph (takagiClass c b))

/-- Under `2 ≤ b` and `HasGrowthBound c b`, the lower box-counting dimension of
`unitGraph (takagiClass c b)` equals `1`. -/
theorem lowerBoxDim_unitGraph_takagiClass_eq_one {c : ℕ → ℝ} {b : ℕ}
    (hb : 2 ≤ b) (hc : HasGrowthBound c b) :
    Metric.lowerBoxDim (unitGraph (takagiClass c b)) = 1 := by
  have ⟨_, hLU, hUA⟩ := dim_hierarchy_of_isBounded (isBounded_unitGraph_takagiClass hb hc)
  have hA := assouadDim_unitGraph_takagiClass_eq_one hb hc
  exact le_antisymm (hLU.trans (hUA.trans_eq hA))
    (one_le_lowerBoxDim_unitGraph (takagiClass c b))

/-- Under `2 ≤ b` and `HasGrowthBound c b`, the upper box-counting dimension of
`unitGraph (takagiClass c b)` equals `1`. -/
theorem upperBoxDim_unitGraph_takagiClass_eq_one {c : ℕ → ℝ} {b : ℕ}
    (hb : 2 ≤ b) (hc : HasGrowthBound c b) :
    Metric.upperBoxDim (unitGraph (takagiClass c b)) = 1 := by
  have ⟨_, _, hUA⟩ := dim_hierarchy_of_isBounded (isBounded_unitGraph_takagiClass hb hc)
  have hA := assouadDim_unitGraph_takagiClass_eq_one hb hc
  exact le_antisymm (hUA.trans_eq hA) (one_le_upperBoxDim_unitGraph (takagiClass c b))

/-! ### Generalized and Classical Takagi Function Corollaries -/

private lemma takagiGen_eq_takagiClass (b : ℕ) :
    takagiGen b = takagiClass (fun n ↦ ((b : ℝ)⁻¹) ^ n) b :=
  funext fun x ↦ by rw [takagiGen_def, takagiTwoParam_def]

/-- For every integer `b ≥ 2`, the Assouad dimension of `unitGraph (takagiGen b)` equals `1`. -/
theorem assouadDim_unitGraph_takagiGen_eq_one {b : ℕ} (hb : 2 ≤ b) :
    Metric.assouadDim (unitGraph (takagiGen b)) = 1 := by
  rw [takagiGen_eq_takagiClass b]
  exact assouadDim_unitGraph_takagiClass_eq_one hb (hasGrowthBound_takagiGen hb)

/-- For every integer `b ≥ 2`, the Hausdorff dimension of `unitGraph (takagiGen b)` equals `1`. -/
theorem dimH_unitGraph_takagiGen_eq_one {b : ℕ} (hb : 2 ≤ b) :
    dimH (unitGraph (takagiGen b)) = 1 := by
  rw [takagiGen_eq_takagiClass b]
  exact dimH_unitGraph_takagiClass_eq_one hb (hasGrowthBound_takagiGen hb)

/-- For every integer `b ≥ 2`, the lower box-counting dimension of `unitGraph (takagiGen b)`
equals `1`. -/
theorem lowerBoxDim_unitGraph_takagiGen_eq_one {b : ℕ} (hb : 2 ≤ b) :
    Metric.lowerBoxDim (unitGraph (takagiGen b)) = 1 := by
  rw [takagiGen_eq_takagiClass b]
  exact lowerBoxDim_unitGraph_takagiClass_eq_one hb (hasGrowthBound_takagiGen hb)

/-- For every integer `b ≥ 2`, the upper box-counting dimension of `unitGraph (takagiGen b)`
equals `1`. -/
theorem upperBoxDim_unitGraph_takagiGen_eq_one {b : ℕ} (hb : 2 ≤ b) :
    Metric.upperBoxDim (unitGraph (takagiGen b)) = 1 := by
  rw [takagiGen_eq_takagiClass b]
  exact upperBoxDim_unitGraph_takagiClass_eq_one hb (hasGrowthBound_takagiGen hb)

/-- The Assouad dimension of the classical Takagi function graph `unitGraph takagiClassical`
equals `1`. -/
theorem assouadDim_unitGraph_takagiClassical_eq_one :
    Metric.assouadDim (unitGraph takagiClassical) = 1 := by
  rw [show takagiClassical = takagiGen 2 from funext takagiClassical_def]
  exact assouadDim_unitGraph_takagiGen_eq_one (by norm_num)

/-! ### Two-Parameter Characterization and Signed Takagi Example -/

/-- For `b ≥ 2` and `|a| ≤ b⁻¹`, the Assouad dimension of `unitGraph (takagiTwoParam a b)` equals
`1`. -/
theorem assouadDim_unitGraph_takagiTwoParam_eq_one_of_abs_le {a : ℝ} {b : ℕ}
    (hb : 2 ≤ b) (ha : |a| ≤ (b : ℝ)⁻¹) :
    Metric.assouadDim (unitGraph (takagiTwoParam a b)) = 1 := by
  rw [show takagiTwoParam a b = takagiClass (fun n ↦ a ^ n) b from funext (takagiTwoParam_def a b)]
  exact assouadDim_unitGraph_takagiClass_eq_one hb (hasGrowthBound_takagiTwoParam hb ha)

/-- For `b ≥ 2` and `0 ≤ a < 1`, the Assouad dimension of `unitGraph (takagiTwoParam a b)` equals
`1` if and only if `a ≤ b⁻¹`. -/
theorem assouadDim_unitGraph_takagiTwoParam_eq_one_iff {a : ℝ} {b : ℕ}
    (hb : 2 ≤ b) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Metric.assouadDim (unitGraph (takagiTwoParam a b)) = 1 ↔ a ≤ (b : ℝ)⁻¹ := by
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hgt := one_lt_assouadDim_unitGraph_takagiTwoParam hb hlt ha1
    rw [h] at hgt
    exact lt_irrefl (1 : ℝ≥0∞) hgt
  · intro ha
    exact assouadDim_unitGraph_takagiTwoParam_eq_one_of_abs_le hb (by rwa [abs_of_nonneg ha0])

/-- For `b ≥ 2` and `0 < a < 1`, the Assouad dimension of `unitGraph (takagiTwoParam a b)` equals
`1` if and only if `a ≤ b⁻¹`. -/
theorem assouadDim_unitGraph_takagiTwoParam_eq_one_iff_pos {a : ℝ} {b : ℕ}
    (hb : 2 ≤ b) (ha0 : 0 < a) (ha1 : a < 1) :
    Metric.assouadDim (unitGraph (takagiTwoParam a b)) = 1 ↔ a ≤ (b : ℝ)⁻¹ :=
  assouadDim_unitGraph_takagiTwoParam_eq_one_iff hb ha0.le ha1

/-- For any sign sequence `r : ℕ → ℝ` taking values in `{1, -1}`, the Assouad dimension of the
signed Takagi graph `unitGraph (signedTakagi r)` equals `1`. -/
theorem assouadDim_unitGraph_signedTakagi_eq_one {r : ℕ → ℝ}
    (hr : ∀ n : ℕ, r n = 1 ∨ r n = -1) :
    Metric.assouadDim (unitGraph (signedTakagi r)) = 1 := by
  rw [show signedTakagi r = takagiClass (fun n ↦ r n / (2 : ℝ) ^ n) 2 from
    funext (signedTakagi_def r)]
  exact assouadDim_unitGraph_takagiClass_eq_one (by norm_num) (hasGrowthBound_signedTakagi hr)

/-- The alternating sign sequence `r n = (-1) ^ n` gives `etaSup = 1`, `etaLimsup = 1`, and
Assouad dimension `1` for the corresponding signed Takagi graph. -/
theorem alternatingSign_eta_and_assouadDim :
    let r : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n
    (∀ n : ℕ, r n = 1 ∨ r n = -1) ∧
      etaSup (fun n ↦ r n / (2 : ℝ) ^ n) 2 = 1 ∧
      etaLimsup (fun n ↦ r n / (2 : ℝ) ^ n) 2 = 1 ∧
      Metric.assouadDim (unitGraph (signedTakagi r)) = 1 := by
  intro r
  have hr : ∀ n : ℕ, r n = 1 ∨ r n = -1 := fun n ↦ by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · left
      simp [r, pow_mul]
    · right
      simp [r, pow_add, pow_mul]
  exact ⟨hr, etaSup_signedTakagi_eq_one hr, etaLimsup_signedTakagi_eq_one hr,
    assouadDim_unitGraph_signedTakagi_eq_one hr⟩

/-! ### Concrete Intended-Domain Witnesses (Joint Non-Vacuity) -/

/-- Concrete non-degenerate witness for the van der Waerden function (`b = 10`): its unit graph
has Hausdorff, lower box, upper box, and Assouad dimensions all equal to `1`. -/
theorem witness_vanDerWaerden_assouadDim :
    dimH (unitGraph (takagiGen 10)) = 1 ∧
      Metric.lowerBoxDim (unitGraph (takagiGen 10)) = 1 ∧
      Metric.upperBoxDim (unitGraph (takagiGen 10)) = 1 ∧
      Metric.assouadDim (unitGraph (takagiGen 10)) = 1 :=
  ⟨dimH_unitGraph_takagiGen_eq_one (by norm_num),
    lowerBoxDim_unitGraph_takagiGen_eq_one (by norm_num),
    upperBoxDim_unitGraph_takagiGen_eq_one (by norm_num),
    assouadDim_unitGraph_takagiGen_eq_one (by norm_num)⟩

/-- Concrete supercritical two-parameter witness (`a = 1 / 2`, `b = 3`): exact lower and upper
box-counting dimensions `2 + log (1 / 2) / log 3` and Assouad dimension strictly greater than
`1`. -/
theorem witness_supercritical_takagiTwoParam :
    Metric.lowerBoxDim (unitGraph (takagiTwoParam (1 / 2) 3)) =
      ENNReal.ofReal (2 + Real.log (1 / 2) / Real.log 3) ∧
    Metric.upperBoxDim (unitGraph (takagiTwoParam (1 / 2) 3)) =
      ENNReal.ofReal (2 + Real.log (1 / 2) / Real.log 3) ∧
    1 < Metric.assouadDim (unitGraph (takagiTwoParam (1 / 2) 3)) := by
  have hb : 2 ≤ (3 : ℕ) := by norm_num
  have ha_lo : ((3 : ℕ) : ℝ)⁻¹ < 1 / 2 := by norm_num
  have ha_hi : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨?_, ?_, one_lt_assouadDim_unitGraph_takagiTwoParam hb ha_lo ha_hi⟩
  · simpa using lowerBoxDim_unitGraph_takagiTwoParam hb ha_lo ha_hi
  · simpa using upperBoxDim_unitGraph_takagiTwoParam hb ha_lo ha_hi

/-- Concrete early-spike witness (`counterexampleSeq` at `b = 2`): satisfies `HasGrowthBound`,
has strictly separated constants `etaLimsup = 1 < 20 = etaSup`, and has Assouad dimension `1`. -/
theorem witness_critical_and_earlySpike :
    HasGrowthBound counterexampleSeq 2 ∧
      etaLimsup counterexampleSeq 2 = 1 ∧
      etaSup counterexampleSeq 2 = 20 ∧
      etaLimsup counterexampleSeq 2 < etaSup counterexampleSeq 2 ∧
      Metric.assouadDim (unitGraph (takagiClass counterexampleSeq 2)) = 1 := by
  have heta_sup : etaSup counterexampleSeq 2 = 20 := by
    rw [etaSup_def]
    have hsup : sSup (Set.range fun k : ℕ ↦ ((2 : ℕ) : ℝ) ^ k * |counterexampleSeq k|) = 20 := by
      refine le_antisymm ?_ ?_
      · refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨k, rfl⟩
        dsimp only
        rw [counterexampleSeq_def]
        split_ifs with hk
        · subst hk; norm_num
        · simp
      · refine le_csSup ?_ ⟨1, ?_⟩
        · exact bddAbove_range_mul_abs (by norm_num) hasGrowthBound_counterexampleSeq
        · norm_num [counterexampleSeq_def]
    rw [hsup]
    norm_num
  have hlt : etaLimsup counterexampleSeq 2 < etaSup counterexampleSeq 2 := by
    rw [etaLimsup_counterexampleSeq, heta_sup]
    norm_num
  exact ⟨hasGrowthBound_counterexampleSeq, etaLimsup_counterexampleSeq, heta_sup, hlt,
    assouadDim_unitGraph_takagiClass_eq_one (by norm_num) hasGrowthBound_counterexampleSeq⟩

end

end Papers.arxiv_2502_01140

end
