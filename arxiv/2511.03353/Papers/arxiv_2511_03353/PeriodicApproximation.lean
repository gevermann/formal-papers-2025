module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Leblé,
"The hexagonal lattice is universally locally optimal", arXiv:2511.03353 (v1),
https://arxiv.org/abs/2511.03353. Original paper copyright (c) 2025 Thomas Leblé,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/


public import Papers.arxiv_2511_03353.GaussianMixture

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Periodic Approximation (Lemma 2.1) and Appendix A Limit Counterexample

Formalizes Lemma 2.1 (`lem:Station`, reduction of general bounded perturbations to periodic ones
under the `liminf` energy definition) and a counterexample to the folklore limit-existence
assertion in Appendix A.

## Main declarations

- `exists_periodic_configEnergy_le`: Lemma 2.1 (`lem:Station`, Appendix A).
- `appendixA_lim_exists_counterexample`: counterexample showing that
  `ballEnergy (gaussianPot 1) (A₂ + p) r` need not converge as `r → ∞`.

## Source correspondence

Corresponds to `localopt_with_CM_all.tex` (`arXiv:2511.03353v1`):
- Lemma 2.1 (`lem:Station`), Appendix A (`sec:proof_periodic`): `exists_periodic_configEnergy_le`.

## Formalization notes

- Appendix A asserts that `lim_{r → ∞} ballEnergy f (A₂ + p) r` exists for arbitrary bounded
  perturbations `p`: see `appendixA_lim_exists_counterexample`; Lemma 2.1 is proved directly for
  the `liminf` energy definition in `exists_periodic_configEnergy_le`.
-/

public section

namespace Papers.arxiv_2511_03353

open MeasureTheory Filter Topology
open scoped InnerProductSpace NNReal ENNReal Pointwise

/-! ### Part 3: Lemma 2.1 (`lem:Station`, Appendix A) and limit counterexample -/

section PeriodicApproximationAndCounterexample

/-- Lemma 2.1 (`lem:Station`, Appendix A): any bounded perturbation `p` of `A₂` with
`‖p x‖ ≤ M < r_* / 2` can be approximated in configuration energy up to any `δ > 0` by an
`N A₂`-periodic perturbation `p_per` (`N ≥ 1`) with `‖p_per x‖ ≤ perturbationNorm p` and
`‖p_per x‖ ≤ M`, proved directly for the `liminf` energy definition. -/
theorem exists_periodic_configEnergy_le {f : ℝ → ℝ} (hf : IsCMSDPotential f)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} {M : ℝ}
    (hM_lt : M < rStar / 2) (hM : ∀ x : hexSubmodule, ‖p x‖ ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (p_per : hexSubmodule → EuclideanSpace ℝ (Fin 2)),
      0 < N ∧ IsLatticePeriodic N p_per ∧
      (∀ x : hexSubmodule, ‖p_per x‖ ≤ perturbationNorm p) ∧
      (∀ x : hexSubmodule, ‖p_per x‖ ≤ M) ∧
      configEnergy f (perturbedLattice p_per) ≤
        configEnergy f (perturbedLattice p) + (δ : EReal) := by
  classical
  have hM0 : 0 ≤ M := (norm_nonneg (p 0)).trans (hM 0)
  have hbdd_p : BddAbove (Set.range fun x : hexSubmodule ↦ ‖p x‖) :=
    ⟨M, Set.forall_mem_range.mpr hM⟩
  by_cases hint : IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume
  swap
  · refine ⟨1, fun _ ↦ p 0, one_pos, fun _ _ ↦ rfl,
      fun _ ↦ le_ciSup hbdd_p 0, fun _ ↦ hM 0, ?_⟩
    rw [configEnergy_eq_top_of_not_integrableOn hf hint hM_lt hM, EReal.top_add_coe]
    exact le_top
  -- Case 2: integrable potential
  have hc_pos : 0 < 1 - 2 * M / rStar := by rw [sub_pos, div_lt_one rStar_pos]; linarith
  let h : {y : hexSubmodule // y ≠ 0} → ℝ :=
    fun y ↦ f ((1 - 2 * M / rStar) * ‖(y.1 : EuclideanSpace ℝ (Fin 2))‖)
  have hh_sum : Summable h :=
    (summable_scaled_hexSubmodule_iff_integrableOn (fun r hr ↦ hf.nonneg hr) hf.antitoneOn
      (continuousOn_of_isCMSDPotential hf) hc_pos).mpr hint
  have hh_nn : ∀ y : {y : hexSubmodule // y ≠ 0}, 0 ≤ h y := fun y ↦
    hf.nonneg (norm_add_diff_bounds' hM_lt hM 0 y.2).1
  have hH_nn : 0 ≤ ∑' y, h y := tsum_nonneg hh_nn
  let φ : hexSubmodule → EuclideanSpace ℝ (Fin 2) := fun x ↦ (x : EuclideanSpace ℝ (Fin 2)) + p x
  have hinj := injective_add_of_norm_lt fun x ↦ lt_of_le_of_lt (hM x) hM_lt
  have hpair_le : ∀ (q : hexSubmodule → EuclideanSpace ℝ (Fin 2)) (_ : ∀ x, ‖q x‖ ≤ M)
      (a : hexSubmodule) (y : {y : hexSubmodule // y ≠ 0}),
      f ‖(y.1 : EuclideanSpace ℝ (Fin 2)) + (q (a + y.1) - q a)‖ ≤ h y := fun q hq a y ↦ by
    obtain ⟨h1, h2, _⟩ := norm_add_diff_bounds' hM_lt hq a y.2
    exact hf.antitoneOn h1 (lt_of_lt_of_le h1 h2) h2
  -- Show configEnergy f (perturbedLattice p) is finite and ≥ 0
  have hE_bounds : (0 : EReal) ≤ configEnergy f (perturbedLattice p) ∧
      configEnergy f (perturbedLattice p) ≤ ((∑' y, h y : ℝ) : EReal) := by
    have hev : ∀ᶠ r in atTop,
        (0 : EReal) ≤ ballEnergy f (perturbedLattice p) r ∧
        ballEnergy f (perturbedLattice p) r ≤ ((∑' y, h y : ℝ) : EReal) := by
      filter_upwards [eventually_gt_atTop M] with r hr
      obtain ⟨_, hpos_c, hball⟩ := ballEnergy_eq_preBall f hM_lt hM hr
      rw [hball]
      have hcard_pos : (0 : ℝ) < ((preBall p M r).card : ℝ) := Nat.cast_pos.mpr hpos_c
      have hinner_b : ∀ a ∈ preBall p M r,
          0 ≤ ∑ b ∈ (preBall p M r).erase a, f (dist (φ a) (φ b)) ∧
          ∑ b ∈ (preBall p M r).erase a, f (dist (φ a) (φ b)) ≤ ∑' y, h y := fun a _ ↦ by
        refine ⟨Finset.sum_nonneg fun b hb ↦ hf.nonneg (dist_pos.mpr fun hEq ↦
          (Finset.ne_of_mem_erase hb).symm (hinj hEq)), ?_⟩
        let T : Finset {y : hexSubmodule // y ≠ 0} := ((preBall p M r).erase a).attach.map
          ⟨fun b ↦ ⟨b.1 - a, sub_ne_zero.mpr (Finset.ne_of_mem_erase b.2)⟩,
            fun _ _ hEq ↦ Subtype.ext (sub_left_inj.mp (congrArg Subtype.val hEq))⟩
        have hrew : ∑ b ∈ (preBall p M r).erase a, f (dist (φ a) (φ b)) =
            ∑ y ∈ T, f ‖(y.1 : EuclideanSpace ℝ (Fin 2)) + (p (a + y.1) - p a)‖ := by
          rw [Finset.sum_map, ← Finset.sum_attach ((preBall p M r).erase a)]
          refine Finset.sum_congr rfl fun b _ ↦ ?_; congr 1
          change dist (φ a) (φ b.1) =
            ‖((b.1 - a : hexSubmodule) : EuclideanSpace ℝ (Fin 2)) + (p (a + (b.1 - a)) - p a)‖
          dsimp only [φ]; rw [dist_comm, dist_eq_norm, Submodule.coe_sub, add_sub_cancel]
          congr 1; abel
        rw [hrew]
        exact (Finset.sum_le_sum fun y _ ↦ hpair_le p hM a y).trans
          (hh_sum.sum_le_tsum T fun y _ ↦ hh_nn y)
      refine ⟨EReal.coe_le_coe_iff.mpr (mul_nonneg (inv_nonneg.mpr hcard_pos.le)
          (Finset.sum_nonneg fun a ha ↦ (hinner_b a ha).1)),
        EReal.coe_le_coe_iff.mpr ?_⟩
      calc ((preBall p M r).card : ℝ)⁻¹ * ∑ a ∈ preBall p M r,
              ∑ b ∈ (preBall p M r).erase a, f (dist (φ a) (φ b))
          ≤ ((preBall p M r).card : ℝ)⁻¹ * ∑ _a ∈ preBall p M r, (∑' y, h y) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha ↦ (hinner_b a ha).2)
              (inv_nonneg.mpr hcard_pos.le)
        _ = ∑' y, h y := by
            rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']
    rw [configEnergy_def]
    exact ⟨Filter.le_liminf_of_le (by isBoundedDefault) (hev.mono fun _ h ↦ h.1),
      Filter.liminf_le_of_le (by isBoundedDefault) fun c hc ↦
        (hc.and (hev.mono fun _ h ↦ h.2)).exists.elim fun _ h ↦ h.1.trans h.2⟩
  let E : ℝ := (configEnergy f (perturbedLattice p)).toReal
  have hE_eq : configEnergy f (perturbedLattice p) = (E : EReal) :=
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hE_bounds.2)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hE_bounds.1)).symm
  have hE_nn : 0 ≤ E := EReal.coe_le_coe_iff.mp (hE_eq ▸ hE_bounds.1)
  -- Step A: choose period N with boundary interaction ≤ δ / 4
  obtain ⟨K, hK_tail⟩ : ∃ K : Finset {y : hexSubmodule // y ≠ 0},
      (∑' y, h y) - ∑ y ∈ K, h y ≤ δ / 8 := by
    rcases Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hh_sum.hasSum (δ / 8) (by linarith))
      with ⟨K, hK⟩
    have hd := hK K le_rfl; rw [Real.dist_eq, abs_lt] at hd; exact ⟨K, by linarith⟩
  let L : ℕ := K.sup (fun y ↦ max (hexCoord y.1).1.natAbs (hexCoord y.1).2.natAbs)
  let N : ℕ := max (2 * L + 1) (Nat.ceil (32 * (L : ℝ) * (∑' y, h y) / δ) + 1)
  have hN : 0 < N := lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)
  have hN_ge : 2 * L + 1 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hbd_N : ((N : ℝ) ^ 2)⁻¹ * ∑ x₀ ∈ periodFundDomain N,
      ∑' y : {y : hexSubmodule // y ≠ 0},
        (if x₀ + y.1 ∈ periodFundDomain N then (0 : ℝ) else h y) ≤ δ / 4 := by
    let intr : Finset hexSubmodule :=
      ((Finset.Ico L (N - L)) ×ˢ (Finset.Ico L (N - L))).image
        (fun q : ℕ × ℕ ↦ hexPoint (q.1 : ℤ) (q.2 : ℤ))
    have hintr_sub : intr ⊆ periodFundDomain N := by
      intro x₀ hx₀
      rcases Finset.mem_image.mp hx₀ with ⟨⟨i, j⟩, hij, rfl⟩
      rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
      rw [Finset.mem_Ico] at hi hj
      exact mem_periodFundDomain_iff'.mpr ⟨i, by omega, j, by omega, rfl⟩
    have hintr_card : intr.card = (N - 2 * L) ^ 2 := by
      rw [Finset.card_image_of_injective _ fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq ↦ by
        obtain ⟨h1, h2⟩ := hexPoint_injective hEq
        exact Prod.ext (Int.ofNat.inj h1) (Int.ofNat.inj h2)]
      simp only [Finset.card_product, Nat.card_Ico, sq, show N - L - L = N - 2 * L by omega]
    have hsdiff_card : ((periodFundDomain N \ intr).card : ℝ) ≤ 4 * (L : ℝ) * (N : ℝ) := by
      have hcard : (periodFundDomain N \ intr).card = N ^ 2 - (N - 2 * L) ^ 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hintr_sub,
          card_periodFundDomain, hintr_card]
      have hnat : N ^ 2 - (N - 2 * L) ^ 2 ≤ 4 * L * N := by
        have h2 : N ^ 2 = (N - 2 * L) ^ 2 + 4 * L * (N - 2 * L) + 4 * L ^ 2 := by
          zify [show 2 * L ≤ N by omega]; ring
        have h3 : 4 * L * (N - 2 * L) + 4 * L ^ 2 ≤ 4 * L * N := by nlinarith
        omega
      rw [hcard]; exact_mod_cast hnat
    have htsum_sub_K : ∑' y : {y : hexSubmodule // y ≠ 0},
        (if y ∈ K then (0 : ℝ) else h y) = (∑' y, h y) - ∑ y ∈ K, h y := by
      have hs1 : Summable fun y : {y : hexSubmodule // y ≠ 0} ↦ if y ∈ K then h y else 0 :=
        summable_of_ne_finset_zero fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ (hy h).elim
      have hs2 : Summable fun y : {y : hexSubmodule // y ≠ 0} ↦ if y ∈ K then (0 : ℝ) else h y :=
        Summable.of_nonneg_of_le (fun y ↦ by split_ifs <;> [exact le_rfl; exact hh_nn y])
          (fun y ↦ by split_ifs <;> [exact hh_nn y; exact le_rfl]) hh_sum
      have hadd := hs1.tsum_add hs2
      have hsum_eq : (fun y ↦
          (if y ∈ K then h y else 0) + (if y ∈ K then (0 : ℝ) else h y)) = h := by
        ext y; by_cases hy : y ∈ K <;> simp [hy]
      rw [hsum_eq, tsum_eq_sum (s := K) fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ (hy h).elim] at hadd
      have hK_eq : ∑ y ∈ K, (if y ∈ K then h y else 0) = ∑ y ∈ K, h y :=
        Finset.sum_congr rfl fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ (h hy).elim
      linarith
    have hintr_bd : ∀ x₀ ∈ intr,
        ∑' y : {y : hexSubmodule // y ≠ 0},
          (if x₀ + y.1 ∈ periodFundDomain N then (0 : ℝ) else h y) ≤ δ / 8 := fun x₀ hx₀ ↦ by
      rcases Finset.mem_image.mp hx₀ with ⟨⟨i, j⟩, hij, rfl⟩
      rcases Finset.mem_product.mp hij with ⟨hi, hj⟩; rw [Finset.mem_Ico] at hi hj
      have hs_lhs : Summable fun y : {y : hexSubmodule // y ≠ 0} ↦
          if hexPoint (i : ℤ) (j : ℤ) + y.1 ∈ periodFundDomain N then (0 : ℝ) else h y :=
        Summable.of_nonneg_of_le (fun y ↦ by split_ifs <;> [exact le_rfl; exact hh_nn y])
          (fun y ↦ by split_ifs <;> [exact hh_nn y; exact le_rfl]) hh_sum
      have hs_rhs : Summable fun y : {y : hexSubmodule // y ≠ 0} ↦ if y ∈ K then (0 : ℝ) else h y :=
        Summable.of_nonneg_of_le (fun y ↦ by split_ifs <;> [exact le_rfl; exact hh_nn y])
          (fun y ↦ by split_ifs <;> [exact hh_nn y; exact le_rfl]) hh_sum
      refine (hs_lhs.tsum_le_tsum (fun y ↦ ?_) hs_rhs).trans (htsum_sub_K ▸ hK_tail)
      by_cases hyK : y ∈ K
      · have hle_L : max (hexCoord y.1).1.natAbs (hexCoord y.1).2.natAbs ≤ L :=
          Finset.le_sup (f := fun y : {y : hexSubmodule // y ≠ 0} ↦
            max (hexCoord y.1).1.natAbs (hexCoord y.1).2.natAbs) hyK
        have hmem : hexPoint (i : ℤ) (j : ℤ) + y.1 ∈ periodFundDomain N := by
          rw [← hexPoint_hexCoord y.1, hexPoint_add]
          refine mem_periodFundDomain_iff'.mpr
            ⟨((i : ℤ) + (hexCoord y.1).1).toNat, by omega,
              ((j : ℤ) + (hexCoord y.1).2).toNat, by omega, ?_⟩
          congr 1 <;> exact (Int.toNat_of_nonneg (by omega)).symm
        simp [hyK, hmem]
      · simp only [hyK, ↓reduceIte]; split_ifs <;> [exact hh_nn y; exact le_rfl]
    have hbd_all : ∀ x₀ : hexSubmodule,
        ∑' y : {y : hexSubmodule // y ≠ 0},
          (if x₀ + y.1 ∈ periodFundDomain N then (0 : ℝ) else h y) ≤ ∑' y, h y := fun x₀ ↦
      (Summable.of_nonneg_of_le (fun y ↦ by split_ifs <;> [exact le_rfl; exact hh_nn y])
        (fun y ↦ by split_ifs <;> [exact hh_nn y; exact le_rfl]) hh_sum).tsum_le_tsum
        (fun y ↦ by split_ifs <;> [exact hh_nn y; exact le_rfl]) hh_sum
    have hsum_split : ∑ x₀ ∈ periodFundDomain N,
          ∑' y : {y : hexSubmodule // y ≠ 0},
            (if x₀ + y.1 ∈ periodFundDomain N then (0 : ℝ) else h y) ≤
        ((N : ℝ) ^ 2) * (δ / 8) + (4 * (L : ℝ) * (N : ℝ)) * (∑' y, h y) := by
      rw [← Finset.sum_sdiff hintr_sub]
      have h1 : ∑ x₀ ∈ intr, ∑' y : {y : hexSubmodule // y ≠ 0},
            (if x₀ + y.1 ∈ periodFundDomain N then (0 : ℝ) else h y) ≤ ((N : ℝ) ^ 2) * (δ / 8) := by
        calc _ ≤ ∑ _x₀ ∈ intr, (δ / 8) := Finset.sum_le_sum hintr_bd
          _ = (intr.card : ℝ) * (δ / 8) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((N : ℝ) ^ 2) * (δ / 8) := by
              have hc : (intr.card : ℝ) ≤ ((N : ℝ) ^ 2) := by
                have := Finset.card_le_card hintr_sub
                rw [card_periodFundDomain] at this; exact_mod_cast this
              nlinarith
      have h2 : ∑ x₀ ∈ periodFundDomain N \ intr, ∑' y : {y : hexSubmodule // y ≠ 0},
            (if x₀ + y.1 ∈ periodFundDomain N then (0 : ℝ) else h y) ≤
          (4 * (L : ℝ) * (N : ℝ)) * (∑' y, h y) := by
        calc _ ≤ ∑ _x₀ ∈ periodFundDomain N \ intr, (∑' y, h y) :=
              Finset.sum_le_sum fun x₀ _ ↦ hbd_all x₀
          _ = ((periodFundDomain N \ intr).card : ℝ) * (∑' y, h y) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hsdiff_card hH_nn
      linarith
    have htail_N : (4 * (L : ℝ) * (∑' y, h y)) / (N : ℝ) ≤ δ / 8 := by
      rw [div_le_iff₀ hN_pos]
      have hN_big : 32 * (L : ℝ) * (∑' y, h y) / δ ≤ (N : ℝ) := by
        have h1 : Nat.ceil (32 * (L : ℝ) * (∑' y, h y) / δ) ≤ N :=
          le_trans (Nat.le_succ _) (le_max_right _ _)
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hmul := (div_le_iff₀ hδ).mp hN_big
      linarith
    calc ((N : ℝ) ^ 2)⁻¹ * ∑ x₀ ∈ periodFundDomain N,
            ∑' y : {y : hexSubmodule // y ≠ 0},
              (if x₀ + y.1 ∈ periodFundDomain N then (0 : ℝ) else h y)
        ≤ ((N : ℝ) ^ 2)⁻¹ * (((N : ℝ) ^ 2) * (δ / 8) + (4 * (L : ℝ) * (N : ℝ)) * (∑' y, h y)) :=
          mul_le_mul_of_nonneg_left hsum_split (inv_nonneg.mpr hN2_pos.le)
      _ = δ / 8 + (4 * (L : ℝ) * (∑' y, h y)) / (N : ℝ) := by field_simp [hN_pos.ne']
      _ ≤ δ / 4 := by linarith
  -- Step B & C: tiling inside B_r and pigeonhole
  let tile : hexSubmodule → Finset hexSubmodule :=
    fun m ↦ (periodFundDomain N).image (fun x₀ ↦ x₀ + N • m)
  have htile_disj : Pairwise (Function.onFun Disjoint tile) := fun m₁ m₂ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha₁ ha₂
    rcases Finset.mem_image.mp ha₁ with ⟨x₁, hx₁, h₁⟩
    rcases Finset.mem_image.mp ha₂ with ⟨x₂, hx₂, h₂⟩
    have hx_eq : x₁ = x₂ := (existsUnique_mem_periodFundDomain_sub_mem N hN a).unique
      ⟨hx₁, m₁, h₁.symm⟩ ⟨hx₂, m₂, h₂.symm⟩
    have hm_eq : N • m₁ = N • m₂ := add_left_cancel (by rw [← hx_eq] at h₂; exact h₁.trans h₂.symm)
    have hcoe : (N : ℝ) • (m₁ : EuclideanSpace ℝ (Fin 2)) =
        (N : ℝ) • (m₂ : EuclideanSpace ℝ (Fin 2)) := by
      have := congrArg Subtype.val hm_eq
      simpa [Nat.cast_smul_eq_nsmul] using this
    exact hne (Subtype.ext (smul_right_injective (EuclideanSpace ℝ (Fin 2)) hN_pos.ne' hcoe))
  let C_N : ℝ := 2 * (N : ℝ) * rStar + M
  let I : ℝ → Finset hexSubmodule := fun r ↦ hexBallFinset' ((r - C_N) / (N : ℝ))
  have htile_sub : ∀ {r : ℝ} {m : hexSubmodule}, m ∈ I r → tile m ⊆ preBall p M r := by
    intro r m hm a ha
    rcases Finset.mem_image.mp ha with ⟨x₀, hx₀, rfl⟩
    rw [mem_preBall hM, Submodule.coe_add,
      show ((N • m : hexSubmodule) : EuclideanSpace ℝ (Fin 2)) =
        (N : ℝ) • (m : EuclideanSpace ℝ (Fin 2)) by simp [Nat.cast_smul_eq_nsmul]]
    have hm_lt : ‖(m : EuclideanSpace ℝ (Fin 2))‖ < (r - C_N) / (N : ℝ) := mem_hexBallFinset'.mp hm
    have hNm : (N : ℝ) * ‖(m : EuclideanSpace ℝ (Fin 2))‖ < r - C_N :=
      (lt_div_iff₀' hN_pos).mp hm_lt
    have htri1 := norm_add_le ((x₀ : EuclideanSpace ℝ (Fin 2)) +
      (N : ℝ) • (m : EuclideanSpace ℝ (Fin 2))) (p (x₀ + N • m))
    have htri2 := norm_add_le (x₀ : EuclideanSpace ℝ (Fin 2))
      ((N : ℝ) • (m : EuclideanSpace ℝ (Fin 2)))
    rw [norm_smul, Real.norm_of_nonneg hN_pos.le] at htri2
    linarith [norm_le_of_mem_periodFundDomain hx₀, hM (x₀ + N • m)]
  have hratio_tend : Tendsto (fun r : ℝ ↦
      ((perturbedLattice p ∩ Metric.ball 0 r).ncard : ℝ) / (((I r).card : ℝ) * (N : ℝ) ^ 2))
      atTop (𝓝 1) := by
    have hden : Tendsto (fun r : ℝ ↦ (((I r).card : ℝ) * (N : ℝ) ^ 2) / (Real.pi * r ^ 2))
        atTop (𝓝 1) := by
      have hlin : Tendsto (fun r : ℝ ↦ (r - C_N) / (N : ℝ)) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b * (N : ℝ) + C_N, fun r hr ↦
          (le_div_iff₀ hN_pos).mpr (by linarith)⟩
      have hmul := (hexSubmodule_density_one'.comp hlin).mul (tendsto_add_div_sq' (-C_N))
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (max 0 C_N)] with r hr
      have hr0 : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
      have hrc : r - C_N ≠ 0 := by linarith [lt_of_le_of_lt (le_max_right 0 C_N) hr]
      dsimp only [I, Function.comp_def]; rw [card_hexBallFinset']
      have hsub : r + -C_N = r - C_N := by ring
      rw [hsub]; field_simp [Real.pi_ne_zero, hr0.ne', hN_pos.ne', hrc]
    have hdiv := (perturbedLattice_density_one hM_lt hM).div hden one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact div_div_div_cancel_right₀ (mul_pos Real.pi_pos (sq_pos_of_pos hr)).ne' _ _
  have hfreq : ∃ᶠ r in atTop, ballEnergy f (perturbedLattice p) r < ((E + δ / 4 : ℝ) : EReal) := by
    by_contra hnf
    rw [Filter.not_frequently] at hnf
    have hle := Filter.le_liminf_of_le (by isBoundedDefault) (hnf.mono fun _ hx ↦ not_lt.mp hx)
    rw [← configEnergy_def, hE_eq] at hle
    linarith [EReal.coe_le_coe_iff.mp hle]
  have hrat_lim : (1 : ℝ) * (E + δ / 4) < E + δ / 2 := by linarith
  have hev_good : ∀ᶠ r in atTop, C_N + 1 < r ∧
      ((perturbedLattice p ∩ Metric.ball 0 r).ncard : ℝ) / (((I r).card : ℝ) * (N : ℝ) ^ 2) *
        (E + δ / 4) ≤ E + δ / 2 :=
    (eventually_gt_atTop (C_N + 1)).and
      (((hratio_tend.mul_const (E + δ / 4)).eventually (Iio_mem_nhds hrat_lim)).mono
        fun _ h ↦ h.le)
  obtain ⟨r, hball_lt, ⟨hr_big, hrat_le⟩⟩ := (hfreq.and_eventually hev_good).exists
  have hr_gtM : M < r := by dsimp [C_N] at hr_big; nlinarith [rStar_pos]
  obtain ⟨hcard_eq, hpos_c, hball_eq⟩ := ballEnergy_eq_preBall f hM_lt hM hr_gtM
  rw [hball_eq, EReal.coe_lt_coe_iff] at hball_lt
  have hI_ne : (I r).Nonempty := ⟨0, mem_hexBallFinset'.mpr (by
    simp only [Submodule.coe_zero, norm_zero]
    exact div_pos (by linarith) hN_pos)⟩
  have hI_card_pos : (0 : ℝ) < ((I r).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI_ne)
  have hsum_tiles : ∑ m ∈ I r, ∑ a ∈ tile m, ∑ b ∈ (tile m).erase a, f (dist (φ a) (φ b)) ≤
      ((preBall p M r).card : ℝ) * (E + δ / 4) := by
    have h1 : ∑ m ∈ I r, ∑ a ∈ tile m, ∑ b ∈ (tile m).erase a, f (dist (φ a) (φ b)) ≤
        ∑ m ∈ I r, ∑ a ∈ tile m, ∑ b ∈ (preBall p M r).erase a, f (dist (φ a) (φ b)) :=
      Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun a _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase a (htile_sub hm))
          fun b hb _ ↦ hf.nonneg (dist_pos.mpr fun hEq ↦
            (Finset.ne_of_mem_erase hb).symm (hinj hEq))
    have h2 : ∑ m ∈ I r, ∑ a ∈ tile m, ∑ b ∈ (preBall p M r).erase a, f (dist (φ a) (φ b)) =
        ∑ a ∈ (I r).biUnion tile, ∑ b ∈ (preBall p M r).erase a, f (dist (φ a) (φ b)) :=
      (Finset.sum_biUnion (fun m₁ _ m₂ _ hne ↦ htile_disj hne)).symm
    have h3 : ∑ a ∈ (I r).biUnion tile, ∑ b ∈ (preBall p M r).erase a, f (dist (φ a) (φ b)) ≤
        ∑ a ∈ preBall p M r, ∑ b ∈ (preBall p M r).erase a, f (dist (φ a) (φ b)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr fun m hm ↦ htile_sub hm)
        fun a _ _ ↦ Finset.sum_nonneg fun b hb ↦
          hf.nonneg (dist_pos.mpr fun hEq ↦ (Finset.ne_of_mem_erase hb).symm (hinj hEq))
    have h4 : ∑ a ∈ preBall p M r, ∑ b ∈ (preBall p M r).erase a, f (dist (φ a) (φ b)) ≤
        ((preBall p M r).card : ℝ) * (E + δ / 4) := by
      have hc : (0 : ℝ) < ((preBall p M r).card : ℝ) := Nat.cast_pos.mpr hpos_c
      have := mul_le_mul_of_nonneg_left hball_lt.le hc.le
      rwa [mul_inv_cancel_left₀ hc.ne'] at this
    linarith
  obtain ⟨mStar, _, hmStar⟩ : ∃ m ∈ I r,
      ((N : ℝ) ^ 2)⁻¹ * ∑ a ∈ tile m, ∑ b ∈ (tile m).erase a, f (dist (φ a) (φ b)) ≤
        E + δ / 2 := by
    by_contra hno; push Not at hno
    have hgt : ((I r).card : ℝ) * ((N : ℝ) ^ 2 * (E + δ / 2)) <
        ∑ m ∈ I r, ∑ a ∈ tile m, ∑ b ∈ (tile m).erase a, f (dist (φ a) (φ b)) := by
      calc ((I r).card : ℝ) * ((N : ℝ) ^ 2 * (E + δ / 2))
          = ∑ _m ∈ I r, ((N : ℝ) ^ 2 * (E + δ / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ m ∈ I r, ∑ a ∈ tile m, ∑ b ∈ (tile m).erase a, f (dist (φ a) (φ b)) :=
            Finset.sum_lt_sum_of_nonempty hI_ne fun m hm ↦ by
              have h1 := mul_lt_mul_of_pos_left (hno m hm) hN2_pos
              rwa [mul_inv_cancel_left₀ hN2_pos.ne'] at h1
    have hle' : ((preBall p M r).card : ℝ) * (E + δ / 4) ≤
        ((I r).card : ℝ) * ((N : ℝ) ^ 2 * (E + δ / 2)) := by
      rw [← hcard_eq] at hrat_le
      have hden_pos : (0 : ℝ) < ((I r).card : ℝ) * (N : ℝ) ^ 2 := mul_pos hI_card_pos hN2_pos
      have hmul := mul_le_mul_of_nonneg_left hrat_le hden_pos.le
      have hl : (((I r).card : ℝ) * (N : ℝ) ^ 2) *
          (((preBall p M r).card : ℝ) / (((I r).card : ℝ) * (N : ℝ) ^ 2) * (E + δ / 4)) =
          ((preBall p M r).card : ℝ) * (E + δ / 4) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hden_pos.ne']
      linarith
    linarith
  -- Step D: define periodic extension p_per from tile mStar
  let rep : hexSubmodule → hexSubmodule :=
    fun x ↦ Classical.choose (existsUnique_mem_periodFundDomain_sub_mem N hN x)
  have hrep_spec : ∀ x, rep x ∈ periodFundDomain N ∧ ∃ z : hexSubmodule, x = rep x + N • z :=
    fun x ↦ (Classical.choose_spec (existsUnique_mem_periodFundDomain_sub_mem N hN x)).1
  have hrep_per : ∀ x y : hexSubmodule, rep (x + N • y) = rep x := fun x y ↦ by
    obtain ⟨hx, z, hz⟩ := hrep_spec x
    refine (existsUnique_mem_periodFundDomain_sub_mem N hN (x + N • y)).unique
      (hrep_spec (x + N • y)) ⟨hx, z + y, ?_⟩
    conv_lhs => rw [hz]
    rw [smul_add]; abel
  have hrep_self : ∀ {x₀ : hexSubmodule}, x₀ ∈ periodFundDomain N → rep x₀ = x₀ := fun hx₀ ↦
    (existsUnique_mem_periodFundDomain_sub_mem N hN _).unique (hrep_spec _) ⟨hx₀, 0, by simp⟩
  let p_per : hexSubmodule → EuclideanSpace ℝ (Fin 2) := fun x ↦ p (rep x + N • mStar)
  have hp_per : IsLatticePeriodic N p_per := fun x y ↦ by dsimp only [p_per]; rw [hrep_per]
  have hp_per_M : ∀ x : hexSubmodule, ‖p_per x‖ ≤ M := fun x ↦ hM _
  refine ⟨N, p_per, hN, hp_per, fun x ↦ le_ciSup hbdd_p _, hp_per_M, ?_⟩
  rw [configEnergy_perturbedLattice_of_periodic hN hp_per hM_lt hp_per_M
    (fun r hr ↦ hf.nonneg hr) hf.antitoneOn hh_sum, hE_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have htsum_swap : ∑' y : {y : hexSubmodule // y ≠ 0},
        ∫ u, f ‖(y.1 : EuclideanSpace ℝ (Fin 2)) + u‖ ∂(relDispMeasure N p_per y.1) =
      ((N : ℝ) ^ 2)⁻¹ * ∑ x₀ ∈ periodFundDomain N, ∑' y : {y : hexSubmodule // y ≠ 0},
        f ‖(y.1 : EuclideanSpace ℝ (Fin 2)) + (p_per (x₀ + y.1) - p_per x₀)‖ := by
    simp_rw [integral_relDispMeasure, smul_eq_mul, tsum_mul_left]
    congr 1
    exact Summable.tsum_finsetSum fun x₀ _ ↦ Summable.of_nonneg_of_le
      (fun y ↦ hf.nonneg (let ⟨h1, h2, _⟩ := norm_add_diff_bounds' hM_lt hp_per_M x₀ y.2
                          lt_of_lt_of_le h1 h2))
      (fun y ↦ hpair_le p_per hp_per_M x₀ y) hh_sum
  rw [htsum_swap]
  have hsplit_x₀ : ∀ x₀ ∈ periodFundDomain N,
      ∑' y : {y : hexSubmodule // y ≠ 0},
        f ‖(y.1 : EuclideanSpace ℝ (Fin 2)) + (p_per (x₀ + y.1) - p_per x₀)‖ ≤
      (∑ b ∈ (tile mStar).erase (x₀ + N • mStar), f (dist (φ (x₀ + N • mStar)) (φ b))) +
        ∑' y : {y : hexSubmodule // y ≠ 0},
          (if x₀ + y.1 ∈ periodFundDomain N then (0 : ℝ) else h y) := fun x₀ hx₀ ↦ by
    let g_in : {y : hexSubmodule // y ≠ 0} → ℝ := fun y ↦
      if x₀ + y.1 ∈ periodFundDomain N then
        f ‖(y.1 : EuclideanSpace ℝ (Fin 2)) + (p_per (x₀ + y.1) - p_per x₀)‖ else 0
    let g_out : {y : hexSubmodule // y ≠ 0} → ℝ := fun y ↦
      if x₀ + y.1 ∈ periodFundDomain N then 0 else
        f ‖(y.1 : EuclideanSpace ℝ (Fin 2)) + (p_per (x₀ + y.1) - p_per x₀)‖
    let S_in : Finset {y : hexSubmodule // y ≠ 0} :=
      ((periodFundDomain N).erase x₀).attach.map
        ⟨fun w ↦ ⟨w.1 - x₀, sub_ne_zero.mpr (Finset.ne_of_mem_erase w.2)⟩,
          fun _ _ hEq ↦ Subtype.ext (sub_left_inj.mp (congrArg Subtype.val hEq))⟩
    have hsin_mem : ∀ y : {y : hexSubmodule // y ≠ 0},
        y ∈ S_in ↔ x₀ + y.1 ∈ periodFundDomain N := by
      intro y; simp only [S_in, Finset.mem_map, Finset.mem_attach, true_and]
      refine ⟨fun ⟨⟨w, hw⟩, hEq⟩ ↦ ?_, fun hy ↦
        ⟨⟨x₀ + y.1, Finset.mem_erase.mpr ⟨fun h ↦ y.2 (add_eq_left.mp h), hy⟩⟩,
          Subtype.ext (add_sub_cancel_left x₀ y.1)⟩⟩
      have hw' : w = x₀ + y.1 := by
        have hsub : w - x₀ = y.1 := congrArg Subtype.val hEq
        rw [← hsub]; abel
      exact hw' ▸ Finset.mem_of_mem_erase hw
    have hs_in : Summable g_in := summable_of_ne_finset_zero (s := S_in) fun y hy ↦
      ite_eq_right_iff.mpr fun h ↦ (hy ((hsin_mem y).mpr h)).elim
    have hs_out : Summable g_out := Summable.of_nonneg_of_le
      (fun y ↦ by dsimp [g_out]; split_ifs; · exact le_rfl
                  · exact hf.nonneg (let ⟨h1, h2, _⟩ := norm_add_diff_bounds' hM_lt hp_per_M x₀ y.2
                                     lt_of_lt_of_le h1 h2))
      (fun y ↦ by dsimp [g_out]; split_ifs; · exact hh_nn y
                  · exact hpair_le p_per hp_per_M x₀ y) hh_sum
    have hadd : (fun y ↦ f ‖(y.1 : EuclideanSpace ℝ (Fin 2)) + (p_per (x₀ + y.1) - p_per x₀)‖) =
        fun y ↦ g_in y + g_out y := by
      ext y; dsimp [g_in, g_out]; by_cases hy : x₀ + y.1 ∈ periodFundDomain N <;> simp [hy]
    rw [hadd, hs_in.tsum_add hs_out]
    have h_in_eq : ∑' y, g_in y =
        ∑ b ∈ (tile mStar).erase (x₀ + N • mStar), f (dist (φ (x₀ + N • mStar)) (φ b)) := by
      rw [tsum_eq_sum (s := S_in) fun y hy ↦
        ite_eq_right_iff.mpr fun h ↦ (hy ((hsin_mem y).mpr h)).elim]
      refine Finset.sum_bij (fun y _ ↦ (x₀ + y.1) + N • mStar) ?_ ?_ ?_ ?_
      · intro y hy
        refine Finset.mem_erase.mpr ⟨fun hEq ↦ y.2 (add_eq_left.mp (add_right_cancel hEq)),
          Finset.mem_image.mpr ⟨x₀ + y.1, (hsin_mem y).mp hy, rfl⟩⟩
      · intro y₁ _ y₂ _ hEq
        exact Subtype.ext (add_left_cancel (add_right_cancel hEq))
      · intro b hb
        rcases Finset.mem_erase.mp hb with ⟨hb_ne, hb_mem⟩
        rcases Finset.mem_image.mp hb_mem with ⟨w, hw, rfl⟩
        have hne_w : w - x₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hb_ne (by rw [h])
        refine ⟨⟨w - x₀, hne_w⟩, (hsin_mem _).mpr (by simpa [add_sub_cancel] using hw), ?_⟩
        simp [add_sub_cancel]
      · intro y hy
        have hmem := (hsin_mem y).mp hy
        change (if x₀ + y.1 ∈ periodFundDomain N then
          f ‖(y.1 : EuclideanSpace ℝ (Fin 2)) + (p_per (x₀ + y.1) - p_per x₀)‖ else 0) = _
        rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim]
        congr 1
        change ‖(y.1 : EuclideanSpace ℝ (Fin 2)) +
            (p (rep (x₀ + y.1) + N • mStar) - p (rep x₀ + N • mStar))‖ =
          dist (((x₀ + N • mStar : hexSubmodule) : EuclideanSpace ℝ (Fin 2)) + p (x₀ + N • mStar))
            ((((x₀ + y.1) + N • mStar : hexSubmodule) : EuclideanSpace ℝ (Fin 2)) +
              p ((x₀ + y.1) + N • mStar))
        rw [hrep_self hmem, hrep_self hx₀, dist_comm, dist_eq_norm, Submodule.coe_add,
          Submodule.coe_add, Submodule.coe_add]
        congr 1; abel
    have h_out_le : ∑' y, g_out y ≤ ∑' y : {y : hexSubmodule // y ≠ 0},
        (if x₀ + y.1 ∈ periodFundDomain N then (0 : ℝ) else h y) :=
      hs_out.tsum_le_tsum (fun y ↦ by dsimp [g_out]; split_ifs; · exact le_rfl
                                      · exact hpair_le p_per hp_per_M x₀ y)
        (Summable.of_nonneg_of_le (fun y ↦ by split_ifs <;> [exact le_rfl; exact hh_nn y])
          (fun y ↦ by split_ifs <;> [exact hh_nn y; exact le_rfl]) hh_sum)
    linarith
  have htile_eq : ∑ x₀ ∈ periodFundDomain N,
        ∑ b ∈ (tile mStar).erase (x₀ + N • mStar), f (dist (φ (x₀ + N • mStar)) (φ b)) =
      ∑ a ∈ tile mStar, ∑ b ∈ (tile mStar).erase a, f (dist (φ a) (φ b)) := by
    rw [Finset.sum_image (fun _ _ _ _ hEq ↦ add_right_cancel hEq)]
  have htot := Finset.sum_le_sum hsplit_x₀
  rw [Finset.sum_add_distrib, htile_eq] at htot
  have hmul := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hN2_pos.le)
  rw [mul_add] at hmul
  linarith

private lemma two_add_half_sq_le_exp_add_exp_neg (y : ℝ) :
    2 + y ^ 2 / 2 ≤ Real.exp y + Real.exp (-y) := by
  have hnn : ∀ t : ℝ, 0 ≤ t → 2 + t ^ 2 / 2 ≤ Real.exp t + Real.exp (-t) := fun t ht ↦ by
    have h1 := Real.sum_le_exp_of_nonneg ht 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at h1
    linarith [Real.add_one_le_exp (-t)]
  rcases le_total 0 y with hy | hy
  · exact hnn y hy
  · simpa [neg_neg, add_comm] using hnn (-y) (neg_nonneg.mpr hy)

private lemma gaussianPot_avg_sub_eq (x v : EuclideanSpace ℝ (Fin 2)) :
    (gaussianPot 1 ‖x + v‖ + gaussianPot 1 ‖x - v‖) / 2 - gaussianPot 1 ‖x‖ =
      gaussianPot 1 ‖x‖ * (Real.exp (-Real.pi * ‖v‖ ^ 2) *
        ((Real.exp (2 * Real.pi * ⟪x, v⟫_ℝ) +
          Real.exp (-(2 * Real.pi * ⟪x, v⟫_ℝ))) / 2) - 1) := by
  simp only [gaussianPot_def, mul_one, norm_add_sq_real, norm_sub_sq_real]
  have h1 : Real.exp (-Real.pi * (‖x‖ ^ 2 + 2 * ⟪x, v⟫_ℝ + ‖v‖ ^ 2)) =
      Real.exp (-Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖v‖ ^ 2) *
        Real.exp (-(2 * Real.pi * ⟪x, v⟫_ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-Real.pi * (‖x‖ ^ 2 - 2 * ⟪x, v⟫_ℝ + ‖v‖ ^ 2)) =
      Real.exp (-Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖v‖ ^ 2) *
        Real.exp (2 * Real.pi * ⟪x, v⟫_ℝ) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [h1, h2]; ring

private lemma exp_neg_pi_rStar_sq_le : Real.exp (-Real.pi * rStar ^ 2) ≤ 1 / 8 := by
  have hr2 : 1 < rStar ^ 2 := by nlinarith [rStar_pow_four, sq_nonneg rStar]
  have h3 : 3 < Real.pi * rStar ^ 2 := by nlinarith [Real.pi_gt_three]
  have hexp3 : (8 : ℝ) ≤ Real.exp 3 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at h
    norm_num at h; linarith
  have hle : Real.exp (-Real.pi * rStar ^ 2) ≤ Real.exp (-3) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg] at hle
  exact hle.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) hexp3)

private lemma tsum_gaussianPot_hexSubmodule_le :
    ∑' x : {x : hexSubmodule // x ≠ 0}, gaussianPot 1 ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ≤
      (27 / 4 : ℝ) * gaussianPot 1 rStar := by
  have hphi_pos : 0 < gaussianPot 1 rStar := by rw [gaussianPot_def]; positivity
  have hsum : Summable fun x : {x : hexSubmodule // x ≠ 0} ↦
      gaussianPot 1 ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ := by
    simpa [Function.comp_def, one_mul] using
      (summable_gaussianPot_hexSubmodule one_pos one_pos).comp_injective Subtype.val_injective
  have hsum_sig : Summable fun p : Σ n : ℕ, sqShell (n + 1) ↦
      gaussianPot 1 ‖((hexShellEquiv p).1 : EuclideanSpace ℝ (Fin 2))‖ :=
    hexShellEquiv.summable_iff.mpr hsum
  have htsum_eq : ∑' x : {x : hexSubmodule // x ≠ 0},
        gaussianPot 1 ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ =
      ∑' n : ℕ, ∑ q ∈ sqShell (n + 1),
        gaussianPot 1 ‖(hexPoint q.1 q.2 : EuclideanSpace ℝ (Fin 2))‖ := by
    rw [← hexShellEquiv.tsum_eq,
      hsum_sig.tsum_sigma' (fun _ ↦ Summable.of_finite)]
    exact tsum_congr fun n ↦ by
      rw [tsum_fintype]; simp_rw [hexShellEquiv_coe]
      exact Finset.sum_coe_sort (sqShell (n + 1)) fun q ↦
        gaussianPot 1 ‖(hexPoint q.1 q.2 : EuclideanSpace ℝ (Fin 2))‖
  have hshell_sum : Summable fun n : ℕ ↦ ∑ q ∈ sqShell (n + 1),
      gaussianPot 1 ‖(hexPoint q.1 q.2 : EuclideanSpace ℝ (Fin 2))‖ := by
    have := (summable_hexSubmodule_iff_shell (φ := fun x ↦
      gaussianPot 1 ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖) (fun _ ↦ by
      rw [gaussianPot_def]; positivity)).mp hsum
    exact this.congr fun n ↦ by
      simp_rw [hexShellEquiv_coe]
      exact Finset.sum_coe_sort (sqShell (n + 1)) fun q ↦
        gaussianPot 1 ‖(hexPoint q.1 q.2 : EuclideanSpace ℝ (Fin 2))‖
  rw [htsum_eq, hshell_sum.tsum_eq_zero_add]
  have hnorm_sq : ∀ a b : ℤ, ‖(hexPoint a b : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      rStar ^ 2 * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) := fun a b ↦ by
    rw [hexPoint_def]; dsimp only
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, norm_sq_hex_combo]
  have hsq1 : sqShell 1 =
      ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1), (1, 1), (-1, -1)} :
        Finset (ℤ × ℤ)) := by
    ext ⟨a, b⟩
    simp only [mem_sqShell, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro hmax
      have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
      have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  have hshell0 : ∑ q ∈ sqShell 1,
      gaussianPot 1 ‖(hexPoint q.1 q.2 : EuclideanSpace ℝ (Fin 2))‖ ≤
        (25 / 4 : ℝ) * gaussianPot 1 rStar := by
    rw [hsq1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hval1 : ∀ a b : ℤ, (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 = 1 →
        gaussianPot 1 ‖(hexPoint a b : EuclideanSpace ℝ (Fin 2))‖ = gaussianPot 1 rStar :=
      fun a b h ↦ by simp only [gaussianPot_def, mul_one, hnorm_sq, h]
    have hval3 : ∀ a b : ℤ, (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 = 3 →
        gaussianPot 1 ‖(hexPoint a b : EuclideanSpace ℝ (Fin 2))‖ ≤
          (1 / 8 : ℝ) * gaussianPot 1 rStar := fun a b h ↦ by
      simp only [gaussianPot_def, mul_one, hnorm_sq, h]
      have hmul : Real.exp (-Real.pi * (rStar ^ 2 * 3)) =
          Real.exp (-Real.pi * rStar ^ 2) * Real.exp (-Real.pi * rStar ^ 2) *
            Real.exp (-Real.pi * rStar ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hmul]
      have hle := exp_neg_pi_rStar_sq_le
      have h1 : Real.exp (-Real.pi * rStar ^ 2) ≤ 1 := hle.trans (by norm_num)
      nlinarith [Real.exp_pos (-Real.pi * rStar ^ 2)]
    rw [hval1 1 0 (by norm_num), hval1 (-1) 0 (by norm_num), hval1 0 1 (by norm_num),
      hval1 0 (-1) (by norm_num), hval1 1 (-1) (by norm_num), hval1 (-1) 1 (by norm_num)]
    linarith [hval3 1 1 (by norm_num), hval3 (-1) (-1) (by norm_num)]
  have htail_le : ∀ n : ℕ, ∑ q ∈ sqShell (n + 2),
      gaussianPot 1 ‖(hexPoint q.1 q.2 : EuclideanSpace ℝ (Fin 2))‖ ≤
        6 * (1 / 4 : ℝ) ^ (n + 2) * gaussianPot 1 rStar := fun n ↦ by
    have hk : 2 ≤ n + 2 := by omega
    have hterm : ∀ q ∈ sqShell (n + 2),
        gaussianPot 1 ‖(hexPoint q.1 q.2 : EuclideanSpace ℝ (Fin 2))‖ ≤
          (1 / 8 : ℝ) ^ (n + 2) * gaussianPot 1 rStar := fun q hq ↦ by
      have hmax : max q.1.natAbs q.2.natAbs = n + 2 := mem_sqShell.mp hq
      have hq_lo : (3 / 4 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 2 ≤
          (q.1 : ℝ) ^ 2 + (q.1 : ℝ) * (q.2 : ℝ) + (q.2 : ℝ) ^ 2 := by
        have hq1 : (3 / 4 : ℝ) * (q.1 : ℝ) ^ 2 ≤
            (q.1 : ℝ) ^ 2 + (q.1 : ℝ) * (q.2 : ℝ) + (q.2 : ℝ) ^ 2 := by
          nlinarith [sq_nonneg ((q.2 : ℝ) + (q.1 : ℝ) / 2)]
        have hq2 : (3 / 4 : ℝ) * (q.2 : ℝ) ^ 2 ≤
            (q.1 : ℝ) ^ 2 + (q.1 : ℝ) * (q.2 : ℝ) + (q.2 : ℝ) ^ 2 := by
          nlinarith [sq_nonneg ((q.1 : ℝ) + (q.2 : ℝ) / 2)]
        rcases (show q.1.natAbs = n + 2 ∨ q.2.natAbs = n + 2 by omega) with h1 | h2
        · have : (q.1 : ℝ) ^ 2 = ((n + 2 : ℕ) : ℝ) ^ 2 := by
            rw [← sq_abs, ← Int.cast_abs, ← Int.cast_natCast, Int.abs_eq_natAbs, h1]
          linarith
        · have : (q.2 : ℝ) ^ 2 = ((n + 2 : ℕ) : ℝ) ^ 2 := by
            rw [← sq_abs, ← Int.cast_abs, ← Int.cast_natCast, Int.abs_eq_natAbs, h2]
          linarith
      have hkn : (1 : ℝ) + ((n + 2 : ℕ) : ℝ) ≤ (3 / 4 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 2 := by
        have hk' : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hk
        nlinarith
      have hle_q : (1 : ℝ) + ((n + 2 : ℕ) : ℝ) ≤
          (q.1 : ℝ) ^ 2 + (q.1 : ℝ) * (q.2 : ℝ) + (q.2 : ℝ) ^ 2 := by linarith
      simp only [gaussianPot_def, mul_one, hnorm_sq]
      calc Real.exp (-Real.pi * (rStar ^ 2 *
              ((q.1 : ℝ) ^ 2 + (q.1 : ℝ) * (q.2 : ℝ) + (q.2 : ℝ) ^ 2)))
          ≤ Real.exp (-Real.pi * (rStar ^ 2 * (1 + ((n + 2 : ℕ) : ℝ)))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
              (mul_le_mul_of_nonneg_left hle_q (sq_nonneg rStar)) (neg_nonpos.mpr Real.pi_pos.le))
        _ = (Real.exp (-Real.pi * rStar ^ 2)) ^ (n + 2) * Real.exp (-Real.pi * rStar ^ 2) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        _ ≤ (1 / 8 : ℝ) ^ (n + 2) * Real.exp (-Real.pi * rStar ^ 2) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
              exp_neg_pi_rStar_sq_le (n + 2)) (Real.exp_pos _).le
    have hcard := (sqShell_card_bounds (by omega : 1 ≤ n + 2)).2
    have hpow2 : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (2 : ℝ) ^ (k - 1) := fun k hk1 ↦ by
      induction k with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => norm_num
        | succ m' =>
          have h1 := ih (by omega)
          have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ m' := one_le_pow₀ (by norm_num)
          simp only [Nat.add_sub_cancel, pow_succ] at h1 ⊢
          push_cast at h1 ⊢; linarith
    calc ∑ q ∈ sqShell (n + 2),
          gaussianPot 1 ‖(hexPoint q.1 q.2 : EuclideanSpace ℝ (Fin 2))‖
        ≤ ∑ _q ∈ sqShell (n + 2), ((1 / 8 : ℝ) ^ (n + 2) * gaussianPot 1 rStar) :=
          Finset.sum_le_sum hterm
      _ = ((sqShell (n + 2)).card : ℝ) * ((1 / 8 : ℝ) ^ (n + 2) * gaussianPot 1 rStar) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (12 * ((n + 2 : ℕ) : ℝ)) * ((1 / 8 : ℝ) ^ (n + 2) * gaussianPot 1 rStar) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ (12 * (2 : ℝ) ^ (n + 1)) * ((1 / 8 : ℝ) ^ (n + 2) * gaussianPot 1 rStar) := by
          gcongr; exact hpow2 (n + 2) (by omega)
      _ = 6 * (1 / 4 : ℝ) ^ (n + 2) * gaussianPot 1 rStar := by
          have h8 : (1 / 8 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ (n + 2) * (1 / 4 : ℝ) ^ (n + 2) := by
            rw [← mul_pow]; norm_num
          rw [h8, show (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) by
            rw [pow_succ']]
          have hcancel : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) = 1 := by
            rw [← mul_pow]; norm_num
          calc (12 * (2 : ℝ) ^ (n + 1)) *
                ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) * (1 / 4 : ℝ) ^ (n + 2) *
                  gaussianPot 1 rStar)
              = 6 * ((2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1)) * (1 / 4 : ℝ) ^ (n + 2) *
                  gaussianPot 1 rStar := by ring
            _ = 6 * (1 / 4 : ℝ) ^ (n + 2) * gaussianPot 1 rStar := by rw [hcancel, mul_one]
  have hgeom : Summable fun n : ℕ ↦ 6 * (1 / 4 : ℝ) ^ (n + 2) * gaussianPot 1 rStar := by
    have hg : Summable fun n : ℕ ↦ (1 / 4 : ℝ) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (((hg.comp_injective (add_left_injective 2)).mul_left 6).mul_right _).congr fun n ↦ rfl
  have hgeom_val : ∑' n : ℕ, 6 * (1 / 4 : ℝ) ^ (n + 2) * gaussianPot 1 rStar =
      (1 / 2 : ℝ) * gaussianPot 1 rStar := by
    have hrew : (fun n : ℕ ↦ 6 * (1 / 4 : ℝ) ^ (n + 2) * gaussianPot 1 rStar) =
        fun n : ℕ ↦ (6 * (1 / 16 : ℝ) * gaussianPot 1 rStar) * (1 / 4 : ℝ) ^ n := by
      ext n; rw [pow_add]; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have htail_tot := ((hshell_sum.comp_injective Nat.succ_injective).tsum_le_tsum htail_le hgeom)
  rw [hgeom_val] at htail_tot
  linarith

private lemma exists_periodic_gaussianEnergy_gt :
    ∃ p₁ : hexSubmodule → EuclideanSpace ℝ (Fin 2),
      IsLatticePeriodic 2 p₁ ∧ (∀ x : hexSubmodule, ‖p₁ x‖ ≤ rStar / 20) ∧
      (gaussianEnergy 1 (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal <
        (gaussianEnergy 1 (perturbedLattice p₁)).toReal := by
  classical
  let v : EuclideanSpace ℝ (Fin 2) := (1 / 20 : ℝ) • hexSigma
  let p₁ : hexSubmodule → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ if Even (hexCoord x).1 then v else 0
  have hv_norm : ‖v‖ = rStar / 20 := by
    dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_hexSigma]; ring
  have hp₁_per : IsLatticePeriodic 2 p₁ := fun x y ↦ by
    dsimp only [p₁]
    rw [hexCoord_add, hexCoord_nsmul]
    have hev : Even ((hexCoord x).1 + (2 : ℤ) * (hexCoord y).1) ↔ Even (hexCoord x).1 := by
      simp [Int.even_add]
    simp [hev]
  have hp₁_le : ∀ x : hexSubmodule, ‖p₁ x‖ ≤ rStar / 20 := fun x ↦ by
    dsimp only [p₁]; split_ifs
    · exact hv_norm.le
    · rw [norm_zero]; positivity [rStar_pos]
  refine ⟨p₁, hp₁_per, hp₁_le, ?_⟩
  have hM_lt : rStar / 20 < rStar / 2 := by linarith [rStar_pos]
  have hE1 := gaussianEnergy_perturbedLattice_of_periodic one_pos (by norm_num : 0 < 2)
    hp₁_per hM_lt hp₁_le
  have hE0 := gaussianEnergy_hexSubmodule one_pos
  rw [hE1, hE0, EReal.toReal_coe, EReal.toReal_coe]
  have hsum0 : Summable fun x : {x : hexSubmodule // x ≠ 0} ↦
      gaussianPot 1 ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ := by
    simpa [Function.comp_def, one_mul] using
      (summable_gaussianPot_hexSubmodule one_pos one_pos).comp_injective Subtype.val_injective
  have hc_pos : 0 < 1 - 2 * (rStar / 20) / rStar := by
    rw [sub_pos, div_lt_one rStar_pos]; linarith [rStar_pos]
  have hsum1 := summable_integral_relDispMeasure_of_periodic (by norm_num : 0 < 2) hM_lt hp₁_le
    (fun _ _ ↦ by rw [gaussianPot_def]; positivity)
    (fun r₁ hr₁ r₂ hr₂ hle ↦ by
      rw [gaussianPot_def, gaussianPot_def]
      exact Real.exp_le_exp.mpr (by
        have hsq : r₁ ^ 2 ≤ r₂ ^ 2 :=
          sq_le_sq' (by linarith [Set.mem_Ioi.mp hr₁, Set.mem_Ioi.mp hr₂]) hle
        nlinarith [Real.pi_pos]))
    ((summable_gaussianPot_hexSubmodule one_pos hc_pos).subtype (fun x : hexSubmodule ↦ x ≠ 0))
  rw [← sub_pos, ← hsum1.tsum_sub hsum0]
  -- Compute periodFundDomain 2 explicitly
  have hdom2 : periodFundDomain 2 =
      {hexPoint 0 0, hexPoint 0 1, hexPoint 1 0, hexPoint 1 1} := by
    ext x; rw [mem_periodFundDomain_iff']
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, j, hj, rfl⟩
      interval_cases i <;> interval_cases j <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by omega, 0, by omega, rfl⟩
      · exact ⟨0, by omega, 1, by omega, rfl⟩
      · exact ⟨1, by omega, 0, by omega, rfl⟩
      · exact ⟨1, by omega, 1, by omega, rfl⟩
  have hne_ev1 : ¬ Even (1 : ℤ) := by decide
  have hQ_eval : ∀ x : hexSubmodule,
      (∫ u, gaussianPot 1 ‖(x : EuclideanSpace ℝ (Fin 2)) + u‖ ∂(relDispMeasure 2 p₁ x)) -
        gaussianPot 1 ‖(x : EuclideanSpace ℝ (Fin 2))‖ =
      if Even (hexCoord x).1 then 0
      else (gaussianPot 1 ‖(x : EuclideanSpace ℝ (Fin 2)) + v‖ +
            gaussianPot 1 ‖(x : EuclideanSpace ℝ (Fin 2)) - v‖) / 2 -
          gaussianPot 1 ‖(x : EuclideanSpace ℝ (Fin 2))‖ := fun x ↦ by
    rw [integral_relDispMeasure, smul_eq_mul, hdom2]
    have hne01 : hexPoint 0 0 ≠ hexPoint 0 1 := fun h ↦ by
      have := (hexPoint_injective h).2; omega
    have hne02 : hexPoint 0 0 ≠ hexPoint 1 0 := fun h ↦ by
      have := (hexPoint_injective h).1; omega
    have hne03 : hexPoint 0 0 ≠ hexPoint 1 1 := fun h ↦ by
      have := (hexPoint_injective h).1; omega
    have hne12 : hexPoint 0 1 ≠ hexPoint 1 0 := fun h ↦ by
      have := (hexPoint_injective h).1; omega
    have hne13 : hexPoint 0 1 ≠ hexPoint 1 1 := fun h ↦ by
      have := (hexPoint_injective h).1; omega
    have hne23 : hexPoint 1 0 ≠ hexPoint 1 1 := fun h ↦ by
      have := (hexPoint_injective h).2; omega
    rw [Finset.sum_insert (by simp [hne01, hne02, hne03]),
      Finset.sum_insert (by simp [hne12, hne13]),
      Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
    have hp_val : ∀ (i j : ℤ), p₁ (hexPoint i j) = if Even i then v else 0 := fun i j ↦ by
      dsimp only [p₁]; rw [hexCoord_hexPoint]
    have hp_add_val : ∀ (i j : ℤ), p₁ (hexPoint i j + x) =
        if Even (i + (hexCoord x).1) then v else 0 := fun i j ↦ by
      dsimp only [p₁]; rw [hexCoord_add, hexCoord_hexPoint]
    simp only [hp_val, hp_add_val, zero_add]
    by_cases hev : Even (hexCoord x).1
    · have h1odd : ¬ Even (1 + (hexCoord x).1) := by
        rw [Int.even_add]; simp [hev]
      simp only [hev, h1odd, Even.zero, hne_ev1, ↓reduceIte, sub_self, add_zero]
      ring
    · have h1ev : Even (1 + (hexCoord x).1) := by
        rw [Int.even_add]; simp [hev]
      simp only [hev, h1ev, Even.zero, hne_ev1, ↓reduceIte, zero_sub, sub_zero, ← sub_eq_add_neg]
      ring
  let s : ℝ := Real.pi * rStar ^ 2 / 400
  have hs_neg : -Real.pi * ‖v‖ ^ 2 = -s := by rw [hv_norm]; dsimp only [s]; ring
  have hs_pos : 0 < s := by dsimp only [s]; positivity [Real.pi_pos, rStar_pos]
  have hs_lt : s < 1 / 50 := by
    have hr2 : rStar ^ 2 < 2 := by nlinarith [rStar_pow_four, sq_nonneg rStar]
    dsimp only [s]; nlinarith [Real.pi_lt_four]
  have hpi_r2 : 3 < Real.pi * rStar ^ 2 := by
    have hr2 : 1 < rStar ^ 2 := by nlinarith [rStar_pow_four, sq_nonneg rStar]
    nlinarith [Real.pi_gt_three]
  -- Pointwise lower bound by finite-support bonus g_fin minus s * Φ₁ ‖x‖
  let x₁ : {x : hexSubmodule // x ≠ 0} := ⟨hexPoint 1 0, fun h ↦ by
    have := (hexPoint_injective (h.trans hexPoint_zero_zero.symm)).1; omega⟩
  let x₂ : {x : hexSubmodule // x ≠ 0} := ⟨hexPoint (-1) 0, fun h ↦ by
    have := (hexPoint_injective (h.trans hexPoint_zero_zero.symm)).1; omega⟩
  let x₃ : {x : hexSubmodule // x ≠ 0} := ⟨hexPoint 0 1, fun h ↦ by
    have := (hexPoint_injective (h.trans hexPoint_zero_zero.symm)).2; omega⟩
  let x₄ : {x : hexSubmodule // x ≠ 0} := ⟨hexPoint 0 (-1), fun h ↦ by
    have := (hexPoint_injective (h.trans hexPoint_zero_zero.symm)).2; omega⟩
  let g_fin : {x : hexSubmodule // x ≠ 0} → ℝ := fun x ↦
    if x = x₁ ∨ x = x₂ then (29 / 10 : ℝ) * s * gaussianPot 1 rStar
    else if x = x₃ ∨ x = x₄ then s * gaussianPot 1 rStar
    else 0
  have hlower : ∀ x : {x : hexSubmodule // x ≠ 0},
      g_fin x - s * gaussianPot 1 ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ≤
        (∫ u, gaussianPot 1 ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + u‖
          ∂(relDispMeasure 2 p₁ x.1)) -
        gaussianPot 1 ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ := fun x ↦ by
    rw [hQ_eval x.1]
    have hphi_nn : 0 ≤ gaussianPot 1 ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ := by
      rw [gaussianPot_def]; positivity
    have hgen : -s * gaussianPot 1 ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ≤
        if Even (hexCoord x.1).1 then 0
        else (gaussianPot 1 ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + v‖ +
              gaussianPot 1 ‖(x.1 : EuclideanSpace ℝ (Fin 2)) - v‖) / 2 -
            gaussianPot 1 ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ := by
      split_ifs
      · nlinarith
      · rw [gaussianPot_avg_sub_eq, hs_neg]
        have hcosh : (1 : ℝ) ≤ (Real.exp (2 * Real.pi * ⟪(x.1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ) +
            Real.exp (-(2 * Real.pi * ⟪(x.1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ))) / 2 := by
          linarith [two_add_half_sq_le_exp_add_exp_neg
            (2 * Real.pi * ⟪(x.1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ),
            sq_nonneg (2 * Real.pi * ⟪(x.1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ)]
        have hexp : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
        have hfact : -s ≤ Real.exp (-s) *
            ((Real.exp (2 * Real.pi * ⟪(x.1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ) +
              Real.exp (-(2 * Real.pi * ⟪(x.1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ))) / 2) - 1 := by
          nlinarith [Real.exp_pos (-s)]
        nlinarith
    dsimp only [g_fin]
    by_cases h12 : x = x₁ ∨ x = x₂
    · simp only [h12, ↓reduceIte]
      have hx_norm : ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ = rStar := by
        rcases h12 with rfl | rfl <;>
          simp [x₁, x₂, hexPoint_def, norm_hexSigma]
      have hx_odd : ¬ Even (hexCoord x.1).1 := by
        rcases h12 with rfl | rfl <;> simp [x₁, x₂, hexCoord_hexPoint]
      have hx_inn : ⟪(x.1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ ^ 2 =
          (rStar ^ 2 / 20) ^ 2 := by
        rcases h12 with rfl | rfl
        · have hval : (x₁.1 : EuclideanSpace ℝ (Fin 2)) = hexSigma := by
            simp [x₁, hexPoint_def]
          rw [hval]; dsimp only [v]
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_hexSigma]; ring
        · have hval : (x₂.1 : EuclideanSpace ℝ (Fin 2)) = -hexSigma := by
            simp [x₂, hexPoint_def]
          rw [hval]; dsimp only [v]
          rw [inner_neg_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
            norm_hexSigma]; ring
      rw [ite_eq_right_iff.mpr fun h ↦ (hx_odd h).elim, gaussianPot_avg_sub_eq, hs_neg, hx_norm]
      have hy2 : (2 * Real.pi * ⟪(x.1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ) ^ 2 =
          4 * (Real.pi * rStar ^ 2) * s := by
        have : (2 * Real.pi * ⟪(x.1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ) ^ 2 =
            4 * Real.pi ^ 2 * ⟪(x.1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ ^ 2 := by ring
        rw [this, hx_inn]; dsimp only [s]; ring
      have hcosh : 1 + 3 * s ≤
          (Real.exp (2 * Real.pi * ⟪(x.1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ) +
            Real.exp (-(2 * Real.pi * ⟪(x.1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ))) / 2 := by
        have h := two_add_half_sq_le_exp_add_exp_neg
          (2 * Real.pi * ⟪(x.1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ)
        rw [hy2] at h; nlinarith
      have hexp : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
      have hfact : (19 / 10 : ℝ) * s ≤ Real.exp (-s) *
          ((Real.exp (2 * Real.pi * ⟪(x.1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ) +
            Real.exp (-(2 * Real.pi * ⟪(x.1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ))) / 2) - 1 := by
        nlinarith [Real.exp_pos (-s)]
      nlinarith [show 0 ≤ gaussianPot 1 rStar by rw [gaussianPot_def]; positivity]
    · simp only [h12, ↓reduceIte]
      by_cases h34 : x = x₃ ∨ x = x₄
      · simp only [h34, ↓reduceIte]
        have hx_norm : ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ = rStar := by
          rcases h34 with rfl | rfl <;> simp [x₃, x₄, hexPoint_def, norm_hexTau]
        have hx_ev : Even (hexCoord x.1).1 := by
          rcases h34 with rfl | rfl <;> simp [x₃, x₄, hexCoord_hexPoint]
        rw [hx_norm, ite_eq_left_iff.mpr fun h ↦ (h hx_ev).elim]; ring_nf; exact le_rfl
      · simp only [h34, ↓reduceIte, zero_sub]; simpa [neg_mul] using hgen
  let S4 : Finset {x : hexSubmodule // x ≠ 0} := {x₁, x₂, x₃, x₄}
  have hsum_gfin : Summable g_fin := summable_of_ne_finset_zero (s := S4) fun x hx ↦ by
    simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    dsimp only [g_fin]; simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
  have htsum_gfin : ∑' x, g_fin x = (39 / 5 : ℝ) * s * gaussianPot 1 rStar := by
    rw [tsum_eq_sum (s := S4) fun x hx ↦ by
      simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      dsimp only [g_fin]; simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]]
    have h12 : x₁ ≠ x₂ := fun h ↦ by
      have := (hexPoint_injective (congrArg Subtype.val h)).1; omega
    have h13 : x₁ ≠ x₃ := fun h ↦ by
      have := (hexPoint_injective (congrArg Subtype.val h)).1; omega
    have h14 : x₁ ≠ x₄ := fun h ↦ by
      have := (hexPoint_injective (congrArg Subtype.val h)).1; omega
    have h23 : x₂ ≠ x₃ := fun h ↦ by
      have := (hexPoint_injective (congrArg Subtype.val h)).1; omega
    have h24 : x₂ ≠ x₄ := fun h ↦ by
      have := (hexPoint_injective (congrArg Subtype.val h)).1; omega
    have h34 : x₃ ≠ x₄ := fun h ↦ by
      have := (hexPoint_injective (congrArg Subtype.val h)).2; omega
    dsimp only [S4]
    rw [Finset.sum_insert (by simp [h12, h13, h14]),
      Finset.sum_insert (by simp [h23, h24]),
      Finset.sum_insert (by simp [h34]), Finset.sum_singleton]
    dsimp only [g_fin]
    simp only [true_or, or_true, ↓reduceIte, h13.symm, h23.symm, h14.symm, h24.symm, or_self]
    ring
  have hle_tsum := (hsum_gfin.sub (hsum0.mul_left s)).tsum_le_tsum hlower (hsum1.sub hsum0)
  rw [hsum_gfin.tsum_sub (hsum0.mul_left s), htsum_gfin, tsum_mul_left] at hle_tsum
  have htot := tsum_gaussianPot_hexSubmodule_le
  have hphi_pos : 0 < gaussianPot 1 rStar := by rw [gaussianPot_def]; positivity
  nlinarith

private lemma ballEnergy_close_of_agree_on_annulus
    {q₁ q₂ : hexSubmodule → EuclideanSpace ℝ (Fin 2)} {M : ℝ}
    (hM_lt : M < rStar / 2) (hq₁ : ∀ x, ‖q₁ x‖ ≤ M) (hq₂ : ∀ x, ‖q₂ x‖ ≤ M)
    {K : Finset {y : hexSubmodule // y ≠ 0}} {ε H D r₁ r₂ : ℝ}
    (hε : 0 < ε) (hH : H = ∑' y : {y : hexSubmodule // y ≠ 0},
      gaussianPot 1 ((1 - 2 * M / rStar) * ‖(y.1 : EuclideanSpace ℝ (Fin 2))‖))
    (hK_tail : H - ∑ y ∈ K,
      gaussianPot 1 ((1 - 2 * M / rStar) * ‖(y.1 : EuclideanSpace ℝ (Fin 2))‖) ≤ ε / 4)
    (hD_ge : ∀ y ∈ K, ‖(y.1 : EuclideanSpace ℝ (Fin 2))‖ + 2 * M < D)
    (hMD : M < D) (hr12 : r₁ + D < r₂ - D) (hr₂_gt : M < r₂)
    (hagree : ∀ a : hexSubmodule, r₁ ≤ ‖(a : EuclideanSpace ℝ (Fin 2))‖ →
      ‖(a : EuclideanSpace ℝ (Fin 2))‖ < r₂ → q₁ a = q₂ a) :
    |(ballEnergy (gaussianPot 1) (perturbedLattice q₁) r₂).toReal -
      (ballEnergy (gaussianPot 1) (perturbedLattice q₂) r₂).toReal| ≤
      ε / 4 + 4 * H * (1 - (((hexBallFinset' (r₂ - D)).card : ℝ) -
        ((hexBallFinset' (r₁ + D)).card : ℝ)) / ((hexBallFinset' (r₂ + M)).card : ℝ)) := by
  classical
  have hc_pos : 0 < 1 - 2 * M / rStar := by rw [sub_pos, div_lt_one rStar_pos]; linarith
  let h : {y : hexSubmodule // y ≠ 0} → ℝ :=
    fun y ↦ gaussianPot 1 ((1 - 2 * M / rStar) * ‖(y.1 : EuclideanSpace ℝ (Fin 2))‖)
  have hh_sum : Summable h :=
    (summable_gaussianPot_hexSubmodule one_pos hc_pos).subtype (fun x : hexSubmodule ↦ x ≠ 0)
  have hh_nn : ∀ y, 0 ≤ h y := fun _ ↦ by dsimp only [h]; rw [gaussianPot_def]; positivity
  have hH_nn : 0 ≤ H := hH ▸ tsum_nonneg hh_nn
  have hanti : AntitoneOn (gaussianPot 1) (Set.Ioi 0) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    rw [gaussianPot_def, gaussianPot_def]
    exact Real.exp_le_exp.mpr (by
      have hsq : r₁ ^ 2 ≤ r₂ ^ 2 :=
        sq_le_sq' (by linarith [Set.mem_Ioi.mp hr₁, Set.mem_Ioi.mp hr₂]) hle
      nlinarith [Real.pi_pos])
  obtain ⟨_, hpos1, hball1⟩ := ballEnergy_eq_preBall (gaussianPot 1) hM_lt hq₁ hr₂_gt
  obtain ⟨_, hpos2, hball2⟩ := ballEnergy_eq_preBall (gaussianPot 1) hM_lt hq₂ hr₂_gt
  rw [hball1, hball2, EReal.toReal_coe, EReal.toReal_coe]
  let B₁ := preBall q₁ M r₂; let B₂ := preBall q₂ M r₂
  let Good : Finset hexSubmodule := hexBallFinset' (r₂ - D) \ hexBallFinset' (r₁ + D)
  have hsub_ball : hexBallFinset' (r₁ + D) ⊆ hexBallFinset' (r₂ - D) := fun a ha ↦
    mem_hexBallFinset'.mpr (lt_trans (mem_hexBallFinset'.mp ha) hr12)
  have hGood_card : (Good.card : ℝ) =
      ((hexBallFinset' (r₂ - D)).card : ℝ) - ((hexBallFinset' (r₁ + D)).card : ℝ) := by
    have hnat : Good.card = (hexBallFinset' (r₂ - D)).card - (hexBallFinset' (r₁ + D)).card := by
      dsimp only [Good]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_ball]
    rw [hnat, Nat.cast_sub (Finset.card_le_card hsub_ball)]
  have hGood_sub : ∀ {q : hexSubmodule → EuclideanSpace ℝ (Fin 2)},
      (∀ x, ‖q x‖ ≤ M) → Good ⊆ preBall q M r₂ := fun {q} hq a ha ↦ by
    have hlt := mem_hexBallFinset'.mp (Finset.mem_sdiff.mp ha).1
    exact (mem_preBall hq).mpr (lt_of_le_of_lt (norm_add_le _ _) (by linarith [hq a]))
  have hB_sub : ∀ {q : hexSubmodule → EuclideanSpace ℝ (Fin 2)},
      (∀ x, ‖q x‖ ≤ M) → preBall q M r₂ ⊆ hexBallFinset' (r₂ + M) := fun {q} hq a ha ↦ by
    have hlt := (mem_preBall hq).mp ha
    have htri := norm_sub_le ((a : EuclideanSpace ℝ (Fin 2)) + q a) (q a)
    rw [add_sub_cancel_right] at htri
    exact mem_hexBallFinset'.mpr (by linarith [hq a])
  let S : (hexSubmodule → EuclideanSpace ℝ (Fin 2)) → Finset hexSubmodule → hexSubmodule → ℝ :=
    fun q B a ↦ ∑ b ∈ B.erase a,
      gaussianPot 1 (dist ((a : EuclideanSpace ℝ (Fin 2)) + q a)
        ((b : EuclideanSpace ℝ (Fin 2)) + q b))
  have hS_bounds : ∀ {q : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hq : ∀ x, ‖q x‖ ≤ M)
      (a : hexSubmodule), 0 ≤ S q (preBall q M r₂) a ∧ S q (preBall q M r₂) a ≤ H :=
      fun {q} hq a ↦ by
    refine ⟨Finset.sum_nonneg fun _ _ ↦ by rw [gaussianPot_def]; positivity, ?_⟩
    let T : Finset {y : hexSubmodule // y ≠ 0} := ((preBall q M r₂).erase a).attach.map
      ⟨fun b ↦ ⟨b.1 - a, sub_ne_zero.mpr (Finset.ne_of_mem_erase b.2)⟩,
        fun _ _ hEq ↦ Subtype.ext (sub_left_inj.mp (congrArg Subtype.val hEq))⟩
    have hrew : S q (preBall q M r₂) a = ∑ y ∈ T,
        gaussianPot 1 ‖(y.1 : EuclideanSpace ℝ (Fin 2)) + (q (a + y.1) - q a)‖ := by
      dsimp only [S, T]; rw [Finset.sum_map, ← Finset.sum_attach ((preBall q M r₂).erase a)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; congr 1
      change dist ((a : EuclideanSpace ℝ (Fin 2)) + q a)
          ((b.1 : EuclideanSpace ℝ (Fin 2)) + q b.1) =
        ‖((b.1 - a : hexSubmodule) : EuclideanSpace ℝ (Fin 2)) + (q (a + (b.1 - a)) - q a)‖
      rw [dist_comm, dist_eq_norm, Submodule.coe_sub, add_sub_cancel]; congr 1; abel
    rw [hrew, hH]
    refine (Finset.sum_le_sum fun y _ ↦ ?_).trans (hh_sum.sum_le_tsum T fun y _ ↦ hh_nn y)
    obtain ⟨h1, h2, _⟩ := norm_add_diff_bounds' hM_lt hq a y.2
    exact hanti h1 (lt_of_lt_of_le h1 h2) h2
  have hS_close : ∀ a ∈ Good, |S q₁ B₁ a - S q₂ B₂ a| ≤ ε / 4 := fun a ha ↦ by
    rcases Finset.mem_sdiff.mp ha with ⟨ha_hi, ha_lo⟩
    have ha_lt : ‖(a : EuclideanSpace ℝ (Fin 2))‖ < r₂ - D := mem_hexBallFinset'.mp ha_hi
    have ha_ge : r₁ + D ≤ ‖(a : EuclideanSpace ℝ (Fin 2))‖ :=
      not_lt.mp (mt mem_hexBallFinset'.mpr ha_lo)
    have hD_nn : 0 ≤ D := by linarith [(norm_nonneg (q₁ 0)).trans (hq₁ 0)]
    have hqa : q₁ a = q₂ a := hagree a (by linarith) (by linarith)
    let emb : {y : hexSubmodule // y ≠ 0} ↪ hexSubmodule :=
      ⟨fun y ↦ a + y.1, fun _ _ hEq ↦ Subtype.ext (add_left_cancel hEq)⟩
    have hK_sub : ∀ {q : hexSubmodule → EuclideanSpace ℝ (Fin 2)},
        (∀ x, ‖q x‖ ≤ M) → K.map emb ⊆ (preBall q M r₂).erase a := fun {q} hq b hb ↦ by
      rcases Finset.mem_map.mp hb with ⟨y, hyK, rfl⟩
      refine Finset.mem_erase.mpr ⟨fun hEq ↦ y.2 (add_eq_left.mp hEq), (mem_preBall hq).mpr ?_⟩
      change ‖((a + y.1 : hexSubmodule) : EuclideanSpace ℝ (Fin 2)) + q (a + y.1)‖ < r₂
      rw [Submodule.coe_add]
      have h1 := norm_add_le ((a : EuclideanSpace ℝ (Fin 2)) +
        (y.1 : EuclideanSpace ℝ (Fin 2))) (q (a + y.1))
      have h2 := norm_add_le (a : EuclideanSpace ℝ (Fin 2)) (y.1 : EuclideanSpace ℝ (Fin 2))
      linarith [hD_ge y hyK, hq (a + y.1), (norm_nonneg (q₁ 0)).trans (hq₁ 0)]
    have hK_eq : ∑ b ∈ K.map emb,
          gaussianPot 1 (dist ((a : EuclideanSpace ℝ (Fin 2)) + q₁ a)
            ((b : EuclideanSpace ℝ (Fin 2)) + q₁ b)) =
        ∑ b ∈ K.map emb,
          gaussianPot 1 (dist ((a : EuclideanSpace ℝ (Fin 2)) + q₂ a)
            ((b : EuclideanSpace ℝ (Fin 2)) + q₂ b)) := by
      rw [Finset.sum_map, Finset.sum_map]
      refine Finset.sum_congr rfl fun y hyK ↦ ?_
      have htri1 := norm_sub_le ((a : EuclideanSpace ℝ (Fin 2)) + (y.1 : EuclideanSpace ℝ (Fin 2)))
        (y.1 : EuclideanSpace ℝ (Fin 2))
      rw [add_sub_cancel_right] at htri1
      have htri2 := norm_add_le (a : EuclideanSpace ℝ (Fin 2)) (y.1 : EuclideanSpace ℝ (Fin 2))
      have hM0 : 0 ≤ M := (norm_nonneg (q₁ 0)).trans (hq₁ 0)
      have hqay : q₁ (a + y.1) = q₂ (a + y.1) := hagree (a + y.1)
        (by rw [Submodule.coe_add]; linarith [hD_ge y hyK])
        (by rw [Submodule.coe_add]; linarith [hD_ge y hyK])
      change gaussianPot 1 (dist _ (_ + q₁ (a + y.1))) = gaussianPot 1 (dist _ (_ + q₂ (a + y.1)))
      rw [hqa, hqay]
    have htail_bound : ∀ {q : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hq : ∀ x, ‖q x‖ ≤ M),
        0 ≤ S q (preBall q M r₂) a - ∑ b ∈ K.map emb,
          gaussianPot 1 (dist ((a : EuclideanSpace ℝ (Fin 2)) + q a)
            ((b : EuclideanSpace ℝ (Fin 2)) + q b)) ∧
        S q (preBall q M r₂) a - ∑ b ∈ K.map emb,
          gaussianPot 1 (dist ((a : EuclideanSpace ℝ (Fin 2)) + q a)
            ((b : EuclideanSpace ℝ (Fin 2)) + q b)) ≤ ε / 4 := fun {q} hq ↦ by
      have hdiff_eq : S q (preBall q M r₂) a - ∑ b ∈ K.map emb,
            gaussianPot 1 (dist ((a : EuclideanSpace ℝ (Fin 2)) + q a)
              ((b : EuclideanSpace ℝ (Fin 2)) + q b)) =
          ∑ b ∈ (preBall q M r₂).erase a \ K.map emb,
            gaussianPot 1 (dist ((a : EuclideanSpace ℝ (Fin 2)) + q a)
              ((b : EuclideanSpace ℝ (Fin 2)) + q b)) := by
        dsimp only [S]
        have := Finset.sum_sdiff (hK_sub hq) (f := fun b : hexSubmodule ↦
          gaussianPot 1 (dist ((a : EuclideanSpace ℝ (Fin 2)) + q a)
            ((b : EuclideanSpace ℝ (Fin 2)) + q b)))
        linarith
      rw [hdiff_eq]
      refine ⟨Finset.sum_nonneg fun _ _ ↦ by rw [gaussianPot_def]; positivity, ?_⟩
      let T : Finset {y : hexSubmodule // y ≠ 0} :=
        (((preBall q M r₂).erase a) \ K.map emb).attach.map
          ⟨fun b ↦ ⟨b.1 - a, sub_ne_zero.mpr (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp b.2).1)⟩,
            fun _ _ hEq ↦ Subtype.ext (sub_left_inj.mp (congrArg Subtype.val hEq))⟩
      have hdisj : Disjoint T K := Finset.disjoint_left.mpr fun y hyT hyK ↦ by
        rcases Finset.mem_map.mp hyT with ⟨⟨b, hb⟩, _, hEq⟩
        have hb_eq : b = a + y.1 := by
          have : b - a = y.1 := congrArg Subtype.val hEq; rw [← this]; abel
        exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_map.mpr ⟨y, hyK, hb_eq.symm⟩)
      have hrew : ∑ b ∈ (preBall q M r₂).erase a \ K.map emb,
            gaussianPot 1 (dist ((a : EuclideanSpace ℝ (Fin 2)) + q a)
              ((b : EuclideanSpace ℝ (Fin 2)) + q b)) =
          ∑ y ∈ T, gaussianPot 1 ‖(y.1 : EuclideanSpace ℝ (Fin 2)) + (q (a + y.1) - q a)‖ := by
        dsimp only [T]
        rw [Finset.sum_map, ← Finset.sum_attach ((preBall q M r₂).erase a \ K.map emb)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_; congr 1
        change dist ((a : EuclideanSpace ℝ (Fin 2)) + q a)
            ((b.1 : EuclideanSpace ℝ (Fin 2)) + q b.1) =
          ‖((b.1 - a : hexSubmodule) : EuclideanSpace ℝ (Fin 2)) + (q (a + (b.1 - a)) - q a)‖
        rw [dist_comm, dist_eq_norm, Submodule.coe_sub, add_sub_cancel]; congr 1; abel
      rw [hrew]
      have hle1 : ∑ y ∈ T, gaussianPot 1 ‖(y.1 : EuclideanSpace ℝ (Fin 2)) + (q (a + y.1) - q a)‖ ≤
          ∑ y ∈ T, h y := Finset.sum_le_sum fun y _ ↦ by
        obtain ⟨h1, h2, _⟩ := norm_add_diff_bounds' hM_lt hq a y.2
        exact hanti h1 (lt_of_lt_of_le h1 h2) h2
      have hle2 : ∑ y ∈ T, h y + ∑ y ∈ K, h y ≤ H := by
        rw [← Finset.sum_union hdisj, hH]; exact hh_sum.sum_le_tsum _ fun y _ ↦ hh_nn y
      linarith
    obtain ⟨h1a, h1b⟩ := htail_bound hq₁
    obtain ⟨h2a, h2b⟩ := htail_bound hq₂
    rw [abs_le]; constructor <;> linarith
  -- Combine Good-part comparison with boundary cardinality ratios
  let N₁ : ℝ := (B₁.card : ℝ); let N₂ : ℝ := (B₂.card : ℝ)
  let G : ℝ := (Good.card : ℝ); let U : ℝ := ((hexBallFinset' (r₂ + M)).card : ℝ)
  have hN1_pos : 0 < N₁ := Nat.cast_pos.mpr hpos1
  have hN2_pos : 0 < N₂ := Nat.cast_pos.mpr hpos2
  have hG_le_N1 : G ≤ N₁ := Nat.cast_le.mpr (Finset.card_le_card (hGood_sub hq₁))
  have hG_le_N2 : G ≤ N₂ := Nat.cast_le.mpr (Finset.card_le_card (hGood_sub hq₂))
  have hN1_le_U : N₁ ≤ U := Nat.cast_le.mpr (Finset.card_le_card (hB_sub hq₁))
  have hN2_le_U : N₂ ≤ U := Nat.cast_le.mpr (Finset.card_le_card (hB_sub hq₂))
  have hG_nn : 0 ≤ G := Nat.cast_nonneg _
  have h1_sub_le : ∀ {N : ℝ}, 0 < N → N ≤ U → 1 - G / N ≤ 1 - G / U := fun {N} hN hNU ↦ by
    have : G / U ≤ G / N := div_le_div_of_nonneg_left hG_nn hN hNU
    linarith
  have htail_avg : ∀ {q : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hq : ∀ x, ‖q x‖ ≤ M)
      (hN : 0 < ((preBall q M r₂).card : ℝ)),
      |((preBall q M r₂).card : ℝ)⁻¹ * ∑ a ∈ preBall q M r₂, S q (preBall q M r₂) a -
        ((preBall q M r₂).card : ℝ)⁻¹ * ∑ a ∈ Good, S q (preBall q M r₂) a| ≤
        (1 - G / ((preBall q M r₂).card : ℝ)) * H := fun {q} hq hN ↦ by
    have hdiff : ∑ a ∈ preBall q M r₂, S q (preBall q M r₂) a -
          ∑ a ∈ Good, S q (preBall q M r₂) a =
        ∑ a ∈ preBall q M r₂ \ Good, S q (preBall q M r₂) a := by
      have := Finset.sum_sdiff (hGood_sub hq) (f := S q (preBall q M r₂)); linarith
    rw [← mul_sub, hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN.le),
      abs_of_nonneg (Finset.sum_nonneg fun a _ ↦ (hS_bounds hq a).1)]
    have hsum_le : ∑ a ∈ preBall q M r₂ \ Good, S q (preBall q M r₂) a ≤
        (((preBall q M r₂).card : ℝ) - G) * H := by
      have hcard_sd : ((preBall q M r₂ \ Good).card : ℝ) = ((preBall q M r₂).card : ℝ) - G := by
        have hnat : (preBall q M r₂ \ Good).card = (preBall q M r₂).card - Good.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hGood_sub hq)]
        rw [hnat, Nat.cast_sub (Finset.card_le_card (hGood_sub hq))]
      calc ∑ a ∈ preBall q M r₂ \ Good, S q (preBall q M r₂) a
          ≤ ∑ _a ∈ preBall q M r₂ \ Good, H := Finset.sum_le_sum fun a _ ↦ (hS_bounds hq a).2
        _ = ((preBall q M r₂ \ Good).card : ℝ) * H := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (((preBall q M r₂).card : ℝ) - G) * H := by rw [hcard_sd]
    calc ((preBall q M r₂).card : ℝ)⁻¹ * ∑ a ∈ preBall q M r₂ \ Good, S q (preBall q M r₂) a
        ≤ ((preBall q M r₂).card : ℝ)⁻¹ * ((((preBall q M r₂).card : ℝ) - G) * H) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN.le)
      _ = (1 - G / ((preBall q M r₂).card : ℝ)) * H := by field_simp [hN.ne']
  have hmid1 : |N₁⁻¹ * ∑ a ∈ Good, S q₁ B₁ a - N₁⁻¹ * ∑ a ∈ Good, S q₂ B₂ a| ≤ ε / 4 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN1_pos.le)]
    calc N₁⁻¹ * |∑ a ∈ Good, (S q₁ B₁ a - S q₂ B₂ a)|
        ≤ N₁⁻¹ * ∑ a ∈ Good, |S q₁ B₁ a - S q₂ B₂ a| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN1_pos.le)
      _ ≤ N₁⁻¹ * ∑ _a ∈ Good, (ε / 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hS_close) (inv_nonneg.mpr hN1_pos.le)
      _ = (G / N₁) * (ε / 4) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * (ε / 4) :=
          mul_le_mul_of_nonneg_right ((div_le_one hN1_pos).mpr hG_le_N1) (by linarith)
      _ = ε / 4 := one_mul _
  have hmid2 : |N₁⁻¹ * ∑ a ∈ Good, S q₂ B₂ a - N₂⁻¹ * ∑ a ∈ Good, S q₂ B₂ a| ≤
      ((1 - G / N₁) + (1 - G / N₂)) * H := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (Finset.sum_nonneg fun a _ ↦ (hS_bounds hq₂ a).1)]
    have hsum_le : ∑ a ∈ Good, S q₂ B₂ a ≤ G * H :=
      (Finset.sum_le_sum fun a _ ↦ (hS_bounds hq₂ a).2).trans
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have habs_inv : |N₁⁻¹ - N₂⁻¹| * G ≤ (1 - G / N₁) + (1 - G / N₂) := by
      have h1 : G / N₁ ≤ 1 := (div_le_one hN1_pos).mpr hG_le_N1
      have h2 : G / N₂ ≤ 1 := (div_le_one hN2_pos).mpr hG_le_N2
      have hrew : |N₁⁻¹ - N₂⁻¹| * G = |G / N₁ - G / N₂| := by
        calc |N₁⁻¹ - N₂⁻¹| * G = |N₁⁻¹ - N₂⁻¹| * |G| := by rw [abs_of_nonneg hG_nn]
          _ = |G / N₁ - G / N₂| := by rw [← abs_mul, sub_mul, inv_mul_eq_div, inv_mul_eq_div]
      rw [hrew, abs_le]; constructor <;> linarith
    calc |N₁⁻¹ - N₂⁻¹| * ∑ a ∈ Good, S q₂ B₂ a
        ≤ |N₁⁻¹ - N₂⁻¹| * (G * H) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      _ = (|N₁⁻¹ - N₂⁻¹| * G) * H := by ring
      _ ≤ ((1 - G / N₁) + (1 - G / N₂)) * H := mul_le_mul_of_nonneg_right habs_inv hH_nn
  have htri := calc
    |N₁⁻¹ * ∑ a ∈ B₁, S q₁ B₁ a - N₂⁻¹ * ∑ a ∈ B₂, S q₂ B₂ a|
        ≤ |N₁⁻¹ * ∑ a ∈ B₁, S q₁ B₁ a - N₁⁻¹ * ∑ a ∈ Good, S q₁ B₁ a| +
          |N₁⁻¹ * ∑ a ∈ Good, S q₁ B₁ a - N₁⁻¹ * ∑ a ∈ Good, S q₂ B₂ a| +
          |N₁⁻¹ * ∑ a ∈ Good, S q₂ B₂ a - N₂⁻¹ * ∑ a ∈ Good, S q₂ B₂ a| +
          |N₂⁻¹ * ∑ a ∈ Good, S q₂ B₂ a - N₂⁻¹ * ∑ a ∈ B₂, S q₂ B₂ a| := by
          have h1 := abs_sub_le (N₁⁻¹ * ∑ a ∈ B₁, S q₁ B₁ a)
            (N₁⁻¹ * ∑ a ∈ Good, S q₁ B₁ a) (N₂⁻¹ * ∑ a ∈ B₂, S q₂ B₂ a)
          have h2 := abs_sub_le (N₁⁻¹ * ∑ a ∈ Good, S q₁ B₁ a)
            (N₁⁻¹ * ∑ a ∈ Good, S q₂ B₂ a) (N₂⁻¹ * ∑ a ∈ B₂, S q₂ B₂ a)
          have h3 := abs_sub_le (N₁⁻¹ * ∑ a ∈ Good, S q₂ B₂ a)
            (N₂⁻¹ * ∑ a ∈ Good, S q₂ B₂ a) (N₂⁻¹ * ∑ a ∈ B₂, S q₂ B₂ a)
          linarith
      _ ≤ (1 - G / N₁) * H + ε / 4 + ((1 - G / N₁) + (1 - G / N₂)) * H +
          (1 - G / N₂) * H := by
          have h4 := htail_avg hq₂ hN2_pos; rw [abs_sub_comm] at h4
          linarith [htail_avg hq₁ hN1_pos, hmid1, hmid2, h4]
      _ ≤ ε / 4 + 4 * H * (1 - G / U) := by
          nlinarith [h1_sub_le hN1_pos hN1_le_U, h1_sub_le hN2_pos hN2_le_U]
  simpa only [G, U, hGood_card] using htri

/-- Counterexample to the folklore limit-existence assertion in Appendix A: there exists a
bounded perturbation `p` with `‖p x‖ ≤ r_* / 20` for all `x ∈ A₂` such that the finite-ball
energies `ballEnergy (gaussianPot 1) (A₂ + p) r` have no limit in `EReal` as `r → ∞`. -/
theorem appendixA_lim_exists_counterexample :
    ∃ p : hexSubmodule → EuclideanSpace ℝ (Fin 2),
      (∀ x : hexSubmodule, ‖p x‖ ≤ rStar / 20) ∧
      ¬ ∃ L : EReal, Tendsto (ballEnergy (gaussianPot 1) (perturbedLattice p)) atTop (𝓝 L) := by
  classical
  obtain ⟨p₁, hp₁_per, hp₁_le, hE_lt⟩ := exists_periodic_gaussianEnergy_gt
  let M : ℝ := rStar / 20
  have hM_lt : M < rStar / 2 := by dsimp only [M]; linarith [rStar_pos]
  have hM_pos : 0 < M := by dsimp only [M]; positivity [rStar_pos]
  have hp0_le : ∀ x : hexSubmodule, ‖(0 : hexSubmodule → EuclideanSpace ℝ (Fin 2)) x‖ ≤ M :=
    fun _ ↦ by simp [hM_pos.le]
  let E₀ : ℝ := (gaussianEnergy 1 (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal
  let E₁ : ℝ := (gaussianEnergy 1 (perturbedLattice p₁)).toReal
  let ε : ℝ := (E₁ - E₀) / 4
  have hε : 0 < ε := by dsimp only [ε, E₀, E₁]; linarith
  have hc_pos : 0 < 1 - 2 * M / rStar := by rw [sub_pos, div_lt_one rStar_pos]; linarith
  let h : {y : hexSubmodule // y ≠ 0} → ℝ :=
    fun y ↦ gaussianPot 1 ((1 - 2 * M / rStar) * ‖(y.1 : EuclideanSpace ℝ (Fin 2))‖)
  have hh_sum : Summable h :=
    (summable_gaussianPot_hexSubmodule one_pos hc_pos).subtype (fun x : hexSubmodule ↦ x ≠ 0)
  let H : ℝ := ∑' y, h y
  obtain ⟨K, hK_tail⟩ : ∃ K : Finset {y : hexSubmodule // y ≠ 0}, H - ∑ y ∈ K, h y ≤ ε / 4 := by
    rcases Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hh_sum.hasSum (ε / 4) (by linarith))
      with ⟨K, hK⟩
    have hd := hK K le_rfl; rw [Real.dist_eq, abs_lt] at hd; exact ⟨K, by linarith⟩
  let D : ℝ := max 1 ((K.sup (fun y ↦ ‖(y.1 : EuclideanSpace ℝ (Fin 2))‖₊) : NNReal) : ℝ) +
    2 * M + 1
  have hD_ge : ∀ y ∈ K, ‖(y.1 : EuclideanSpace ℝ (Fin 2))‖ + 2 * M < D := fun y hy ↦ by
    have hle : ‖(y.1 : EuclideanSpace ℝ (Fin 2))‖ ≤
        ((K.sup (fun x ↦ ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖₊) : NNReal) : ℝ) := by
      exact_mod_cast (Finset.le_sup (f := fun x : {x : hexSubmodule // x ≠ 0} ↦
        ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖₊) hy)
    have hmax : ((K.sup (fun x ↦ ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖₊) : NNReal) : ℝ) ≤
        max 1 ((K.sup (fun x ↦ ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖₊) : NNReal) : ℝ) :=
      le_max_right _ _
    dsimp only [D]; linarith
  have hMD : M < D := by
    have hmax : (1 : ℝ) ≤
        max 1 ((K.sup (fun x ↦ ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖₊) : NNReal) : ℝ) :=
      le_max_left _ _
    dsimp only [D]; linarith
  -- Convergence of ballEnergy for 0 and p₁
  have hanti : AntitoneOn (gaussianPot 1) (Set.Ioi 0) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    rw [gaussianPot_def, gaussianPot_def]
    exact Real.exp_le_exp.mpr (by
      have hsq : r₁ ^ 2 ≤ r₂ ^ 2 :=
        sq_le_sq' (by linarith [Set.mem_Ioi.mp hr₁, Set.mem_Ioi.mp hr₂]) hle
      nlinarith [Real.pi_pos])
  have htend0 : Tendsto (fun r ↦ (ballEnergy (gaussianPot 1) (perturbedLattice 0) r).toReal)
      atTop (𝓝 E₀) := by
    have ht := tendsto_ballEnergy_of_periodic one_pos (p := 0) (fun _ _ ↦ rfl) hM_lt hp0_le
      (fun _ _ ↦ by rw [gaussianPot_def]; positivity) hanti hh_sum
    have hE0_eq : (E₀ : EReal) = ((∑' x : {x : hexSubmodule // x ≠ 0},
        ∫ u, gaussianPot 1 ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + u‖
          ∂(relDispMeasure 1 0 x.1) : ℝ) : EReal) := by
      have h1 := configEnergy_perturbedLattice_of_periodic one_pos (p := 0) (fun _ _ ↦ rfl)
        hM_lt hp0_le (fun _ _ ↦ by rw [gaussianPot_def]; positivity) hanti hh_sum
      rw [perturbedLattice_zero, ← gaussianEnergy_def] at h1
      dsimp only [E₀]; rw [h1, EReal.toReal_coe]
    rw [← hE0_eq] at ht
    simpa only [Function.comp_def, EReal.toReal_coe] using
      (EReal.tendsto_toReal (EReal.coe_ne_top E₀) (EReal.coe_ne_bot E₀)).comp ht
  have htend1 : Tendsto (fun r ↦ (ballEnergy (gaussianPot 1) (perturbedLattice p₁) r).toReal)
      atTop (𝓝 E₁) := by
    have ht := tendsto_ballEnergy_of_periodic (by norm_num : 0 < 2) hp₁_per hM_lt hp₁_le
      (fun _ _ ↦ by rw [gaussianPot_def]; positivity) hanti hh_sum
    have hE1_eq : (E₁ : EReal) = ((∑' x : {x : hexSubmodule // x ≠ 0},
        ∫ u, gaussianPot 1 ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + u‖
          ∂(relDispMeasure 2 p₁ x.1) : ℝ) : EReal) := by
      have h1 := gaussianEnergy_perturbedLattice_of_periodic one_pos (by norm_num : 0 < 2)
        hp₁_per hM_lt hp₁_le
      dsimp only [E₁]; rw [h1, EReal.toReal_coe]
    rw [← hE1_eq] at ht
    simpa only [Function.comp_def, EReal.toReal_coe] using
      (EReal.tendsto_toReal (EReal.coe_ne_top E₁) (EReal.coe_ne_bot E₁)).comp ht
  -- Build super-growing radii R : ℕ → ℝ
  have hstep : ∀ r₁ : ℝ, ∃ r₂ : ℝ, r₁ + 2 * D + M + 1 < r₂ ∧
      |(ballEnergy (gaussianPot 1) (perturbedLattice 0) r₂).toReal - E₀| ≤ ε / 4 ∧
      |(ballEnergy (gaussianPot 1) (perturbedLattice p₁) r₂).toReal - E₁| ≤ ε / 4 ∧
      0 < ((hexBallFinset' (r₂ - D)).card : ℝ) - ((hexBallFinset' (r₁ + D)).card : ℝ) ∧
      4 * H * (1 - (((hexBallFinset' (r₂ - D)).card : ℝ) -
        ((hexBallFinset' (r₁ + D)).card : ℝ)) / ((hexBallFinset' (r₂ + M)).card : ℝ)) ≤ ε / 4 := by
    intro r₁
    have hnum : Tendsto (fun r₂ : ℝ ↦
        (((hexBallFinset' (r₂ - D)).card : ℝ) - ((hexBallFinset' (r₁ + D)).card : ℝ)) /
          (Real.pi * r₂ ^ 2)) atTop (𝓝 1) := by
      have hconst0 : Tendsto (fun r₂ : ℝ ↦
          ((hexBallFinset' (r₁ + D)).card : ℝ) / (Real.pi * r₂ ^ 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.const_mul_atTop Real.pi_pos (tendsto_pow_atTop (by decide : 2 ≠ 0)))
      have hsub := (hexBall_div_area_tendsto (-D)).sub hconst0
      rw [sub_zero] at hsub
      exact hsub.congr fun r₂ ↦ by rw [sub_div, show r₂ + -D = r₂ - D by ring]
    have hratio : Tendsto (fun r₂ : ℝ ↦
        (((hexBallFinset' (r₂ - D)).card : ℝ) - ((hexBallFinset' (r₁ + D)).card : ℝ)) /
          ((hexBallFinset' (r₂ + M)).card : ℝ)) atTop (𝓝 1) := by
      have hdiv := hnum.div (hexBall_div_area_tendsto M) one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r₂ hr₂
      exact div_div_div_cancel_right₀ (mul_pos Real.pi_pos (sq_pos_of_pos hr₂)).ne' _ _
    have herr_tend : Tendsto (fun r₂ : ℝ ↦
        4 * H * (1 - (((hexBallFinset' (r₂ - D)).card : ℝ) -
          ((hexBallFinset' (r₁ + D)).card : ℝ)) / ((hexBallFinset' (r₂ + M)).card : ℝ)))
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hratio).const_mul (4 * H)
    have hpos_ev : ∀ᶠ r₂ in atTop,
        0 < ((hexBallFinset' (r₂ - D)).card : ℝ) - ((hexBallFinset' (r₁ + D)).card : ℝ) := by
      filter_upwards [hnum.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        eventually_gt_atTop (0 : ℝ)] with r₂ h1 h2
      exact (div_pos_iff_of_pos_right (mul_pos Real.pi_pos (sq_pos_of_pos h2))).mp h1
    have h0_ev : ∀ᶠ r₂ in atTop,
        |(ballEnergy (gaussianPot 1) (perturbedLattice 0) r₂).toReal - E₀| ≤ ε / 4 :=
      (Metric.tendsto_nhds.mp htend0 (ε / 4) (by linarith)).mono fun r₂ hr₂ ↦ by
        rw [Real.dist_eq] at hr₂; exact hr₂.le
    have h1_ev : ∀ᶠ r₂ in atTop,
        |(ballEnergy (gaussianPot 1) (perturbedLattice p₁) r₂).toReal - E₁| ≤ ε / 4 :=
      (Metric.tendsto_nhds.mp htend1 (ε / 4) (by linarith)).mono fun r₂ hr₂ ↦ by
        rw [Real.dist_eq] at hr₂; exact hr₂.le
    have herr_ev : ∀ᶠ r₂ in atTop,
        4 * H * (1 - (((hexBallFinset' (r₂ - D)).card : ℝ) -
          ((hexBallFinset' (r₁ + D)).card : ℝ)) / ((hexBallFinset' (r₂ + M)).card : ℝ)) ≤ ε / 4 :=
      (herr_tend.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4))).mono fun _ h ↦ h.le
    obtain ⟨r₂, hr2_big, h0, h1, hp, he⟩ :=
      ((eventually_gt_atTop (r₁ + 2 * D + M + 1)).and
        (h0_ev.and (h1_ev.and (hpos_ev.and herr_ev)))).exists
    exact ⟨r₂, hr2_big, h0, h1, hp, he⟩
  let nextR : ℝ → ℝ := fun r₁ ↦ Classical.choose (hstep r₁)
  have hnextR : ∀ r₁ : ℝ, r₁ + 2 * D + M + 1 < nextR r₁ ∧
      |(ballEnergy (gaussianPot 1) (perturbedLattice 0) (nextR r₁)).toReal - E₀| ≤ ε / 4 ∧
      |(ballEnergy (gaussianPot 1) (perturbedLattice p₁) (nextR r₁)).toReal - E₁| ≤ ε / 4 ∧
      0 < ((hexBallFinset' (nextR r₁ - D)).card : ℝ) - ((hexBallFinset' (r₁ + D)).card : ℝ) ∧
      4 * H * (1 - (((hexBallFinset' (nextR r₁ - D)).card : ℝ) -
        ((hexBallFinset' (r₁ + D)).card : ℝ)) / ((hexBallFinset' (nextR r₁ + M)).card : ℝ)) ≤
        ε / 4 := fun r₁ ↦ Classical.choose_spec (hstep r₁)
  let R : ℕ → ℝ := Nat.rec 0 (fun _ r ↦ nextR r)
  have hR_succ : ∀ n : ℕ, R (n + 1) = nextR (R n) := fun _ ↦ rfl
  have hR_step : ∀ n : ℕ, R n + 1 < R (n + 1) := fun n ↦ by
    rw [hR_succ]; linarith [(hnextR (R n)).1]
  have hR_strict : StrictMono R := strictMono_nat_of_lt_succ fun n ↦ by linarith [hR_step n]
  have hR_ge_nat : ∀ n : ℕ, (n : ℝ) ≤ R n := fun n ↦ by
    induction n with
    | zero => simp [R]
    | succ k ih => push_cast; linarith [hR_step k]
  let p : hexSubmodule → EuclideanSpace ℝ (Fin 2) := fun x ↦
    if ∃ k : ℕ, R (2 * k + 1) ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖ ∧
      ‖(x : EuclideanSpace ℝ (Fin 2))‖ < R (2 * k + 2) then p₁ x else 0
  have hp_le : ∀ x : hexSubmodule, ‖p x‖ ≤ M := fun x ↦ by
    dsimp only [p]; split_ifs
    · exact hp₁_le x
    · simp [hM_pos.le]
  refine ⟨p, hp_le, fun ⟨L, hL⟩ ↦ ?_⟩
  have hagree0 : ∀ k : ℕ, ∀ a : hexSubmodule,
      R (2 * k) ≤ ‖(a : EuclideanSpace ℝ (Fin 2))‖ →
      ‖(a : EuclideanSpace ℝ (Fin 2))‖ < R (2 * k + 1) →
      p a = (0 : hexSubmodule → EuclideanSpace ℝ (Fin 2)) a := fun k a hlo hhi ↦ by
    dsimp only [p]; split_ifs with hex
    · exfalso; rcases hex with ⟨j, hj1, hj2⟩
      rcases lt_or_ge j k with hlt | hge
      · have : R (2 * j + 2) ≤ R (2 * k) := hR_strict.monotone (show 2 * j + 2 ≤ 2 * k by omega)
        linarith
      · have : R (2 * k + 1) ≤ R (2 * j + 1) :=
          hR_strict.monotone (show 2 * k + 1 ≤ 2 * j + 1 by omega)
        linarith
    · rfl
  have hagree1 : ∀ k : ℕ, ∀ a : hexSubmodule,
      R (2 * k + 1) ≤ ‖(a : EuclideanSpace ℝ (Fin 2))‖ →
      ‖(a : EuclideanSpace ℝ (Fin 2))‖ < R (2 * k + 2) → p a = p₁ a := fun k a hlo hhi ↦ by
    dsimp only [p]; exact ite_eq_left_iff.mpr fun h ↦ (h ⟨k, hlo, hhi⟩).elim
  have hR_even_le : ∀ k : ℕ,
      ballEnergy (gaussianPot 1) (perturbedLattice p) (R (2 * k + 1)) ≤
        ((E₀ + 3 * ε / 4 : ℝ) : EReal) := fun k ↦ by
    have hsp := hnextR (R (2 * k))
    have hR0 : 0 ≤ R (2 * k) := by linarith [hR_ge_nat (2 * k), Nat.cast_nonneg (α := ℝ) (2 * k)]
    have hgtM : M < R (2 * k + 1) := by rw [hR_succ]; linarith [hsp.1]
    have hcl := ballEnergy_close_of_agree_on_annulus hM_lt hp_le hp0_le hε rfl hK_tail hD_ge hMD
      (by rw [hR_succ]; linarith [hsp.1]) hgtM (hagree0 k)
    obtain ⟨_, _, hball_p⟩ := ballEnergy_eq_preBall (gaussianPot 1) hM_lt hp_le hgtM
    rw [hball_p, EReal.coe_le_coe_iff]
    rw [hball_p, EReal.toReal_coe] at hcl
    have h1 := (abs_le.mp hcl).2
    have h2 := (abs_le.mp hsp.2.1).2
    linarith [hsp.2.2.2.2]
  have hR_odd_ge : ∀ k : ℕ,
      ((E₁ - 3 * ε / 4 : ℝ) : EReal) ≤
        ballEnergy (gaussianPot 1) (perturbedLattice p) (R (2 * k + 2)) := fun k ↦ by
    have hsp := hnextR (R (2 * k + 1))
    have hR0 : 0 ≤ R (2 * k + 1) := by
      linarith [hR_ge_nat (2 * k + 1), Nat.cast_nonneg (α := ℝ) (2 * k + 1)]
    have hR2 : R (2 * k + 2) = nextR (R (2 * k + 1)) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, hR_succ]
    have hgtM : M < R (2 * k + 2) := by rw [hR2]; linarith [hsp.1]
    have hcl := ballEnergy_close_of_agree_on_annulus hM_lt hp_le hp₁_le hε rfl hK_tail hD_ge hMD
      (by rw [hR2]; linarith [hsp.1]) hgtM (hagree1 k)
    obtain ⟨_, _, hball_p⟩ := ballEnergy_eq_preBall (gaussianPot 1) hM_lt hp_le hgtM
    rw [hball_p, EReal.coe_le_coe_iff]
    rw [hball_p, EReal.toReal_coe] at hcl
    have h1 := (abs_le.mp hcl).1
    have h2 := (abs_le.mp hsp.2.2.1).1
    linarith [hsp.2.2.2.2]
  have ht_odd : Tendsto (fun k : ℕ ↦ R (2 * k + 1)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil b, fun k hk ↦
      (Nat.le_ceil b).trans (le_trans (by exact_mod_cast (by omega : Nat.ceil b ≤ 2 * k + 1))
        (hR_ge_nat (2 * k + 1)))⟩
  have ht_even : Tendsto (fun k : ℕ ↦ R (2 * k + 2)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil b, fun k hk ↦
      (Nat.le_ceil b).trans (le_trans (by exact_mod_cast (by omega : Nat.ceil b ≤ 2 * k + 2))
        (hR_ge_nat (2 * k + 2)))⟩
  have hL_le : L ≤ ((E₀ + 3 * ε / 4 : ℝ) : EReal) :=
    le_of_tendsto (hL.comp ht_odd) (Eventually.of_forall hR_even_le)
  have hL_ge : ((E₁ - 3 * ε / 4 : ℝ) : EReal) ≤ L :=
    ge_of_tendsto (hL.comp ht_even) (Eventually.of_forall hR_odd_ge)
  have hcontra := EReal.coe_le_coe_iff.mp (hL_ge.trans hL_le)
  dsimp only [ε] at hcontra; linarith

end PeriodicApproximationAndCounterexample

end Papers.arxiv_2511_03353
