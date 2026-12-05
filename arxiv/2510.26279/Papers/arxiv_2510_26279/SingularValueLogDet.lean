module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuying Li, Yajun Wang, Zhuxian Lian, Wen
   Chen, "Efficient Spectral Efficiency Maximization Design for IRS-aided MIMO Systems",
   arXiv:2510.26279 (v1), https://arxiv.org/abs/2510.26279v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_26279/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Singular-Value Spectral Bridges and Weyl Log-Majorization

This module provides standalone proofs under standard Lean axioms (without `PaperLib`
dependencies) of the spectral singular-value identifications and Weyl/Yue multiplicative
singular-value rearrangement inequality needed by `Papers/arxiv_2510_26279/TruncatedSvd.lean`.

## Main declarations

* `Papers.arxiv_2510_26279.posSemidef_singularValues_toEuclideanLin_eq_eigenvalues₀`: singular
  values of a positive-semidefinite matrix agree with its decreasing eigenvalue enumeration.
* `Papers.arxiv_2510_26279.singularValues_conjTranspose_mul_self`: singular values of `Aᴴ * A`
  equal the squared singular values of `A`.
* `Papers.arxiv_2510_26279.sum_map_singularValues_mul_le`: Weyl/Yue multiplicative
  singular-value rearrangement inequality for matrix products `A * B`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_26279

open Matrix
open scoped ComplexOrder

section Helpers

open Finset Filter Module
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

private lemma prod_filter_val_lt_eq_prod_castLE {M : Type*} [CommMonoid M] {n k : ℕ} (hk : k ≤ n)
    (v : Fin n → M) : (∏ j : Fin n with j.val < k, v j) = ∏ i : Fin k, v (Fin.castLE hk i) := by
  have hmap := prod_map univ (Fin.castLEEmb hk) v; simp only [Fin.castLEEmb_apply] at hmap
  rw [← hmap]; congr 1; ext j
  simp only [mem_filter, mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
  exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩

private lemma sum_map_le_of_prefixSum_le {m : ℕ} {x y : Fin m → ℝ} (hx : Antitone x)
    (hxy : ∀ k, TauCeti.prefixSum k x ≤ TauCeti.prefixSum k y) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (hφ_mono : Monotone φ) : ∑ j, φ (x j) ≤ ∑ j, φ (y j) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  set s : Fin m → ℝ := fun j ↦ derivWithin φ (Set.Ioi (x j)) (x j)
  have hs_nonneg : ∀ j, 0 ≤ s j := fun j ↦ by
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
      (hφ.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp))) ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : x j < u)
    rw [slope_def_field]; exact div_nonneg (sub_nonneg.2 (hφ_mono hu.le)) (sub_nonneg.2 hu.le)
  have hs_anti : Antitone s := fun _ _ h ↦ hφ.monotoneOn_rightDeriv (by simp) (by simp) (hx h)
  have hsubgrad : ∀ j, φ (x j) - φ (y j) ≤ s j * (x j - y j) := fun j ↦ by
    rcases lt_trichotomy (x j) (y j) with hlt | heq | hgt
    · have h1 := hφ.rightDeriv_le_slope_of_mem_interior (x := x j) (by simp) (Set.mem_univ _) hlt
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at h1; linarith
    · simp [heq]
    · have h3 := (hφ.slope_le_leftDeriv_of_mem_interior (Set.mem_univ _) (by simp) hgt).trans
        (hφ.leftDeriv_le_rightDeriv_of_mem_interior (by simp))
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hgt)] at h3; linarith
  set D : ℕ → ℝ := fun k ↦ TauCeti.prefixSum k x - TauCeti.prefixSum k y
  have habp : ∀ k (hk : k ≤ m), ∑ j : Fin m with j.val < k, s j * (D (j.val + 1) - D j.val) ≤
      (if hk0 : 0 < k then s ⟨k - 1, by omega⟩ * D k else 0) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; rw [show univ.filter (fun j : Fin m ↦ j.val < k + 1) =
        insert ⟨k, hk⟩ (univ.filter fun j : Fin m ↦ j.val < k) from by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega,
        sum_insert (by simp)]
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos; · simp [D]
      have ihk := ih (Nat.le_of_succ_le hk)
      simp only [hk_pos, ↓reduceDIte, Nat.succ_pos', Nat.add_sub_cancel] at ihk ⊢
      linarith [mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.2 (hs_anti (Fin.mk_le_mk.2 (by omega)) : s ⟨k, hk⟩ ≤ s ⟨k - 1, by omega⟩))
        (sub_nonpos.2 (hxy k))]
  have hsum_le : ∑ j : Fin m, (φ (x j) - φ (y j)) ≤ 0 :=
    calc ∑ j : Fin m, (φ (x j) - φ (y j))
        ≤ ∑ j : Fin m, s j * (x j - y j) := sum_le_sum fun j _ ↦ hsubgrad j
      _ = ∑ j : Fin m with j.val < m, s j * (D (j.val + 1) - D j.val) := by
          rw [filter_true_of_mem fun j _ ↦ j.isLt]
          exact sum_congr rfl fun j _ ↦ by
            simp only [D, TauCeti.prefixSum_succ j.isLt]; ring
      _ ≤ s ⟨m - 1, by omega⟩ * D m := by simpa [hm] using habp m le_rfl
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hs_nonneg _) (sub_nonpos.2 (hxy m))
  rw [sum_sub_distrib] at hsum_le; linarith

private lemma sum_map_le_of_prod_le {m : ℕ} {a b : Fin m → ℝ} (ha_anti : Antitone a) (ha0 : 0 ≤ a)
    (hb0 : 0 ≤ b) (hprod : ∀ k, (∏ j : Fin m with j.val < k, a j) ≤ ∏ j : Fin m with j.val < k, b j)
    {ψ : ℝ → ℝ} (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hψ_conv : ConvexOn ℝ Set.univ (fun t ↦ ψ (Real.exp t))) : ∑ j, ψ (a j) ≤ ∑ j, ψ (b j) := by
  classical
  set S : Finset (Fin m) := {j | 0 < a j}; set p : ℕ := S.card
  have hp_le : p ≤ m := (card_le_univ S).trans_eq (Fintype.card_fin m)
  have hS_eq : S = ({j : Fin m | j.val < p} : Finset (Fin m)) := by
    refine eq_of_subset_of_card_le (fun j hj ↦ ?_) (by rw [Fin.card_filter_val_lt,
      min_eq_right hp_le])
    have hcard := card_le_card (s := {i : Fin m | i.val < j.val + 1}) (t := S) fun i hi ↦ by
      simp only [S, mem_filter, mem_univ, true_and] at hj ⊢
      exact hj.trans_le (ha_anti (Fin.le_def.2 (Nat.lt_succ_iff.1 (mem_filter.1 hi).2)))
    rw [Fin.card_filter_val_lt, min_eq_right (Nat.succ_le_of_lt j.isLt)] at hcard; simp; omega
  have ha_pos : ∀ j : Fin m, j.val < p → 0 < a j := fun j hj ↦ by
    simpa [S] using (hS_eq.symm ▸ by simp [hj] : j ∈ S)
  have ha_zero : ∀ j : Fin m, ¬ j.val < p → a j = 0 := fun j hj ↦ by
    have hmem : j ∉ S := fun h ↦ by
      have h' : j ∈ ({i : Fin m | i.val < p} : Finset (Fin m)) := hS_eq ▸ h; simp [hj] at h'
    exact le_antisymm (not_lt.1 (by simpa [S] using hmem)) (ha0 j)
  have hb_pos : ∀ j : Fin m, j.val < p → 0 < b j := fun j hj ↦ by
    have hprod_b := (prod_pos fun i hi ↦ ha_pos i (mem_filter.1 hi).2).trans_le (hprod p)
    by_contra hle; linarith [prod_eq_zero (s := {i : Fin m | i.val < p}) (by simp [hj])
      (le_antisymm (not_lt.1 hle) (hb0 j))]
  have hx_anti : Antitone (fun i : Fin p ↦ Real.log (a (Fin.castLE hp_le i))) := fun _ j hij ↦
    Real.log_le_log (ha_pos _ j.isLt) (ha_anti ((Fin.castLEOrderEmb hp_le).monotone hij))
  have hxy_pref : ∀ k, TauCeti.prefixSum k (fun i : Fin p ↦ Real.log (a (Fin.castLE hp_le i))) ≤
      TauCeti.prefixSum k (fun i : Fin p ↦ Real.log (b (Fin.castLE hp_le i))) := fun k ↦ by
    have hq_le : min k p ≤ p := min_le_right k p
    rw [← TauCeti.prefixSum_min k,
      ← TauCeti.prefixSum_min k (fun i : Fin p ↦ Real.log (b (Fin.castLE hp_le i))),
      TauCeti.prefixSum_eq_sum_castLE hq_le, TauCeti.prefixSum_eq_sum_castLE hq_le]
    have hsum_eq : ∀ (v : Fin m → ℝ) (hv : ∀ j : Fin m, j.val < p → 0 < v j),
        (∑ i : Fin (min k p), Real.log (v (Fin.castLE hp_le (Fin.castLE hq_le i)))) =
          Real.log (∏ j : Fin m with j.val < min k p, v j) := fun v hv ↦ by
      rw [prod_filter_val_lt_eq_prod_castLE (hq_le.trans hp_le),
        Real.log_prod fun i _ ↦ (hv _ (i.isLt.trans_le hq_le)).ne']; rfl
    rw [hsum_eq a ha_pos, hsum_eq b hb_pos]
    exact Real.log_le_log (prod_pos fun j hj ↦ ha_pos j ((mem_filter.1 hj).2.trans_le hq_le))
      (hprod (min k p))
  have hpos_sum := sum_map_le_of_prefixSum_le hx_anti hxy_pref hψ_conv fun _ _ ht ↦
    hψ_mono (Real.exp_nonneg _) (Real.exp_nonneg _) (Real.exp_le_exp.2 ht)
  have hbij_pos : ∀ (v : Fin m → ℝ) (hv : ∀ j : Fin m, j.val < p → 0 < v j),
      (∑ i : Fin p, ψ (Real.exp (Real.log (v (Fin.castLE hp_le i))))) =
        ∑ j : Fin m with j.val < p, ψ (v j) := fun v hv ↦ by
    rw [← TauCeti.prefixSum_def, TauCeti.prefixSum_eq_sum_castLE hp_le]
    exact sum_congr rfl fun i _ ↦ by rw [Real.exp_log (hv (Fin.castLE hp_le i) i.isLt)]
  rw [hbij_pos a ha_pos, hbij_pos b hb_pos] at hpos_sum
  rw [← sum_filter_add_sum_filter_not univ (fun j : Fin m ↦ j.val < p) (fun j ↦ ψ (a j)),
    ← sum_filter_add_sum_filter_not univ (fun j : Fin m ↦ j.val < p) (fun j ↦ ψ (b j))]
  exact add_le_add hpos_sum (sum_le_sum fun j hj ↦ ha_zero j (mem_filter.1 hj).2 ▸
    hψ_mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (hb0 j)) (hb0 j))

private lemma normDet_eq_prod_singularValue {𝕜 U V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [FiniteDimensional 𝕜 U]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (A : U →L[𝕜] V) :
    (A : U →ₗ[𝕜] V).normDet = ∏ i ∈ Finset.range (finrank 𝕜 U), (A.singularValue i : ℝ) := by
  set W : Submodule 𝕜 V := LinearMap.range (A : U →ₗ[𝕜] V)
  have h2 : A.rangeRestrict = W.orthogonalProjectionOnto ∘L A := by
    ext x; change A x = W.starProjection (A x)
    exact (W.starProjection_eq_self_iff.2 (LinearMap.mem_range_self (A : U →ₗ[𝕜] V) x)).symm
  have hsv : ∀ n, A.rangeRestrict.singularValue n = A.singularValue n := fun n ↦ by
    refine le_antisymm ?_ ?_
    · rw [← one_mul (A.singularValue n), h2]
      exact (ContinuousLinearMap.singularValue_comp_le_left W.orthogonalProjectionOnto A n).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Submodule.orthogonalProjectionOnto_norm_le W)
          zero_le)
    · rw [← one_mul (A.rangeRestrict.singularValue n)]
      exact (ContinuousLinearMap.singularValue_comp_le_left W.subtypeL A.rangeRestrict n).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast W.norm_subtypeL_le) zero_le)
  rw [← LinearMap.normDet_codRestrict fun x ↦ LinearMap.mem_range_self (A : U →ₗ[𝕜] V) x,
    LinearMap.normDet_eq_prod_singularValues]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have heq := A.rangeRestrict.singularValue_eq_linearMap_singularValues i
  rw [ContinuousLinearMap.toLinearMap_rangeRestrict] at heq; rw [← heq, hsv i]

private lemma prod_singularValue_comp_le {𝕜 E F G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    (S : F →L[𝕜] G) (T : E →L[𝕜] F) (k : ℕ) :
    ∏ j ∈ Finset.range k, (S ∘L T).singularValue j ≤
      ∏ j ∈ Finset.range k, (S.singularValue j * T.singularValue j) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
  set ST : E →L[𝕜] G := S ∘L T
  rcases eq_or_lt_of_le (zero_le : 0 ≤ ST.singularValue (k - 1)) with hzero | hpos
  · exact (Finset.prod_eq_zero (Finset.mem_range.2 (Nat.sub_lt hk zero_lt_one)) hzero.symm).trans_le
      zero_le
  · rw [← NNReal.coe_le_coe]; push_cast
    suffices ∀ δ : ℝ, 0 < δ → δ < (ST.singularValue (k - 1) : ℝ) →
        ∏ j ∈ Finset.range k, ((ST.singularValue j : ℝ) - δ) ≤
          ∏ j ∈ Finset.range k, ((S.singularValue j : ℝ) * (T.singularValue j : ℝ)) by
      have hcont : Continuous
          (fun δ : ℝ ↦ ∏ j ∈ Finset.range k, ((ST.singularValue j : ℝ) - δ)) := by fun_prop
      refine le_of_tendsto
        (by simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
      filter_upwards [Ioo_mem_nhdsGT (by exact_mod_cast hpos : (0 : ℝ) < ST.singularValue (k - 1))]
        with δ hδ using this δ hδ.1 hδ.2
    intro δ hδ hδ_lt
    obtain ⟨V₀, _, hV₀⟩ := (TauCeti.HasMinMaxLowerBound.of_completeSpace (𝕜 := 𝕜) (E := E)
      (F := G)).exists_singularValue_le_compression ST k hδ
    set W₀ : Submodule 𝕜 G := V₀.map (ST : E →ₗ[𝕜] G)
    set C₀ : V₀ →L[𝕜] W₀ := W₀.orthogonalProjectionOnto.comp (ST.comp V₀.subtypeL)
    set A₀ : V₀ →ₗ[𝕜] W₀ := (C₀ : V₀ →ₗ[𝕜] W₀)
    have hk_le_dim : k ≤ finrank 𝕜 V₀ := by
      by_contra! hlt
      have h0 := C₀.singularValue_eq_zero_of_rank_domain_le (n := k - 1)
        (by rw [← finrank_eq_rank]; exact_mod_cast Nat.le_sub_one_of_lt hlt)
      linarith [hV₀ (k - 1) (Nat.sub_lt hk zero_lt_one),
        show (C₀.singularValue (k - 1) : ℝ) = 0 by simp [h0]]
    set v := A₀.rightSingularBasis; set s : Finset (Fin (finrank 𝕜 V₀)) := {i | (i : ℕ) < k}
    set U : Submodule 𝕜 E := (v.spanIndices (s : Set (Fin (finrank 𝕜 V₀)))).map V₀.subtype
    have hdimU : finrank 𝕜 U = k := by
      rw [Submodule.finrank_map_subtype_eq, v.finrank_spanIndices, Fin.card_filter_val_lt,
        min_eq_right hk_le_dim]
    have : FiniteDimensional 𝕜 U := FiniteDimensional.of_finrank_pos (by omega)
    set STU : U →L[𝕜] G := ST.comp U.subtypeL
    have hSTU_sv : ∀ j < k, (ST.singularValue j : ℝ) - δ ≤ (STU.singularValue j : ℝ) :=
      fun j hj ↦ (sub_le_iff_le_add.2 (hV₀ j hj)).trans <| by
        rw [C₀.singularValue_eq_linearMap_singularValues]
        let idx : Fin (j + 1) → Fin (finrank 𝕜 V₀) := Fin.castLE (by omega)
        let w : Fin (j + 1) → U := fun i ↦ ⟨(v (idx i) : E),
          Submodule.mem_map_of_mem (v.mem_spanIndices_of_mem (by simp [s, idx]; omega))⟩
        have hw : LinearIndependent 𝕜 w := by
          refine LinearIndependent.of_comp U.subtype ?_
          rw [show U.subtype ∘ w = V₀.subtype ∘ (v ∘ idx) from rfl]
          exact (v.orthonormal.linearIndependent.comp idx (Fin.castLE_injective _)).map' _
            V₀.ker_subtype
        refine STU.le_singularValue_of_linearIndependent hw fun x hx ↦ ?_
        obtain ⟨y₀, hy₀, hyx⟩ : ∃ y₀ ∈ v.spanIndices {i | (i : ℕ) ≤ j}, (y₀ : E) = (x : E) :=
          Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ ⟨v (idx i),
              v.mem_spanIndices_of_mem (by simp [Set.mem_ofPred_eq, idx]; omega), rfl⟩)
            ⟨0, zero_mem _, rfl⟩
            (fun _ _ _ _ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩ ↦ ⟨y₁ + y₂, add_mem hy₁ hy₂, by simp [h₁, h₂]⟩)
            (fun c _ _ ⟨y, hy, h⟩ ↦ ⟨c • y, Submodule.smul_mem _ c hy, by simp [h]⟩) hx
        rw [← show ‖y₀‖ = ‖x‖ from by change ‖(y₀ : E)‖ = ‖(x : E)‖; rw [hyx]]
        exact (A₀.singularValues_mul_norm_le_norm_apply hy₀).trans (by
          change ‖W₀.orthogonalProjectionOnto (ST (y₀ : E))‖ ≤ ‖ST (x : E)‖
          have hmemW₀ : ST (y₀ : E) ∈ W₀ := Submodule.mem_map_of_mem y₀.2
          rw [W₀.norm_orthogonalProjectionOnto_apply hmemW₀, hyx])
    have hlow : ∀ j ∈ Finset.range k, 0 < (ST.singularValue j : ℝ) - δ := fun j hj ↦ by
      have hj' := Finset.mem_range.1 hj
      linarith [show (ST.singularValue (k - 1) : ℝ) ≤ ST.singularValue j by
        exact_mod_cast ST.antitone_singularValue (by omega : j ≤ k - 1)]
    have hprod_le : ∏ j ∈ Finset.range k, ((ST.singularValue j : ℝ) - δ) ≤
        (STU : U →ₗ[𝕜] G).normDet := by
      rw [normDet_eq_prod_singularValue STU, hdimU]
      exact Finset.prod_le_prod₀ (fun j hj ↦ (hlow j hj).le)
        fun j hj ↦ hSTU_sv j (Finset.mem_range.1 hj)
    have hnormDet_pos : 0 < (STU : U →ₗ[𝕜] G).normDet := (Finset.prod_pos hlow).trans_le hprod_le
    set TU : U →L[𝕜] F := T.comp U.subtypeL
    set W : Submodule 𝕜 F := LinearMap.range (TU : U →ₗ[𝕜] F)
    have : FiniteDimensional 𝕜 W := inferInstance; set SW : W →L[𝕜] G := S.comp W.subtypeL
    have hdimW : finrank 𝕜 U = finrank 𝕜 W := by
      symm; by_contra h; refine ((TU : U →ₗ[𝕜] F).normDet_eq_zero_iff_ker_ne_bot.mp
        ((TU : U →ₗ[𝕜] F).normDet_eq_zero_iff_rank_range_ne.mpr h)) ((Submodule.eq_bot_iff _).2 ?_)
      intro x hx; by_contra hx0; refine hnormDet_pos.ne'
        ((STU : U →ₗ[𝕜] G).normDet_eq_zero_iff_ker_ne_bot.mpr ((Submodule.ne_bot_iff _).2 ⟨x, ?_,
          hx0⟩))
      rw [LinearMap.mem_ker]; change S (TU x) = 0; rw [show TU x = 0 from hx, map_zero]
    have hnormDet_mul : (STU : U →ₗ[𝕜] G).normDet =
        (SW : W →ₗ[𝕜] G).normDet * (TU : U →ₗ[𝕜] F).normDet := by
      have h1 : (STU : U →ₗ[𝕜] G).normDet =
          (SW : W →ₗ[𝕜] G).normDet * (TU.rangeRestrict : U →ₗ[𝕜] W).normDet := by
        rw [show (STU : U →ₗ[𝕜] G) = (SW : W →ₗ[𝕜] G) ∘ₗ (TU.rangeRestrict : U →ₗ[𝕜] W) from rfl]
        exact LinearMap.normDet_comp_of_finrank_eq _ _ hdimW
      rwa [ContinuousLinearMap.toLinearMap_rangeRestrict,
        LinearMap.normDet_codRestrict fun x ↦ LinearMap.mem_range_self (TU : U →ₗ[𝕜] F) x] at h1
    rw [normDet_eq_prod_singularValue SW, normDet_eq_prod_singularValue TU,
      ← hdimW, hdimU, ← Finset.prod_mul_distrib] at hnormDet_mul
    refine hprod_le.trans (hnormDet_mul.le.trans
      (Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
        fun j _ ↦ mul_le_mul ?_ ?_ (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)))
    · exact (by exact_mod_cast ContinuousLinearMap.singularValue_comp_le_right S W.subtypeL j :
        (SW.singularValue j : ℝ) ≤ (S.singularValue j : ℝ) * ‖W.subtypeL‖).trans
        (mul_le_of_le_one_right (NNReal.coe_nonneg _) W.norm_subtypeL_le)
    · exact (by exact_mod_cast ContinuousLinearMap.singularValue_comp_le_right T U.subtypeL j :
        (TU.singularValue j : ℝ) ≤ (T.singularValue j : ℝ) * ‖U.subtypeL‖).trans
        (mul_le_of_le_one_right (NNReal.coe_nonneg _) U.norm_subtypeL_le)

private lemma monotoneOn_of_monotoneOn_mul_deriv {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf_mono : MonotoneOn (fun x ↦ x * deriv f x) (Set.Ioi 0)) : MonotoneOn f (Set.Ici 0) := by
  have hderiv_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ deriv f x := by
    intro x₀ hx₀; by_contra! hx₀_neg
    set c : ℝ := -(x₀ * deriv f x₀)
    have hc_pos : 0 < c := neg_pos.mpr (mul_neg_of_pos_of_neg hx₀ hx₀_neg)
    set g : ℝ → ℝ := fun t ↦ f t + c * Real.log t
    have hg_cont : ContinuousOn g (Set.Ioc 0 x₀) :=
      (hf_cont.mono fun _ ht ↦ (Set.mem_Ioc.mp ht).1.le).add
        (continuousOn_const.mul (Real.continuousOn_log.mono fun _ ht ↦ (Set.mem_Ioc.mp ht).1.ne'))
    have hg_diff : DifferentiableOn ℝ g (interior (Set.Ioc 0 x₀)) := by
      rw [interior_Ioc]; intro t ht
      exact ((hf_diff t ht.1).differentiableAt (Ioi_mem_nhds ht.1) |>.add
        ((Real.differentiableAt_log ht.1.ne').const_mul c)).differentiableWithinAt
    have hg_nonpos : ∀ t ∈ interior (Set.Ioc 0 x₀), deriv g t ≤ 0 := by
      rw [interior_Ioc]; intro t ht
      have hft := (hf_diff t ht.1).differentiableAt (Ioi_mem_nhds ht.1)
      have hdg : deriv g t = deriv f t + c * t⁻¹ :=
        (hft.hasDerivAt.add ((Real.hasDerivAt_log ht.1.ne').const_mul c)).deriv
      have hnum : t * deriv f t + c ≤ 0 := by
        dsimp [c]; linarith [hf_mono ht.1 hx₀ ht.2.le]
      rw [hdg, show deriv f t + c * t⁻¹ = (t * deriv f t + c) / t by field_simp [ht.1.ne']]
      exact div_nonpos_of_nonpos_of_nonneg hnum ht.1.le
    have hg_anti : AntitoneOn g (Set.Ioc 0 x₀) :=
      antitoneOn_of_deriv_nonpos (convex_Ioc 0 x₀) hg_cont hg_diff hg_nonpos
    have hlower : ∀ᶠ a in 𝓝[>] (0 : ℝ), f x₀ + c * Real.log x₀ - c * Real.log a ≤ f a := by
      filter_upwards [Ioo_mem_nhdsGT hx₀] with a ha
      have hga : g x₀ ≤ g a := hg_anti ⟨ha.1, ha.2.le⟩ ⟨hx₀, le_rfl⟩ ha.2.le
      dsimp [g] at hga; linarith
    have hf_lim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      (hf_cont 0 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)).mono_left
        (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hlog_lim :
        Tendsto (fun a : ℝ ↦ f x₀ + c * Real.log x₀ - c * Real.log a) (𝓝[>] (0 : ℝ)) atTop := by
      have hmul : Tendsto (fun a : ℝ ↦ c * Real.log a) (𝓝[>] (0 : ℝ)) atBot :=
        Tendsto.const_mul_atBot hc_pos Real.tendsto_log_nhdsGT_zero
      simpa [sub_eq_add_neg] using
        tendsto_const_nhds.add_atTop (tendsto_neg_atBot_atTop.comp hmul)
    obtain ⟨a, ha₁, ha₂, ha₃⟩ := (hlower.and ((hlog_lim.eventually_gt_atTop (f 0 + 1)).and
      (hf_lim.eventually_lt_const (lt_add_one (f 0))))).exists
    linarith
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont ?_ ?_
  · rwa [interior_Ici]
  · rwa [interior_Ici]

private lemma convexOn_comp_exp_of_monotoneOn_mul_deriv {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf_mono : MonotoneOn (fun x ↦ x * deriv f x) (Set.Ioi 0)) :
    ConvexOn ℝ Set.univ (fun t ↦ f (Real.exp t)) := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ f (Real.exp s)) (Real.exp t * deriv f (Real.exp t)) t := fun t ↦ by
    have hft := (hf_diff (Real.exp t) (Real.exp_pos t)).differentiableAt
      (Ioi_mem_nhds (Real.exp_pos t))
    exact (hft.hasDerivAt.comp t (Real.hasDerivAt_exp t)).congr_deriv (mul_comm _ _)
  have hdiff : Differentiable ℝ (fun s ↦ f (Real.exp s)) := fun t ↦ (hderiv t).differentiableAt
  refine MonotoneOn.convexOn_of_deriv convex_univ hdiff.continuous.continuousOn
    hdiff.differentiableOn fun s _ t _ hst ↦ ?_
  rw [(hderiv s).deriv, (hderiv t).deriv]
  exact hf_mono (Real.exp_pos s) (Real.exp_pos t) (Real.exp_le_exp.mpr hst)

end Helpers

/-- For a positive-semidefinite matrix `M`, the singular values of `M.toEuclideanLin` coincide
with the decreasing eigenvalue enumeration `hM.isHermitian.eigenvalues₀`. -/
theorem posSemidef_singularValues_toEuclideanLin_eq_eigenvalues₀ {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {M : Matrix ι ι 𝕜} (hM : M.PosSemidef)
    (i : Fin (Fintype.card ι)) :
    (Matrix.toEuclideanLin M).singularValues (i : ℕ) = hM.isHermitian.eigenvalues₀ i := by
  let T := Matrix.toEuclideanLin M
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  let e : OrthonormalBasis (Fin (Fintype.card ι)) 𝕜 (EuclideanSpace 𝕜 ι) :=
    hT.eigenvectorBasis finrank_euclideanSpace
  let μ : Fin (Fintype.card ι) → ℝ := fun k ↦ hM.isHermitian.eigenvalues₀ k ^ 2
  have hμ_anti : Antitone μ := fun _ _ hkl ↦
    pow_le_pow_left₀ (hM.eigenvalues₀_nonneg _) (hM.isHermitian.eigenvalues₀_antitone hkl) 2
  have hTadj : LinearMap.adjoint T = T := by
    change LinearMap.adjoint (Matrix.toEuclideanLin M) = Matrix.toEuclideanLin M
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.isHermitian.eq]
  have he : ∀ k, (LinearMap.adjoint T ∘ₗ T) (e k) = ((μ k : ℝ) : 𝕜) • e k := fun k ↦ by
    have hk : T (e k) = ((hM.isHermitian.eigenvalues₀ k : ℝ) : 𝕜) • e k :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace k
    rw [LinearMap.comp_apply, hTadj, hk, map_smul, hk, smul_smul, ← RCLike.ofReal_mul, ← sq]
  have hsq : T.singularValues i ^ 2 = hM.isHermitian.eigenvalues₀ i ^ 2 :=
    T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti he i
  exact (sq_eq_sq₀ (T.singularValues_nonneg i) (hM.eigenvalues₀_nonneg i)).mp hsq

/-- The singular values of the Gram matrix `Aᴴ * A` equal the squared singular values of `A`. -/
theorem singularValues_conjTranspose_mul_self {𝕜 α β : Type*} [RCLike 𝕜]
    [Fintype α] [Fintype β] [DecidableEq β] (A : Matrix α β 𝕜) (i : ℕ) :
    (Matrix.toEuclideanLin (Aᴴ * A)).singularValues i =
      (Matrix.toEuclideanLin A).singularValues i ^ 2 := by
  classical
  rcases lt_or_ge i (Fintype.card β) with hi | hi
  · have hcomp : Matrix.toEuclideanLin (Aᴴ * A) =
        LinearMap.adjoint (Matrix.toEuclideanLin A) ∘ₗ Matrix.toEuclideanLin A := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← Matrix.toLpLin_mul_same]
    rw [posSemidef_singularValues_toEuclideanLin_eq_eigenvalues₀
      (Matrix.posSemidef_conjTranspose_mul_self A) ⟨i, hi⟩]
    rw [Matrix.IsHermitian.eigenvalues₀,
      LinearMap.IsSymmetric.eigenvalues_congr hcomp
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_conjTranspose_mul_self A))
        (Matrix.toEuclideanLin A).isSymmetric_adjoint_comp_self,
      ← (Matrix.toEuclideanLin A).sq_singularValues_of_lt finrank_euclideanSpace hi]
  · have hfr : Module.finrank 𝕜 (EuclideanSpace 𝕜 β) ≤ i := by rwa [finrank_euclideanSpace]
    rw [LinearMap.singularValues_of_finrank_le _ hfr,
      LinearMap.singularValues_of_finrank_le _ hfr, sq, zero_mul]

/-- Weyl/Yue multiplicative singular-value rearrangement inequality for rectangular matrix
products `A * B` over `[RCLike 𝕜]`. -/
theorem sum_map_singularValues_mul_le {𝕜 α β γ : Type*} [RCLike 𝕜]
    [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (A : Matrix α β 𝕜) (B : Matrix β γ 𝕜) (N : ℕ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf_mono : MonotoneOn (fun x ↦ x * deriv f x) (Set.Ioi 0)) :
    ∑ i : Fin N, f ((Matrix.toEuclideanLin (A * B)).singularValues i) ≤
      ∑ i : Fin N, f ((Matrix.toEuclideanLin A).singularValues i *
        (Matrix.toEuclideanLin B).singularValues i) := by
  let S : EuclideanSpace 𝕜 β →L[𝕜] EuclideanSpace 𝕜 α :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
  let T : EuclideanSpace 𝕜 γ →L[𝕜] EuclideanSpace 𝕜 β :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)
  have hcomp : ((S ∘L T : EuclideanSpace 𝕜 γ →L[𝕜] EuclideanSpace 𝕜 α) :
      EuclideanSpace 𝕜 γ →ₗ[𝕜] EuclideanSpace 𝕜 α) = Matrix.toEuclideanLin (A * B) := by
    change Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B = Matrix.toEuclideanLin (A * B)
    exact (Matrix.toLpLin_mul_same 2 A B).symm
  have hanti : Antitone (fun i : Fin N ↦ (Matrix.toEuclideanLin (A * B)).singularValues i) := by
    intro _ _ hij
    simpa only [ContinuousLinearMap.singularValue_eq_linearMap_singularValues, hcomp, S, T,
      LinearMap.coe_toContinuousLinearMap] using
      NNReal.coe_le_coe.mpr ((S ∘L T).antitone_singularValue hij)
  have hprod : ∀ k, (∏ j : Fin N with j.val < k, (Matrix.toEuclideanLin (A * B)).singularValues j) ≤
      ∏ j : Fin N with j.val < k,
        ((Matrix.toEuclideanLin A).singularValues j *
          (Matrix.toEuclideanLin B).singularValues j) := fun k ↦ by
    have hbij : ∀ u : ℕ → ℝ,
        (∏ j : Fin N with j.val < k, u j) = ∏ j ∈ Finset.range (min k N), u j := fun u ↦ by
      rw [show (∏ j : Fin N with j.val < k, u j) = ∏ j : Fin N with j.val < min k N, u j from by
          congr 1; ext; simp [lt_min_iff],
        prod_filter_val_lt_eq_prod_castLE (min_le_right k N), ← Fin.prod_univ_eq_prod_range]
      rfl
    rw [hbij (fun j ↦ (Matrix.toEuclideanLin (A * B)).singularValues j),
      hbij (fun j ↦ (Matrix.toEuclideanLin A).singularValues j *
        (Matrix.toEuclideanLin B).singularValues j)]
    simpa only [NNReal.coe_prod, NNReal.coe_mul,
      ContinuousLinearMap.singularValue_eq_linearMap_singularValues, hcomp, S, T,
      LinearMap.coe_toContinuousLinearMap] using
      NNReal.coe_le_coe.mpr (prod_singularValue_comp_le S T (min k N))
  exact sum_map_le_of_prod_le hanti
    (fun i ↦ (Matrix.toEuclideanLin (A * B)).singularValues_nonneg i)
    (fun i ↦ mul_nonneg ((Matrix.toEuclideanLin A).singularValues_nonneg i)
      ((Matrix.toEuclideanLin B).singularValues_nonneg i)) hprod
    (monotoneOn_of_monotoneOn_mul_deriv hf_cont hf_diff hf_mono)
    (convexOn_comp_exp_of_monotoneOn_mul_deriv hf_diff hf_mono)

end Papers.arxiv_2510_26279
