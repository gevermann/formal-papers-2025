module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Monod, "Eigenfunctionals for
   positive operators", arXiv:2512.10646, https://arxiv.org/abs/2512.10646v5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10646.EigenfunctionalSet
public import Papers.arxiv_2512_10646.OrderIdeal
public import Papers.arxiv_2512_10646.WeakAlgDual

import Mathlib.Analysis.Convex.KreinMilman
import Papers.arxiv_2512_10646.ChapeauDual
import Papers.arxiv_2512_10646.ConeMinimality
import Papers.arxiv_2512_10646.Kantorovich

/-!
# Countable Commutative Semigroup Eigenfunctionals

This module establishes the countable commutative semigroup case of Monod's eigenfunctional
theorem (`nonempty_eigenfunctionalSet_of_countable`), combining Kantorovich's extension theorem
(`exists_positiveLinearMap_extension_orderIdeal`), Zorn's lemma on minimal weak-* closed
`S*`-invariant subcones (`exists_minimal_invClosedCone` and `extremeRay_eigenfunctional`), and
Choquet's Krein–Milman theorem for well-capped dual positive cones
(`WeakAlgDual.isWellCapped_positiveCone_of_countable_dominating`).

## Main declarations

All declarations live in `Papers.arxiv_2512_10646`:

* `nonempty_eigenfunctionalSet_of_countable`: existence of a positive eigenfunctional in
  `eigenfunctionalSet` for any countable commutative subsemigroup `S ≤ Module.End ℝ V` of positive
  linear maps admitting a positive functional on `Submodule.span ℝ (semigroupOrbit S v)` bounded
  on `S v` and nonzero on `v`.

## Source correspondence

* `eigenform_final.tex` (`arXiv:2512.10646v5`, Section 2):
  * `\label{thm:multi-KR-bis}` (`lines 265–274, 382–468`):
    `nonempty_eigenfunctionalSet_of_countable`.
-/

public section

namespace Papers.arxiv_2512_10646

open Filter Set
open scoped Topology

section CountableCase

variable {V : Type*} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] [Module ℝ V]
  [PosSMulMono ℝ V]

/-- **Countable commutative semigroup case of Monod's eigenfunctional theorem**: if `S ≤
Module.End ℝ V` is a countable commutative subsemigroup
of positive linear maps, `0 ≤ v`, and there exists a positive linear functional on the orbit span
`Submodule.span ℝ (semigroupOrbit S v)` that is bounded on `S v` and nonzero on `v`, then
`eigenfunctionalSet` is nonempty. -/
theorem nonempty_eigenfunctionalSet_of_countable {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) (hcomm : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ * T₂ = T₂ * T₁)
    (hcount : (S : Set (Module.End ℝ V)).Countable) {v : V} (hv : 0 ≤ v)
    (hzeta : ∃ (ζ : Submodule.span ℝ (semigroupOrbit S v) →ₚ[ℝ] ℝ) (M : ℝ),
      ζ ⟨v, Submodule.subset_span (mem_monoidOrbit_self (adjoinOne S) v)⟩ ≠ 0 ∧
      ∀ T : S, |ζ ⟨T.1 v, Submodule.subset_span ⟨T.1, Or.inr T.2, rfl⟩⟩| ≤ M) :
    (eigenfunctionalSet hpos hv).Nonempty := by
  let W := semigroupOrbitIdeal S v
  let v₀ : W := ⟨v, mem_semigroupOrbitIdeal_self S v⟩
  let C := WeakAlgDual.positiveCone W
  obtain ⟨ζ, M, hζv, hζM⟩ := hzeta
  have horb_nonneg : ∀ a ∈ semigroupOrbit S v, 0 ≤ a :=
    fun _ h ↦ monoidOrbit_nonneg (fun _ hT ↦ adjoinOne_monotone hpos hT) hv h
  obtain ⟨ζ_ext_raw, hζ_ext⟩ := exists_positiveLinearMap_extension_orderIdeal horb_nonneg ζ
  let ζ_ext : W →ₚ[ℝ] ℝ := ζ_ext_raw
  have hζv_ne : ζ_ext v₀ ≠ 0 := by
    have hv_eq : ζ_ext v₀ =
        ζ ⟨v, Submodule.subset_span (mem_monoidOrbit_self (adjoinOne S) v)⟩ :=
      hζ_ext v (Submodule.subset_span (mem_monoidOrbit_self (adjoinOne S) v))
    rw [hv_eq]
    exact hζv
  have hζv_pos : 0 < ζ_ext v₀ :=
    lt_of_le_of_ne (ζ_ext.map_nonneg (show (0 : V) ≤ v from hv)) hζv_ne.symm
  let ξ₀ : WeakAlgDual W := (ζ_ext v₀)⁻¹ • WeakAlgDual.positiveConeEquiv.symm ζ_ext
  have hξ₀C : ξ₀ ∈ C :=
    C.smul_mem (inv_nonneg.mpr hζv_pos.le) (WeakAlgDual.positiveConeEquiv.symm ζ_ext).2
  have hξ₀v : ξ₀ v₀ = 1 := by
    rw [WeakAlgDual.smul_apply, WeakAlgDual.coe_positiveConeEquiv_symm_apply,
      inv_mul_cancel₀ hζv_pos.ne']
  have hC_dagger : HasDagger hpos hv C := by
    refine hasDagger_of_bddAbove hpos hv
      (fun _ hT _ hξ ↦ dualOrbitOp_mem_positiveCone hpos hv hT hξ) hξ₀C hξ₀v
      (M := (ζ_ext v₀)⁻¹ * max (ζ_ext v₀) M) fun T hT ↦ ?_
    rw [WeakAlgDual.smul_apply, WeakAlgDual.coe_positiveConeEquiv_symm_apply]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hζv_pos.le)
    rcases hT with rfl | hTS
    · have hv1 : restrictSemigroupOrbitIdeal hpos hv (adjoinOne S).one_mem v₀ = v₀ := by
        ext; rfl
      rw [hv1]
      exact le_max_left _ _
    · have hteq : restrictSemigroupOrbitIdeal hpos hv (mem_adjoinOne_of_mem hTS) v₀ =
          ⟨T v, mem_orderIdeal_of_mem ⟨T, Or.inr hTS, rfl⟩⟩ := by
        ext; rfl
      rw [hteq]
      have hT_eq : ζ_ext ⟨T v, mem_orderIdeal_of_mem ⟨T, Or.inr hTS, rfl⟩⟩ =
          ζ ⟨T v, Submodule.subset_span ⟨T, Or.inr hTS, rfl⟩⟩ :=
        hζ_ext (T v) (Submodule.subset_span ⟨T, Or.inr hTS, rfl⟩)
      rw [hT_eq]
      exact ((le_abs_self _).trans (hζM ⟨T, hTS⟩)).trans (le_max_right _ _)
  obtain ⟨C₁, hC₁, hC₁_min⟩ := exists_minimal_invClosedCone hpos hv hC_dagger
  have hadj_count : (adjoinOne S : Set (Module.End ℝ V)).Countable := by
    have heq : (adjoinOne S : Set (Module.End ℝ V)) =
        insert 1 (S : Set (Module.End ℝ V)) := by
      ext T; rfl
    rw [heq]
    exact hcount.insert 1
  have hC_wellCapped : PointedCone.IsWellCapped C := by
    let A_W : Set W := {w : W | (w : V) ∈ semigroupOrbit S v}
    have hAW_pos : ∀ a ∈ A_W, 0 ≤ a :=
      fun _ ha ↦ monoidOrbit_nonneg (fun _ hT ↦ adjoinOne_monotone hpos hT) hv ha
    have hAW_count : A_W.Countable := by
      have horb_count : (semigroupOrbit S v).Countable :=
        hadj_count.image fun T : Module.End ℝ V ↦ T v
      exact horb_count.preimage Subtype.val_injective
    have hAW_dom : ∀ u : W, ∃ (q : ℕ) (a : Fin q → W),
        (∀ i, a i ∈ A_W) ∧ -∑ i, a i ≤ u ∧ u ≤ ∑ i, a i := by
      intro u
      obtain ⟨q, a, ha, h1, h2⟩ :=
        (mem_orderIdeal_iff_exists_fin (fun _ h ↦
          monoidOrbit_nonneg (fun _ hT ↦ adjoinOne_monotone hpos hT) hv h)).mp u.2
      refine ⟨q, fun i ↦ ⟨a i, mem_orderIdeal_of_mem (ha i)⟩, fun i ↦ ha i, ?_, ?_⟩
      · change ((-∑ i, (⟨a i, mem_orderIdeal_of_mem (ha i)⟩ : W) : W) : V) ≤ (u : V)
        simpa only [Submodule.coe_neg, Submodule.coe_sum] using h1
      · change (u : V) ≤ ((∑ i, (⟨a i, mem_orderIdeal_of_mem (ha i)⟩ : W) : W) : V)
        simpa only [Submodule.coe_sum] using h2
    exact WeakAlgDual.isWellCapped_positiveCone_of_countable_dominating hAW_pos hAW_count hAW_dom
  have hC₁_wellCapped : PointedCone.IsWellCapped C₁ :=
    hC_wellCapped.of_le_isClosed hC₁.1 hC₁.2.1
  obtain ⟨e, he_eq⟩ :=
    hadj_count.exists_eq_range ⟨1, (adjoinOne S).one_mem⟩
  have he_mem : ∀ i : ℕ, e i ∈ adjoinOne S := by
    intro i
    have hi : e i ∈ (adjoinOne S : Set (Module.End ℝ V)) := he_eq.symm ▸ mem_range_self i
    exact hi
  obtain ⟨ξ, hξC₁, hξv, hξ2⟩ := hC₁.2.2.2
  have hfinite : ∀ n : ℕ, ∃ J_n : WeakAlgDual W,
      PointedCone.IsExtremeRay C₁ J_n ∧ J_n v₀ = 1 ∧
        ∀ i ≤ n, J_n (restrictSemigroupOrbitIdeal hpos hv (he_mem i) v₀) ≤ 2 := by
    intro n
    by_contra! hno
    let p : ℕ := 2 * n + 3
    have hp_ge : (2 * (n : ℝ) + 3) ≤ (2 : ℝ) ^ p := by
      have hnat : 2 * n + 3 ≤ 2 ^ p := Nat.lt_two_pow_self.le
      exact_mod_cast hnat
    let H : Set (WeakAlgDual W) :=
      {η : WeakAlgDual W | (2 * (n : ℝ) + 3) * η v₀ ≤
        ∑ i ∈ Finset.range (n + 1),
          η (restrictSemigroupOrbitIdeal hpos hv ((adjoinOne S).pow_mem (he_mem i) p) v₀)}
    have hH_closed : IsClosed H :=
      isClosed_le (continuous_const.mul (WeakAlgDual.eval_continuous v₀))
        (by fun_prop)
    have hH_conv : Convex ℝ H := by
      intro η₁ hη₁ η₂ hη₂ a b ha hb _
      dsimp only [H, mem_ofPred_eq] at hη₁ hη₂ ⊢
      simp only [WeakAlgDual.add_apply, WeakAlgDual.smul_apply, ← Finset.mul_sum,
        Finset.sum_add_distrib]
      nlinarith
    have h0_mem_H : (0 : WeakAlgDual W) ∈ H := by
      simp [H]
    have hray_sub_H : ∀ J : WeakAlgDual W, PointedCone.IsExtremeRay C₁ J → J ∈ H := by
      intro J hJ
      obtain ⟨hJv₀, hJ_eig⟩ := extremeRay_eigenfunctional hpos hcomm hv hC₁ hC₁_min hJ
      have hJv₀_pos : 0 < J v₀ :=
        lt_of_le_of_ne (hC₁.1 hJ.mem v₀ (show (0 : V) ≤ v from hv)) hJv₀.symm
      let J' : WeakAlgDual W := (J v₀)⁻¹ • J
      have hJ'_ray : PointedCone.IsExtremeRay C₁ J' := hJ.smul (inv_pos.mpr hJv₀_pos)
      have hJ'v₀ : J' v₀ = 1 := by
        rw [WeakAlgDual.smul_apply, inv_mul_cancel₀ hJv₀_pos.ne']
      obtain ⟨i, hi_le, hi_gt⟩ := hno J' hJ'_ray hJ'v₀
      have hi_mem : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le)
      have hpow_eig : ∀ (T : Module.End ℝ V) (hT : T ∈ adjoinOne S) (k : ℕ),
          J' (restrictSemigroupOrbitIdeal hpos hv ((adjoinOne S).pow_mem hT k) v₀) =
            (J' (restrictSemigroupOrbitIdeal hpos hv hT v₀)) ^ k := by
        intro T hT k
        induction k with
        | zero =>
          have hv1 : restrictSemigroupOrbitIdeal hpos hv
              ((adjoinOne S).pow_mem hT 0) v₀ = v₀ := by
            ext; rfl
          rw [hv1, hJ'v₀, pow_zero]
        | succ k ih =>
          have hsucc : restrictSemigroupOrbitIdeal hpos hv
              ((adjoinOne S).pow_mem hT (k + 1)) v₀ =
              restrictSemigroupOrbitIdeal hpos hv hT
                (restrictSemigroupOrbitIdeal hpos hv ((adjoinOne S).pow_mem hT k) v₀) := by
            ext
            change (T ^ (k + 1)) v = T ((T ^ k) v)
            rw [pow_succ', mul_apply_eq_comp]
          rw [hsucc, pow_succ']
          obtain ⟨_, hJ'_eig⟩ := extremeRay_eigenfunctional hpos hcomm hv hC₁ hC₁_min hJ'_ray
          rw [hJ'_eig T hT _, hJ'v₀, inv_one, one_mul, ih]
      have hterm_nonneg : ∀ j ∈ Finset.range (n + 1),
          0 ≤ J' (restrictSemigroupOrbitIdeal hpos hv ((adjoinOne S).pow_mem (he_mem j) p) v₀) := by
        intro j _
        refine hC₁.1 hJ'_ray.mem _ ?_
        change (0 : V) ≤ (e j ^ p) v
        simpa only [map_zero] using adjoinOne_monotone hpos ((adjoinOne S).pow_mem (he_mem j) p) hv
      have hpow_ge : (2 * (n : ℝ) + 3) ≤
          J' (restrictSemigroupOrbitIdeal hpos hv ((adjoinOne S).pow_mem (he_mem i) p) v₀) := by
        rw [hpow_eig (e i) (he_mem i) p]
        exact hp_ge.trans (pow_le_pow_left₀ zero_le_two hi_gt.le p)
      have hsum_ge : (2 * (n : ℝ) + 3) * J' v₀ ≤
          ∑ j ∈ Finset.range (n + 1),
            J' (restrictSemigroupOrbitIdeal hpos hv ((adjoinOne S).pow_mem (he_mem j) p) v₀) := by
        rw [hJ'v₀, mul_one]
        exact hpow_ge.trans (Finset.single_le_sum hterm_nonneg hi_mem)
      dsimp only [H, mem_ofPred_eq]
      have hscale := mul_le_mul_of_nonneg_left hsum_ge hJv₀_pos.le
      have hJ_eq : J = J v₀ • J' := by
        dsimp [J']
        rw [smul_smul, mul_inv_cancel₀ hJv₀_pos.ne', one_smul]
      rw [hJ_eq]
      simp only [WeakAlgDual.smul_apply, Finset.mul_sum] at hscale ⊢
      linarith [show (2 * (n : ℝ) + 3) * (J v₀ * J' v₀) =
        J v₀ * ((2 * (n : ℝ) + 3) * J' v₀) by ring]
    obtain ⟨B, hB, hξB⟩ := hC₁_wellCapped ξ hξC₁
    have hext_sub : B.extremePoints ℝ ⊆ H := by
      intro w hw
      by_cases hw0 : w = 0
      · exact hw0 ▸ h0_mem_H
      · exact hray_sub_H w (hB.isExtremeRay_of_mem_extremePoints hw hw0)
    have hξH : ξ ∈ H := by
      have hcl_mem : ξ ∈ closure (convexHull ℝ (B.extremePoints ℝ)) := by
        rwa [closure_convexHull_extremePoints hB.isCompact hB.convex]
      exact closure_minimal (convexHull_min hext_sub hH_conv) hH_closed hcl_mem
    have hξ_sum_le : ∑ i ∈ Finset.range (n + 1),
        ξ (restrictSemigroupOrbitIdeal hpos hv ((adjoinOne S).pow_mem (he_mem i) p) v₀) ≤
        2 * ((n : ℝ) + 1) := by
      calc
        ∑ i ∈ Finset.range (n + 1),
            ξ (restrictSemigroupOrbitIdeal hpos hv ((adjoinOne S).pow_mem (he_mem i) p) v₀)
          ≤ ∑ _i ∈ Finset.range (n + 1), (2 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hξ2 _ ((adjoinOne S).pow_mem (he_mem i) p)
        _ = 2 * ((n : ℝ) + 1) := by simp [mul_comm]
    dsimp only [H, mem_ofPred_eq] at hξH
    change (2 * (n : ℝ) + 3) * ξ v₀ ≤ _ at hξH
    rw [hξv, mul_one] at hξH
    linarith
  choose J_n hJ_ray hJ_v₀ hJ_le2 using hfinite
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU_le : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hbdd_Jn : ∀ u : W, ∃ r : ℝ, {n : ℕ | |J_n n u| ≤ r} ∈ U := by
    intro u
    have horb_nonneg : ∀ a ∈ semigroupOrbit S v, 0 ≤ a :=
      fun _ h ↦ monoidOrbit_nonneg (fun _ hT ↦ adjoinOne_monotone hpos hT) hv h
    obtain ⟨q, a, ha, h1, h2⟩ := (mem_orderIdeal_iff_exists_fin horb_nonneg).mp u.2
    have hex_idx : ∀ i : Fin q, ∃ k : ℕ, e k v = a i := by
      intro i
      obtain ⟨T, hT, hTeq⟩ := ha i
      have hT_range : T ∈ range e := by rw [← he_eq]; exact hT
      obtain ⟨k, rfl⟩ := hT_range
      exact ⟨k, hTeq⟩
    choose idx hidx using hex_idx
    let N : ℕ := Finset.univ.sup idx
    refine ⟨2 * (q : ℝ), hU_le (Filter.mem_atTop_sets.mpr ⟨N, fun n hn ↦ ?_⟩)⟩
    let s : W := ⟨∑ i, a i, W.sum_mem fun i _ ↦ mem_orderIdeal_of_mem (ha i)⟩
    have hs_eq : s = ∑ i : Fin q, (⟨a i, mem_orderIdeal_of_mem (ha i)⟩ : W) := by
      ext; simp [s]
    have hterm : ∀ i : Fin q, J_n n ⟨a i, mem_orderIdeal_of_mem (ha i)⟩ ≤ 2 := by
      intro i
      have hteq : (⟨a i, mem_orderIdeal_of_mem (ha i)⟩ : W) =
          restrictSemigroupOrbitIdeal hpos hv (he_mem (idx i)) v₀ := by
        ext
        exact (hidx i).symm
      rw [hteq]
      exact hJ_le2 n (idx i) ((Finset.le_sup (Finset.mem_univ i)).trans hn)
    calc
      |J_n n u| ≤ J_n n s :=
        WeakAlgDual.abs_apply_le_of_mem_positiveCone (hC₁.1 (hJ_ray n).mem) h1 h2
      _ = ∑ i : Fin q, J_n n ⟨a i, mem_orderIdeal_of_mem (ha i)⟩ := by rw [hs_eq, map_sum]
      _ ≤ ∑ _i : Fin q, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 2 * (q : ℝ) := by simp [mul_comm]
  obtain ⟨J, hUJ⟩ := WeakAlgDual.exists_tendsto_ultrafilter_of_forall_exists_abs_le U J_n hbdd_Jn
  have hJC₁ : J ∈ C₁ :=
    hC₁.2.1.mem_of_tendsto hUJ (Filter.Eventually.of_forall fun n ↦ (hJ_ray n).mem)
  have hJv₀ : J v₀ = 1 :=
    tendsto_nhds_unique ((WeakAlgDual.eval_continuous v₀).continuousAt.tendsto.comp hUJ)
      (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ (hJ_v₀ n).symm))
  have hJ_eig : ∀ (T : Module.End ℝ V) (hT : T ∈ adjoinOne S) (u : W),
      J (restrictSemigroupOrbitIdeal hpos hv hT u) =
        J (restrictSemigroupOrbitIdeal hpos hv hT v₀) * J u := by
    intro T hT u
    have h1 : Tendsto (fun n ↦ J_n n (restrictSemigroupOrbitIdeal hpos hv hT u)) U
        (𝓝 (J (restrictSemigroupOrbitIdeal hpos hv hT u))) :=
      (WeakAlgDual.eval_continuous _).continuousAt.tendsto.comp hUJ
    have h2 : Tendsto (fun n ↦ J_n n (restrictSemigroupOrbitIdeal hpos hv hT v₀) * J_n n u) U
        (𝓝 (J (restrictSemigroupOrbitIdeal hpos hv hT v₀) * J u)) :=
      ((WeakAlgDual.eval_continuous _).continuousAt.tendsto.comp hUJ).mul
        ((WeakAlgDual.eval_continuous u).continuousAt.tendsto.comp hUJ)
    have hev_eq : ∀ n : ℕ, J_n n (restrictSemigroupOrbitIdeal hpos hv hT u) =
        J_n n (restrictSemigroupOrbitIdeal hpos hv hT v₀) * J_n n u := by
      intro n
      obtain ⟨_, hJn_eig⟩ := extremeRay_eigenfunctional hpos hcomm hv hC₁ hC₁_min (hJ_ray n)
      rw [hJn_eig T hT u, hJ_v₀ n, inv_one, one_mul]
    exact tendsto_nhds_unique h1 (h2.congr' (Filter.Eventually.of_forall fun n ↦ (hev_eq n).symm))
  have hJ_le2_all : ∀ (T : Module.End ℝ V) (hT : T ∈ adjoinOne S),
      J (restrictSemigroupOrbitIdeal hpos hv hT v₀) ≤ 2 := by
    intro T hT
    have hT_range : T ∈ range e := by rw [← he_eq]; exact hT
    obtain ⟨k, rfl⟩ := hT_range
    have hlim : Tendsto (fun n ↦ J_n n (restrictSemigroupOrbitIdeal hpos hv hT v₀)) U
        (𝓝 (J (restrictSemigroupOrbitIdeal hpos hv hT v₀))) :=
      (WeakAlgDual.eval_continuous _).continuousAt.tendsto.comp hUJ
    refine le_of_tendsto hlim ?_
    exact hU_le (Filter.mem_atTop_sets.mpr ⟨k, fun n hn ↦ hJ_le2 n k hn⟩)
  have hpow_eig_J : ∀ (T : Module.End ℝ V) (hT : T ∈ adjoinOne S) (m : ℕ),
      J (restrictSemigroupOrbitIdeal hpos hv ((adjoinOne S).pow_mem hT m) v₀) =
        (J (restrictSemigroupOrbitIdeal hpos hv hT v₀)) ^ m := by
    intro T hT m
    induction m with
    | zero =>
      have hv1 : restrictSemigroupOrbitIdeal hpos hv ((adjoinOne S).pow_mem hT 0) v₀ = v₀ := by
        ext; rfl
      rw [hv1, hJv₀, pow_zero]
    | succ m ih =>
      have hsucc : restrictSemigroupOrbitIdeal hpos hv ((adjoinOne S).pow_mem hT (m + 1)) v₀ =
          restrictSemigroupOrbitIdeal hpos hv hT
            (restrictSemigroupOrbitIdeal hpos hv ((adjoinOne S).pow_mem hT m) v₀) := by
        ext
        change (T ^ (m + 1)) v = T ((T ^ m) v)
        rw [pow_succ', mul_apply_eq_comp]
      rw [hsucc, hJ_eig T hT _, ih, pow_succ']
  refine ⟨J, hC₁.1 hJC₁, hJv₀, fun T ↦ ?_, fun T u ↦ ?_⟩
  · let r : ℝ := J (restrictSemigroupOrbitIdeal hpos hv (mem_adjoinOne_of_mem T.2) v₀)
    have hteq : (⟨T.1 v, mem_orderIdeal_of_mem ⟨T.1, Or.inr T.2, rfl⟩⟩ : W) =
        restrictSemigroupOrbitIdeal hpos hv (mem_adjoinOne_of_mem T.2) v₀ := by
      ext; rfl
    rw [hteq]
    change r ≤ 1
    by_contra! hr1
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 : ℝ) hr1
    have hpow_le : r ^ m ≤ 2 := by
      dsimp [r]
      rw [← hpow_eig_J T.1 (mem_adjoinOne_of_mem T.2) m]
      exact hJ_le2_all _ ((adjoinOne S).pow_mem (mem_adjoinOne_of_mem T.2) m)
    linarith
  · have hteq : (⟨T.1 v, mem_orderIdeal_of_mem ⟨T.1, Or.inr T.2, rfl⟩⟩ : W) =
        restrictSemigroupOrbitIdeal hpos hv (mem_adjoinOne_of_mem T.2) v₀ := by
      ext; rfl
    rw [hteq]
    exact hJ_eig T.1 (mem_adjoinOne_of_mem T.2) u

end CountableCase

end Papers.arxiv_2512_10646
