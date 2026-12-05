module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a010.CoveringCore

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.4 & Section 8 (Part 2): Lemmas 4.6 and 4.7

This module proves Lemma 4.6 (`dist_coveringDist_le`) and Lemma 4.7
(`covering_cond_good_fraction`) of Khot–Minzer–Safra (Theory of Computing 2025, `toc-v021a010`).

## Main definitions

* `Papers.«toc-v021a010».coveringDistCond` (`ℒ_Q`),
  `Papers.«toc-v021a010».coveringDistCond'` (`ℒ'_Q`).

## Main results

* `Papers.«toc-v021a010».dist_coveringDist_le` (**Lemma 4.6**).
* `Papers.«toc-v021a010».expect_dist_coveringDistCond_le` and
  `Papers.«toc-v021a010».covering_cond_good_fraction` (**Lemma 4.7**).
-/

public section

namespace Papers.toc_v021a010

open Finset
open Cslib.Probability.PMF (iid pi uniformOfFintype uniformOfFintype_apply dist_filter dist_map_le
  dist_bind_left_le)
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Lemma 4.6: Full Covering Property (`SD(ℒ, ℒ') ≤ β √k · 2^{ℓ + 4}`) -/

/-- **Lemma 4.6**: Suppose `ℓ ≤ k` and `0 ≤ β ≤ 1` with `2 ^ ℓ * β ≤ 1 / 8`. Then the statistical
distance between `ℒ = coveringDist k ℓ` and `ℒ' = coveringDist' k ℓ β` is at most
`β * √k * 2 ^ (ℓ + 4)`. -/
theorem dist_coveringDist_le {k ℓ : ℕ} (hℓ : ℓ ≤ k) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hβℓ : (2 : ℝ) ^ ℓ * β ≤ 1 / 8) :
    dist (coveringDist k ℓ (by omega)) (coveringDist' k ℓ hℓ β hβ0 hβ1) ≤
      β * Real.sqrt k * (2 : ℝ) ^ (ℓ + 4) := by
  classical
  set ℒ := coveringDist k ℓ (by omega)
  set ℒ' := coveringDist' k ℓ hℓ β hβ0 hβ1
  -- Case 1: Bulk regime `2 ^ (-k) ≤ β * √k`: Hellinger tensorization + `dist_filter` + Fact C.4!
  by_cases hbulk : (2 : ℝ) ^ (-(k : ℤ)) ≤ β * Real.sqrt k
  · have : Nonempty (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :=
      nonempty_grassmannVertex_f2 (by omega)
    let spanOrArb (v : Fin ℓ → F2Vec (3 * k)) : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ :=
      if h : LinearIndependent (ZMod 2) v then
        ⟨Submodule.span (ZMod 2) (Set.range v), by rw [finrank_span_eq_card h, Fintype.card_fin]⟩
      else Classical.arbitrary _
    let E_LI : Set (Fin ℓ → F2Vec (3 * k)) := {v | LinearIndependent (ZMod 2) v}
    have hLI_top : ∃ v ∈ E_LI, v ∈ (coveringTupleDist k ℓ).support := by
      let b := Pi.basisFun (ZMod 2) (Fin (3 * k))
      refine ⟨fun i : Fin ℓ => b ⟨i.1, by omega⟩, ?_, by simp [coveringTupleDist_eq_uniform]⟩
      exact b.linearIndependent.comp (fun i : Fin ℓ => (⟨i.1, by omega⟩ : Fin (3 * k)))
        (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    -- `ℒ = ((coveringTupleDist k ℓ).filter E_LI hLI_top).map spanOrArb`!
    have hℒ_eq : ℒ = ((coveringTupleDist k ℓ).filter E_LI hLI_top).map spanOrArb := by
      have htop := uniform_subspace_eq_map_filter (ℓ := ℓ)
        (W := (⊤ : Submodule (ZMod 2) (F2Vec (3 * k))))
        (by rw [finrank_top, Module.finrank_fin_fun]; omega)
      -- Rewrite `uniformOfFintype (Fin ℓ → ⊤)` ↔ `uniformOfFintype (Fin ℓ → F2Vec (3 * k))`!
      let eW : (Fin ℓ → (⊤ : Submodule (ZMod 2) (F2Vec (3 * k)))) ≃ (Fin ℓ → F2Vec (3 * k)) :=
        { toFun := fun v j => (v j).1
          invFun := fun v j => ⟨v j, Submodule.mem_top⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let eL : {L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ // L.1 ≤ ⊤} ≃
          GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ :=
        { toFun := Subtype.val
          invFun := fun L => ⟨L, le_top⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have : Nonempty {L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ // L.1 ≤ ⊤} :=
        ⟨⟨Classical.arbitrary _, le_top⟩⟩
      have hL1 : ℒ =
        (uniformOfFintype {L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ // L.1 ≤ ⊤}).map
          Subtype.val := by
        ext L
        dsimp only [ℒ]
        rw [coveringDist_eq_uniform, uniformOfFintype_apply, PMF.map_apply, tsum_fintype,
          Finset.sum_eq_single ⟨L, le_top⟩]
        · simp [uniformOfFintype_apply]
        · intro a _ hne; rw [ite_eq_right]; intro h; exact hne (Subtype.ext h.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL1, htop]
      ext L
      simp only [PMF.map_apply, tsum_fintype]
      refine (Equiv.sum_comp eW.symm _).symm.trans (Finset.sum_congr rfl fun v _ => ?_)
      have hflt : ∀ (hLI' : ∃ w ∈ {w : Fin ℓ → (⊤ : Submodule (ZMod 2) (F2Vec (3 * k))) |
            LinearIndependent (ZMod 2) fun j => (w j).1},
            w ∈ (uniformOfFintype (Fin ℓ → (⊤ : Submodule (ZMod 2) (F2Vec (3 * k))))).support)
          (u : Fin ℓ → (⊤ : Submodule (ZMod 2) (F2Vec (3 * k)))),
          ((uniformOfFintype (Fin ℓ → (⊤ : Submodule (ZMod 2) (F2Vec (3 * k))))).filter
            {w | LinearIndependent (ZMod 2) fun j => (w j).1} hLI' u) =
            ((coveringTupleDist k ℓ).filter E_LI hLI_top) (eW u) := by
        intro hLI' u
        rw [PMF.filter_apply, PMF.filter_apply]
        have hcard_eq : Fintype.card (Fin ℓ → (⊤ : Submodule (ZMod 2) (F2Vec (3 * k)))) =
            Fintype.card (Fin ℓ → F2Vec (3 * k)) := Fintype.card_congr eW
        have hmass_eq : (uniformOfFintype (Fin ℓ →
          (⊤ : Submodule (ZMod 2) (F2Vec (3 * k))))).toOuterMeasure
            {w | LinearIndependent (ZMod 2) fun j => (w j).1} =
            (coveringTupleDist k ℓ).toOuterMeasure E_LI := by
          rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype,
            coveringTupleDist_eq_uniform, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype,
            hcard_eq]
          congr 2
          refine Finset.card_bij (fun w _ => eW w)
            (fun w hw => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2⟩)
            (fun _ _ _ _ h => eW.injective h)
            (fun w hw => ⟨eW.symm w, Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (Finset.mem_filter.1 hw).2⟩, rfl⟩)
        rw [← PMF.toOuterMeasure_apply, ← PMF.toOuterMeasure_apply, hmass_eq]
        by_cases hlin : LinearIndependent (ZMod 2) (fun j => (u j).1)
        · have h1 : u ∈ {w : Fin ℓ → (⊤ : Submodule (ZMod 2) (F2Vec (3 * k))) |
              LinearIndependent (ZMod 2) fun j => (w j).1} := hlin
          have h2 : eW u ∈ E_LI := hlin
          simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2, coveringTupleDist_eq_uniform,
            uniformOfFintype_apply]
        · have h1 : u ∉ {w : Fin ℓ → (⊤ : Submodule (ZMod 2) (F2Vec (3 * k))) |
              LinearIndependent (ZMod 2) fun j => (w j).1} := hlin
          have h2 : eW u ∉ E_LI := hlin
          simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [hflt _ (eW.symm v), Equiv.apply_symm_apply]
      by_cases hlin : LinearIndependent (ZMod 2) v
      · simp [spanOrArb, hlin, eW]
      · simp [PMF.filter_apply, Set.indicator_of_notMem (show v ∉ E_LI from hlin)]
    -- Define `𝒟'_LI`: sample `mask`, then sample uniform LI `ℓ`-tuple in `maskSubspace mask`!
    have hLI_mask (mask : Fin k → Option (Fin 3)) :
        ∃ v ∈ {v : Fin ℓ → maskSubspace mask | LinearIndependent (ZMod 2) fun j => (v j).1},
          v ∈ (uniformOfFintype (Fin ℓ → maskSubspace mask)).support := by
      have hle := hℓ.trans (le_finrank_maskSubspace mask)
      let b := Module.finBasis (ZMod 2) (maskSubspace mask)
      refine ⟨fun i : Fin ℓ => b ⟨i.1, lt_of_lt_of_le i.2 hle⟩, ?_, by simp⟩
      have hlin : LinearIndependent (ZMod 2)
          (fun i : Fin ℓ => b ⟨i.1, lt_of_lt_of_le i.2 hle⟩) :=
        b.linearIndependent.comp (fun i : Fin ℓ => ⟨i.1, lt_of_lt_of_le i.2 hle⟩)
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      exact hlin.map' (maskSubspace mask).subtype (Submodule.ker_subtype _)
    let 𝒟'_LI : PMF (Fin ℓ → F2Vec (3 * k)) :=
      (coveringMaskDist k β hβ0 hβ1).bind fun mask =>
        ((uniformOfFintype (Fin ℓ → maskSubspace mask)).filter
          {v | LinearIndependent (ZMod 2) fun j => (v j).1} (hLI_mask mask)).map
          fun v j => (v j).1
    have hℒ'_eq : ℒ' = 𝒟'_LI.map spanOrArb := by
      rw [show ℒ' = _ from coveringDist'_eq_bind k ℓ hℓ β hβ0 hβ1]
      dsimp only [𝒟'_LI]
      rw [PMF.map_bind]
      congr 1; funext mask
      rw [uniform_subspace_eq_map_filter (ℓ := ℓ) (maskSubspace mask)
        (hℓ.trans (le_finrank_maskSubspace mask)),
        PMF.map_comp]
      ext L
      simp only [PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hlin : LinearIndependent (ZMod 2) (fun j => (v j).1)
      · simp [spanOrArb, hlin]
      · simp [PMF.filter_apply, Set.indicator_of_notMem (show v ∉ {w : Fin ℓ → maskSubspace mask |
          LinearIndependent (ZMod 2) fun j => (w j).1} from hlin)]
    -- Bound the two conditioning errors by `2 ^ (ℓ - k)` via Fact C.4
    -- (`prob_linearIndependent_ge`)!
    have herr1 : dist (coveringTupleDist k ℓ) ((coveringTupleDist k ℓ).filter E_LI hLI_top) ≤
        (2 : ℝ) ^ ((ℓ : ℤ) - (k : ℤ)) := by
      rw [dist_filter]
      have hcompl : ((coveringTupleDist k ℓ).toOuterMeasure E_LIᶜ).toReal =
          1 - ((coveringTupleDist k ℓ).toOuterMeasure E_LI).toReal := by
        have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
          (coveringTupleDist k ℓ) E_LI
        linarith
      rw [hcompl]
      have hE : ((coveringTupleDist k ℓ).toOuterMeasure E_LI).toReal =
          ((Finset.univ.filter fun v : Fin ℓ →
            F2Vec (3 * k) => LinearIndependent (ZMod 2) v).card : ℝ) /
            (Fintype.card (Fin ℓ → F2Vec (3 * k)) : ℝ) := by
        rw [coveringTupleDist_eq_uniform, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
          ← div_eq_mul_inv]
        rfl
      have hcard_f : (Fintype.card (Fin ℓ → F2Vec (3 * k)) : ℝ) = (2 : ℝ) ^ (3 * k * ℓ) := by
        simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow,
          Nat.cast_ofNat, ← pow_mul]
      rw [hE, hcard_f]
      have hc4 := prob_linearIndependent_ge (n := 3 * k) (ℓ := ℓ)
      have hmono : (2 : ℝ) ^ ((ℓ : ℤ) - ((3 * k : ℕ) : ℤ)) ≤ (2 : ℝ) ^ ((ℓ : ℤ) - (k : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
    have herr2 : dist (coveringTupleDist' k ℓ β hβ0 hβ1) 𝒟'_LI ≤ (2 : ℝ) ^ ((ℓ : ℤ) - (k : ℤ)) := by
      have hbind := dist_bind_right_le (coveringMaskDist k β hβ0 hβ1)
        (fun mask => (uniformOfFintype (Fin ℓ → maskSubspace mask)).map fun v j => (v j).1)
        (fun mask => ((uniformOfFintype (Fin ℓ → maskSubspace mask)).filter
          {v | LinearIndependent (ZMod 2) fun j => (v j).1} (hLI_mask mask)).map fun v j => (v j).1)
      refine hbind.trans ?_
      have hmask_le (mask : Fin k → Option (Fin 3)) :
          dist ((uniformOfFintype (Fin ℓ → maskSubspace mask)).map fun v j => (v j).1)
            (((uniformOfFintype (Fin ℓ → maskSubspace mask)).filter
              {v | LinearIndependent (ZMod 2) fun j => (v j).1} (hLI_mask mask)).map
              fun v j => (v j).1) ≤ (2 : ℝ) ^ ((ℓ : ℤ) - (k : ℤ)) := by
        refine (dist_map_le _ _ _).trans ?_
        rw [dist_filter]
        have hcompl2 : ((uniformOfFintype (Fin ℓ → maskSubspace mask)).toOuterMeasure
            {v | LinearIndependent (ZMod 2) fun j => (v j).1}ᶜ).toReal =
            1 - ((uniformOfFintype (Fin ℓ → maskSubspace mask)).toOuterMeasure
              {v | LinearIndependent (ZMod 2) fun j => (v j).1}).toReal := by
          have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
            (uniformOfFintype (Fin ℓ → maskSubspace mask))
            {v | LinearIndependent (ZMod 2) fun j => (v j).1}
          linarith
        rw [hcompl2]
        set d := Module.finrank (ZMod 2) (maskSubspace mask)
        have hkd : k ≤ d := le_finrank_maskSubspace mask
        let eV : maskSubspace mask ≃ₗ[ZMod 2] F2Vec d :=
          (Module.finBasis (ZMod 2) (maskSubspace mask)).equivFun
        have hprob_eq : ((uniformOfFintype (Fin ℓ → maskSubspace mask)).toOuterMeasure
            {v | LinearIndependent (ZMod 2) fun j => (v j).1}).toReal =
            ((Finset.univ.filter fun v : Fin ℓ →
              F2Vec d => LinearIndependent (ZMod 2) v).card : ℝ) /
              (Fintype.card (Fin ℓ → F2Vec d) : ℝ) := by
          rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype,
            ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
            ← div_eq_mul_inv]
          have hcard_all : Fintype.card (Fin ℓ → maskSubspace mask) = Fintype.card (Fin ℓ →
            F2Vec d) :=
            Fintype.card_congr (Equiv.arrowCongr (Equiv.refl _) eV.toEquiv)
          have hcard_li : (Finset.univ.filter fun v : Fin ℓ → maskSubspace mask =>
              v ∈ {v : Fin ℓ →
                maskSubspace mask | LinearIndependent (ZMod 2) fun j => (v j).1}).card =
              (Finset.univ.filter fun v : Fin ℓ →
                F2Vec d => LinearIndependent (ZMod 2) v).card := by
            refine Finset.card_bij (fun v _ j => eV (v j)) ?_ ?_ ?_
            · intro v hv
              have h1 : LinearIndependent (ZMod 2) v :=
                LinearIndependent.of_comp (maskSubspace mask).subtype (Finset.mem_filter.1 hv).2
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.map' eV.toLinearMap eV.ker⟩
            · intro v₁ _ v₂ _ h; funext j; exact eV.injective (congrFun h j)
            · intro u hu
              have h1 : LinearIndependent (ZMod 2) (fun j => eV.symm (u j)) :=
                (Finset.mem_filter.1 hu).2.map' eV.symm.toLinearMap eV.symm.ker
              exact ⟨fun j => eV.symm (u j), Finset.mem_filter.2 ⟨Finset.mem_univ _,
                h1.map' (maskSubspace mask).subtype (Submodule.ker_subtype _)⟩,
                funext fun j => by simp⟩
          rw [hcard_all, hcard_li]
        have hcard_d : (Fintype.card (Fin ℓ → F2Vec d) : ℝ) = (2 : ℝ) ^ (d * ℓ) := by
          simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow,
            Nat.cast_ofNat, ← pow_mul]
        rw [hprob_eq, hcard_d]
        have hc4 := prob_linearIndependent_ge (n := d) (ℓ := ℓ)
        have hmono : (2 : ℝ) ^ ((ℓ : ℤ) - (d : ℤ)) ≤ (2 : ℝ) ^ ((ℓ : ℤ) - (k : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith
      calc ∑ mask, (coveringMaskDist k β hβ0 hβ1 mask).toReal * dist _ _
          ≤ ∑ mask, (coveringMaskDist k β hβ0 hβ1 mask).toReal * (2 : ℝ) ^ ((ℓ : ℤ) - (k : ℤ)) :=
            Finset.sum_le_sum fun mask _ =>
              mul_le_mul_of_nonneg_left (hmask_le mask) ENNReal.toReal_nonneg
        _ = (2 : ℝ) ^ ((ℓ : ℤ) - (k : ℤ)) := by
            rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    have h2_eq : (2 : ℝ) ^ ((ℓ : ℤ) - (k : ℤ)) = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_natCast]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    rw [hℒ_eq, hℒ'_eq]
    calc dist (((coveringTupleDist k ℓ).filter E_LI hLI_top).map spanOrArb) (𝒟'_LI.map spanOrArb)
        ≤ dist ((coveringTupleDist k ℓ).filter E_LI hLI_top) 𝒟'_LI := dist_map_le _ _ _
      _ ≤ dist ((coveringTupleDist k ℓ).filter E_LI hLI_top) (coveringTupleDist k ℓ) +
            dist (coveringTupleDist k ℓ) 𝒟'_LI := dist_triangle _ _ _
      _ ≤ dist (coveringTupleDist k ℓ) ((coveringTupleDist k ℓ).filter E_LI hLI_top) +
            (dist (coveringTupleDist k ℓ) (coveringTupleDist' k ℓ β hβ0 hβ1) +
              dist (coveringTupleDist' k ℓ β hβ0 hβ1) 𝒟'_LI) := by
            rw [dist_comm ((coveringTupleDist k ℓ).filter E_LI hLI_top)]
            gcongr
            exact dist_triangle _ _ _
      _ ≤ (2 : ℝ) ^ ((ℓ : ℤ) - (k : ℤ)) +
            (Real.sqrt 2 * β * Real.sqrt k * (2 : ℝ) ^ ℓ + (2 : ℝ) ^ ((ℓ : ℤ) - (k : ℤ))) := by
            linarith [herr1, herr2, dist_coveringTupleDist_le k ℓ hβ0 hβ1]
      _ ≤ β * Real.sqrt k * (2 : ℝ) ^ (ℓ + 4) := by
            rw [h2_eq, pow_add]
            have h1 : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(k : ℤ)) ≤ β * Real.sqrt k * (2 : ℝ) ^ ℓ := by
              have := mul_le_mul_of_nonneg_left hbulk (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ)
              linarith
            have h2 : Real.sqrt 2 * β * Real.sqrt k * (2 : ℝ) ^ ℓ ≤
                2 * (β * Real.sqrt k * (2 : ℝ) ^ ℓ) := by
              calc Real.sqrt 2 * β * Real.sqrt k * (2 : ℝ) ^ ℓ
                  = Real.sqrt 2 * (β * Real.sqrt k * (2 : ℝ) ^ ℓ) := by ring
                _ ≤ 2 * (β * Real.sqrt k * (2 : ℝ) ^ ℓ) :=
                    mul_le_mul_of_nonneg_right hsqrt2 (by positivity)
            nlinarith [mul_nonneg (mul_nonneg hβ0 (Real.sqrt_nonneg k))
              (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ℓ)]
  · -- Case 2: Tiny-`β` regime `β * √k < 2 ^ (-k)`!
    push Not at hbulk
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · -- `k = 0`: `ℓ = 0`, unique 0-subspace `⊥`, `dist = 0`!
        have hℓ0 : ℓ = 0 := by omega
        subst hℓ0
        have hsub : Subsingleton (GrassmannVertex (ZMod 2) (F2Vec (3 * 0)) 0) :=
          ⟨fun a b => Subtype.ext ((Submodule.finrank_eq_zero.1 a.2).trans
            (Submodule.finrank_eq_zero.1 b.2).symm)⟩
        have heq : ℒ = ℒ' := by
          ext x
          have : Unique (GrassmannVertex (ZMod 2) (F2Vec (3 * 0)) 0) := uniqueOfSubsingleton x
          have hsum (p : PMF (GrassmannVertex (ZMod 2) (F2Vec (3 * 0)) 0)) : p x = 1 := by
            simpa [tsum_fintype, Fintype.sum_unique,
              Subsingleton.elim default x] using PMF.tsum_coe p
          rw [hsum ℒ, hsum ℒ']
        rw [heq, dist_self]; positivity
      · -- `k = 1`: direct coupling on `mask = fun _ => none` (prob `1 - β`) gives `dist ≤ β`!
        have hdist_le : dist ℒ ℒ' ≤ β := by
          -- `ℒ' = (1 - β) * ℒ + β * ...`, so `dist ℒ ℒ' ≤ 1 - (1 - β) = β`!
          have hbind := dist_bind_right_le (coveringMaskDist 1 β hβ0 hβ1)
            (fun _ => ℒ)
            (fun mask =>
              have := nonempty_subspace_le_maskSubspace hℓ mask
              (uniformOfFintype {L : GrassmannVertex (ZMod 2) (F2Vec (3 * 1)) ℓ //
                L.1 ≤ maskSubspace mask}).map Subtype.val)
          have hlhs : ((coveringMaskDist 1 β hβ0 hβ1).bind fun _ => ℒ) = ℒ := by
            ext x; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          rw [hlhs, ← coveringDist'_eq_bind 1 ℓ hℓ β hβ0 hβ1] at hbind
          refine hbind.trans ?_
          -- For `mask₀ = fun _ => none`, `maskSubspace mask₀ = ⊤`, so `dist ℒ _ = 0`!
          let mask₀ : Fin 1 → Option (Fin 3) := fun _ => none
          have htop₀ : maskSubspace mask₀ = ⊤ := by
            rw [eq_top_iff]; intro x _ idx hfalse
            simp [maskKeeps_eq, mask₀] at hfalse
          have hdist0 : dist ℒ (have := nonempty_subspace_le_maskSubspace hℓ mask₀
              (uniformOfFintype {L : GrassmannVertex (ZMod 2) (F2Vec (3 * 1)) ℓ //
                L.1 ≤ maskSubspace mask₀}).map Subtype.val) = 0 := by
            rw [dist_eq_zero]; ext L
            have : Nonempty (GrassmannVertex (ZMod 2) (F2Vec (3 * 1)) ℓ) :=
              nonempty_grassmannVertex_f2 (by omega)
            dsimp only [ℒ]
            rw [coveringDist_eq_uniform, uniformOfFintype_apply, PMF.map_apply, tsum_fintype]
            have hLle : L.1 ≤ maskSubspace mask₀ := by rw [htop₀]; exact le_top
            rw [Finset.sum_eq_single ⟨L, hLle⟩]
            · simp only [↓reduceIte, uniformOfFintype_apply]
              congr 2
              exact (Fintype.card_congr
                { toFun := Subtype.val
                  invFun := fun M => ⟨M, by rw [htop₀]; exact le_top⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }).symm
            · intro a _ hne; rw [ite_eq_right]; intro h; exact hne (Subtype.ext h.symm)
            · intro h; exact absurd (Finset.mem_univ _) h
          have hprob0 : (coveringMaskDist 1 β hβ0 hβ1 mask₀).toReal = 1 - β := by
            rw [coveringMaskDist_eq_iid, Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod,
              Fin.prod_univ_one, coveringMaskSingle_none hβ0 hβ1]
          calc ∑ mask, (coveringMaskDist 1 β hβ0 hβ1 mask).toReal * dist ℒ _
              ≤ ∑ mask, (coveringMaskDist 1 β hβ0 hβ1 mask).toReal * (if mask =
                mask₀ then 0 else 1) := by
                refine Finset.sum_le_sum fun mask _ =>
                  mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                split_ifs with hm
                · subst hm; exact hdist0.le
                · exact Cslib.Probability.PMF.dist_le_one _ _
            _ = 1 - (coveringMaskDist 1 β hβ0 hβ1 mask₀).toReal := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mask₀), ite_eq_left rfl, mul_zero,
                  zero_add]
                have hrest : ∑ mask ∈ Finset.univ.erase mask₀,
                    (coveringMaskDist 1 β hβ0 hβ1 mask).toReal * (if mask = mask₀ then 0 else 1) =
                    ∑ mask ∈ Finset.univ.erase mask₀, (coveringMaskDist 1 β hβ0 hβ1 mask).toReal :=
                  Finset.sum_congr rfl fun mask hm => by rw [ite_eq_right (Finset.mem_erase.1 hm).1,
                    mul_one]
                rw [hrest]
                have hsum := Cslib.Probability.PMF.sum_toReal (coveringMaskDist 1 β hβ0 hβ1)
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mask₀)] at hsum
                linarith
            _ = β := by rw [hprob0]; ring
        have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 4) := one_le_pow₀ (by norm_num)
        calc dist ℒ ℒ' ≤ β := hdist_le
          _ ≤ β * Real.sqrt (1 : ℕ) * (2 : ℝ) ^ (ℓ + 4) := by
              simp only [Nat.cast_one, Real.sqrt_one, mul_one]; nlinarith
    · -- `2 ≤ k`, `β * √k < 2^(-k)`: split `mask` by `wt mask = #{i | (mask i).isSome}` (`0,1,≥2`).
      let wt (mask : Fin k → Option (Fin 3)) : ℕ :=
        (Finset.univ.filter fun i : Fin k => (mask i).isSome).card
      let μ (mask : Fin k → Option (Fin 3)) : PMF (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :=
        have := nonempty_subspace_le_maskSubspace hℓ mask
        (uniformOfFintype {L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
          L.1 ≤ maskSubspace mask}).map Subtype.val
      -- Weight 0: `mask₀ = fun _ => none`, `μ mask₀ = ℒ`!
      let mask₀ : Fin k → Option (Fin 3) := fun _ => none
      have hμ0 : μ mask₀ = ℒ := by
        have htop₀ : maskSubspace mask₀ = ⊤ := by
          rw [eq_top_iff]; intro x _ idx hfalse; simp [maskKeeps_eq, mask₀] at hfalse
        ext L
        have : Nonempty (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :=
          nonempty_grassmannVertex_f2 (by omega)
        dsimp only [ℒ]
        rw [coveringDist_eq_uniform, uniformOfFintype_apply, PMF.map_apply, tsum_fintype]
        have hLle : L.1 ≤ maskSubspace mask₀ := by rw [htop₀]; exact le_top
        rw [Finset.sum_eq_single ⟨L, hLle⟩]
        · simp only [↓reduceIte, uniformOfFintype_apply]
          congr 2
          exact Fintype.card_congr
            { toFun := Subtype.val
              invFun := fun M => ⟨M, by rw [htop₀]; exact le_top⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        · intro a _ hne; rw [ite_eq_right]; intro h; exact hne (Subtype.ext h.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Weight 1: `mask₁ i r := Function.update mask₀ i (some r)` (all have identical weight `(β/3)
      -- * (1-β)^(k-1)`!).
      let mask₁ (i : Fin k) (r : Fin 3) : Fin k → Option (Fin 3) :=
        Function.update mask₀ i (some r)
      have hmask₁_prob (i : Fin k) (r : Fin 3) :
          (coveringMaskDist k β hβ0 hβ1 (mask₁ i r)).toReal = (β / 3) * (1 - β) ^ (k - 1) := by
        rw [coveringMaskDist_eq_iid, Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hi : (coveringMaskSingle β hβ0 hβ1 (mask₁ i r i)).toReal = β / 3 := by
          simp [mask₁, coveringMaskSingle_some hβ0 hβ1]
        have hrest : ∏ j ∈ Finset.univ.erase i,
          (coveringMaskSingle β hβ0 hβ1 (mask₁ i r j)).toReal =
            (1 - β) ^ (k - 1) := by
          have hc : ∀ j ∈ Finset.univ.erase i,
              (coveringMaskSingle β hβ0 hβ1 (mask₁ i r j)).toReal = 1 - β := by
            intro j hj
            simp [mask₁, (Finset.mem_erase.1 hj).1, mask₀, coveringMaskSingle_none hβ0 hβ1]
          rw [Finset.prod_congr rfl hc, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [hi, hrest]
      -- Compute `dist ℒ ℒ'` directly from `∑ L, |ℒ'(L) - ℒ(L)| / 2` by triangle inequality on `wt =
      -- 0`, `wt = 1`, `wt ≥ 2`!
      let w0 : ℝ := (1 - β) ^ k
      let w1 : ℝ := (k : ℝ) * β * (1 - β) ^ (k - 1)
      let w2 : ℝ := ∑ mask ∈ Finset.univ.filter fun m => 2 ≤ wt m,
        (coveringMaskDist k β hβ0 hβ1 mask).toReal
      have hw0_eq : (coveringMaskDist k β hβ0 hβ1 mask₀).toReal = w0 := by
        rw [coveringMaskDist_eq_iid, Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
        simp [mask₀, coveringMaskSingle_none hβ0 hβ1, w0]
      have hwt0_iff (m : Fin k → Option (Fin 3)) : wt m = 0 ↔ m = mask₀ := by
        simp only [wt, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
          forall_true_left, Option.not_isSome_iff_eq_none]
        exact ⟨fun h => funext h, fun h i => by rw [h]⟩
      have hwt1_bij : (Finset.univ.filter fun m : Fin k → Option (Fin 3) => wt m = 1) =
          (Finset.univ : Finset (Fin k × Fin 3)).image fun p => mask₁ p.1 p.2 := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h1
          obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
          have his : (m i).isSome := by
            have : i ∈ Finset.univ.filter fun j => (m j).isSome := by rw [hi]; simp
            exact (Finset.mem_filter.1 this).2
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 his
          refine ⟨(i, r), ?_⟩
          funext j
          by_cases hj : j = i
          · subst hj; simp [mask₁, hr]
          · have hnot : j ∉ Finset.univ.filter fun j' => (m j').isSome := by rw [hi]; simp [hj]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Option.not_isSome_iff_eq_none] at hnot
            simp [mask₁, hj, mask₀, hnot]
        · rintro ⟨⟨i, r⟩, rfl⟩
          have hf : (Finset.univ.filter fun j : Fin k => (mask₁ i r j).isSome) = {i} := by
            ext j; by_cases hj : j = i <;> simp [mask₁, hj, mask₀]
          simp [wt, hf]
      have hmask₁_inj : Function.Injective (fun p : Fin k × Fin 3 => mask₁ p.1 p.2) := by
        intro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ h
        have hi : i₁ = i₂ := by
          by_contra hne
          have := congrFun h i₁
          simp [mask₁, hne, mask₀] at this
        subst hi
        have hr := congrFun h i₁
        simp only [mask₁, Function.update_self, Option.some.injEq] at hr
        exact Prod.ext rfl hr
      have hdisj01 : Disjoint (Finset.univ.filter fun m => wt m = 0)
          (Finset.univ.filter fun m => wt m = 1) :=
        Finset.disjoint_filter.2 fun _ _ h0 h1 => by omega
      have hdisj012 : Disjoint ((Finset.univ.filter fun m => wt m = 0) ∪
          (Finset.univ.filter fun m => wt m = 1)) (Finset.univ.filter fun m => 2 ≤ wt m) :=
        Finset.disjoint_left.2 fun m hm1 hm2 => by
          have h2 := (Finset.mem_filter.1 hm2).2
          rcases Finset.mem_union.1 hm1 with h0 | h1
          · have := (Finset.mem_filter.1 h0).2; omega
          · have := (Finset.mem_filter.1 h1).2; omega
      have huniv : ((Finset.univ.filter fun m => wt m = 0) ∪
          (Finset.univ.filter fun m => wt m = 1)) ∪ (Finset.univ.filter fun m => 2 ≤ wt m) =
          Finset.univ := by
        ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; omega
      have hw_sum : w0 + w1 + w2 = 1 := by
        have hpart := Cslib.Probability.PMF.sum_toReal (coveringMaskDist k β hβ0 hβ1)
        rw [← huniv, Finset.sum_union hdisj012, Finset.sum_union hdisj01] at hpart
        have hs0 : ∑ m ∈ Finset.univ.filter fun m => wt m = 0,
            (coveringMaskDist k β hβ0 hβ1 m).toReal = w0 := by
          have : (Finset.univ.filter fun m => wt m = 0) = {mask₀} := by ext m; simp [hwt0_iff]
          rw [this, Finset.sum_singleton, hw0_eq]
        have hs1 : ∑ m ∈ Finset.univ.filter fun m => wt m = 1,
            (coveringMaskDist k β hβ0 hβ1 m).toReal = w1 := by
          rw [hwt1_bij, Finset.sum_image (fun _ _ _ _ h => hmask₁_inj h)]
          simp_rw [hmask₁_prob, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, nsmul_eq_mul, w1]
          push_cast; ring
        linarith
      -- Bound `w2 ≤ (k * β)^2`: `1 - (1 - β)^k - k β (1 - β)^{k-1} ≤ (k β)^2` by induction on `k`!
      have hw2_le : w2 ≤ ((k : ℝ) * β) ^ 2 := by
        have hind : ∀ n : ℕ, 1 ≤ n →
            1 - (1 - β) ^ n - (n : ℝ) * β * (1 - β) ^ (n - 1) ≤ ((n : ℝ) * β) ^ 2 := by
          intro n hn
          induction n with
          | zero => omega
          | succ m ih =>
            rcases Nat.eq_zero_or_pos m with rfl | hm
            · simp only [zero_add, pow_one, sub_sub_cancel, Nat.cast_one, one_mul, tsub_self,
                pow_zero, mul_one, sub_self]
              positivity
            · have hih := ih hm
              have h1 : (1 - β) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
              have h2 : (1 - β) ^ (m - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
              have hpow : (1 - β) ^ m = (1 - β) * (1 - β) ^ (m - 1) := by
                cases m with
                | zero => omega
                | succ r => simp [pow_succ']
              have hnn : 0 ≤ (1 - β) ^ (m - 1) := pow_nonneg (by linarith) _
              push_cast
              have hident :
                  1 - (1 - β) ^ (m + 1) - ((m : ℝ) + 1) * β * (1 - β) ^ m =
                  (1 - (1 - β) ^ m - (m : ℝ) * β * (1 - β) ^ (m - 1)) +
                    (m : ℝ) * β ^ 2 * (1 - β) ^ (m - 1) := by
                rw [pow_succ', hpow]; ring
              rw [hident]
              have hstep : (m : ℝ) * β ^ 2 * (1 - β) ^ (m - 1) ≤ (m : ℝ) * β ^ 2 :=
                mul_le_of_le_one_right (by positivity) h2
              nlinarith [sq_nonneg β]
        have := hind k (by omega)
        linarith
      -- Bound `dist ℒ ℒ_1 ≤ 2^ℓ / √k` where `ℒ_1` is the uniform mixture of `μ (mask₁ i r)`!
      have : Nonempty (Fin k × Fin 3) := ⟨(⟨0, by omega⟩, 0)⟩
      let ℒ_1 : PMF (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :=
        (uniformOfFintype (Fin k × Fin 3)).bind fun p => μ (mask₁ p.1 p.2)
      have hdist_split : dist ℒ ℒ' ≤ w1 * dist ℒ ℒ_1 + w2 := by
        rw [Cslib.Probability.PMF.dist_eq, Cslib.Probability.PMF.dist_eq]
        -- Express `ℒ'(L) - ℒ(L) = w1 * (ℒ_1(L) - ℒ(L)) + ∑_{wt ≥ 2} p(m) * (μ m L - ℒ L)`!
        have hdiff (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :
            (ℒ L).toReal - (ℒ' L).toReal =
              w1 * ((ℒ L).toReal - (ℒ_1 L).toReal) +
                ∑ m ∈ Finset.univ.filter fun m => 2 ≤ wt m,
                  (coveringMaskDist k β hβ0 hβ1 m).toReal * ((ℒ L).toReal - (μ m L).toReal) := by
          have hℒ'_exp : (ℒ' L).toReal =
              w0 * (ℒ L).toReal + w1 * (ℒ_1 L).toReal +
                ∑ m ∈ Finset.univ.filter fun m => 2 ≤ wt m,
                  (coveringMaskDist k β hβ0 hβ1 m).toReal * (μ m L).toReal := by
            rw [show ℒ' = (coveringMaskDist k β hβ0 hβ1).bind μ from
                coveringDist'_eq_bind k ℓ hℓ β hβ0 hβ1,
              Cslib.Probability.PMF.bind_apply_toReal]
            conv_lhs => rw [← huniv, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
            have hs0 : ∑ m ∈ Finset.univ.filter fun m => wt m = 0,
                (coveringMaskDist k β hβ0 hβ1 m).toReal * (μ m L).toReal = w0 * (ℒ L).toReal := by
              have : (Finset.univ.filter fun m => wt m = 0) = {mask₀} := by ext m; simp [hwt0_iff]
              rw [this, Finset.sum_singleton, hw0_eq, hμ0]
            have hs1 : ∑ m ∈ Finset.univ.filter fun m => wt m = 1,
                (coveringMaskDist k β hβ0 hβ1 m).toReal * (μ m L).toReal = w1 * (ℒ_1 L).toReal := by
              rw [hwt1_bij, Finset.sum_image (fun _ _ _ _ h => hmask₁_inj h),
                Cslib.Probability.PMF.bind_apply_toReal]
              simp_rw [hmask₁_prob, uniformOfFintype_apply, ENNReal.toReal_inv,
                ENNReal.toReal_natCast,
                Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
              dsimp only [w1]; field_simp [hkpos]
            rw [hs0, hs1]
          rw [hℒ'_exp]
          calc (ℒ L).toReal - (w0 * (ℒ L).toReal + w1 * (ℒ_1 L).toReal +
                ∑ m ∈ Finset.univ.filter fun m => 2 ≤ wt m,
                  (coveringMaskDist k β hβ0 hβ1 m).toReal * (μ m L).toReal)
              = (w0 + w1 + w2) * (ℒ L).toReal - (w0 * (ℒ L).toReal + w1 * (ℒ_1 L).toReal +
                ∑ m ∈ Finset.univ.filter fun m => 2 ≤ wt m,
                  (coveringMaskDist k β hβ0 hβ1 m).toReal * (μ m L).toReal) := by
                  rw [hw_sum, one_mul]
            _ = _ := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
                dsimp only [w2]; ring
        have htri (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :
            |(ℒ L).toReal - (ℒ' L).toReal| ≤
              w1 * |(ℒ L).toReal - (ℒ_1 L).toReal| +
                ∑ m ∈ Finset.univ.filter fun m => 2 ≤ wt m,
                  (coveringMaskDist k β hβ0 hβ1 m).toReal * |(ℒ L).toReal - (μ m L).toReal| := by
          rw [hdiff L]
          have hw1_nn : 0 ≤ w1 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hβ0)
            (pow_nonneg (by linarith) _)
          calc _ ≤ |w1 * ((ℒ L).toReal - (ℒ_1 L).toReal)| +
                |∑ m ∈ Finset.univ.filter fun m => 2 ≤ wt m,
                  (coveringMaskDist k β hβ0 hβ1 m).toReal * ((ℒ L).toReal - (μ m L).toReal)| :=
                abs_add_le _ _
            _ ≤ w1 * |(ℒ L).toReal - (ℒ_1 L).toReal| +
                ∑ m ∈ Finset.univ.filter fun m => 2 ≤ wt m,
                  |(coveringMaskDist k β hβ0 hβ1 m).toReal * ((ℒ L).toReal - (μ m L).toReal)| := by
                rw [abs_mul, abs_of_nonneg hw1_nn]
                gcongr; exact Finset.abs_sum_le_sum_abs _ _
            _ = _ := by
                congr 1; refine Finset.sum_congr rfl fun m _ => ?_
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        calc (∑ L, |(ℒ L).toReal - (ℒ' L).toReal|) / 2
            ≤ (∑ L, (w1 * |(ℒ L).toReal - (ℒ_1 L).toReal| +
                ∑ m ∈ Finset.univ.filter fun m => 2 ≤ wt m,
                  (coveringMaskDist k β hβ0 hβ1 m).toReal * |(ℒ L).toReal - (μ m L).toReal|)) / 2 :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum fun L _ => htri L) (by norm_num)
          _ = w1 * ((∑ L, |(ℒ L).toReal - (ℒ_1 L).toReal|) / 2) +
                ∑ m ∈ Finset.univ.filter fun m => 2 ≤ wt m,
                  (coveringMaskDist k β hβ0 hβ1 m).toReal * dist ℒ (μ m) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
              congr 1
              rw [Finset.sum_comm, Finset.sum_div]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [← Finset.mul_sum, mul_div_assoc, Cslib.Probability.PMF.dist_eq]
          _ ≤ w1 * ((∑ L, |(ℒ L).toReal - (ℒ_1 L).toReal|) / 2) + w2 := by
              gcongr
              calc _ ≤ ∑ m ∈ Finset.univ.filter fun m => 2 ≤ wt m,
                    (coveringMaskDist k β hβ0 hβ1 m).toReal * 1 :=
                    Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
                      (Cslib.Probability.PMF.dist_le_one _ _) ENNReal.toReal_nonneg
                _ = w2 := by simp [w2]
      -- Now prove `dist ℒ ℒ_1 ≤ 2 ^ ℓ / √k` by Cauchy-Schwarz + `qBinom_codim2_neg_corr`!
      have hdist_L1 : dist ℒ ℒ_1 ≤ (2 : ℝ) ^ ℓ / Real.sqrt k := by
        -- Let `M := |G(𝔽₂^{3k}, ℓ)| = qBinom 2 (3k) ℓ`, `M₁ := qBinom 2 (3k-2) ℓ`, `p₁ := M₁ / M`.
        set M : ℝ := qBinom 2 (3 * k) ℓ
        set M₁ : ℝ := qBinom 2 (3 * k - 2) ℓ
        set M₂ : ℝ := qBinom 2 (3 * k - 4) ℓ
        have hM_eq : (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) : ℝ) = M := by
          have := card_grassmannVertex (F := ZMod 2) (V := F2Vec (3 * k)) (ℓ := ℓ) (by
            rw [Module.finrank_pi, Fintype.card_fin]; omega)
          rw [ZMod.card, Module.finrank_pi, Fintype.card_fin] at this; exact this
        have hM_pos : 0 < M := by
          rw [← hM_eq]
          exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 (nonempty_grassmannVertex_f2 (by omega)))
        let eCoord : Fin k × Fin 3 ≃ Fin (3 * k) :=
          finProdFinEquiv.trans (finCongr (Nat.mul_comm k 3))
        have hmask_e (m : Fin k → Option (Fin 3)) (q : Fin k × Fin 3) :
            maskKeeps m (eCoord q) =
              match m q.1 with
              | none => true
              | some r => decide (q.2 = r) := by
          rw [maskKeeps_eq]
          have hcast : finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 3 k) (eCoord q)) = q := by
            simp [eCoord]
          rw [hcast]
          cases m q.1 <;> rfl
        have hdim_m1 (p : Fin k × Fin 3) :
            Module.finrank (ZMod 2) (maskSubspace (mask₁ p.1 p.2)) = 3 * k - 2 := by
          rw [finrank_maskSubspace, ← Finset.card_map eCoord.symm.toEmbedding]
          have himg : (Finset.univ.filter fun idx : Fin (3 * k) =>
              maskKeeps (mask₁ p.1 p.2) idx = true).map eCoord.symm.toEmbedding =
              Finset.univ.filter fun q : Fin k × Fin 3 => q.1 ≠ p.1 ∨ q.2 = p.2 := by
            ext ⟨i, r⟩
            simp only [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_filter, Finset.mem_univ,
              true_and, hmask_e]
            by_cases hi : i = p.1
            · subst hi; simp [mask₁]
            · simp [mask₁, hi, mask₀]
          rw [himg]
          have hcompl : (Finset.univ.filter fun q : Fin k × Fin 3 => ¬ (q.1 ≠ p.1 ∨
            q.2 = p.2)).card = 2 := by
            have heq : (Finset.univ.filter fun q : Fin k × Fin 3 => ¬ (q.1 ≠ p.1 ∨ q.2 = p.2)) =
                (Finset.univ.erase p.2).image fun r => (p.1, r) := by
              ext ⟨i, r⟩; simp [eq_comm, and_comm]
            rw [heq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          have htot := Finset.card_filter_add_card_filter_not (s :=
            (Finset.univ : Finset (Fin k × Fin 3)))
            (p := fun q => q.1 ≠ p.1 ∨ q.2 = p.2)
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            hcompl] at htot
          omega
        have hcard_sub (W : Submodule (ZMod 2) (F2Vec (3 * k))) (hW : ℓ ≤
          Module.finrank (ZMod 2) W) :
            ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ => L.1 ≤
              W).card : ℝ) =
              qBinom 2 (Module.finrank (ZMod 2) W) ℓ :=
          card_subspaces_le_eq_qBinom W hW
        have hM1_pos : 0 < M₁ := by
          have := hcard_sub (maskSubspace (mask₁ ⟨0, by omega⟩ 0))
            (by rw [hdim_m1 (⟨0, by omega⟩, 0)]; omega)
          rw [hdim_m1 (⟨0, by omega⟩, 0)] at this; dsimp only [M₁]; rw [← this]
          exact Nat.cast_pos.2 (Finset.card_pos.2 (by
            obtain ⟨⟨L, hL⟩⟩ := nonempty_subspace_le_maskSubspace hℓ (mask₁ ⟨0, by omega⟩ 0)
            exact ⟨L, Finset.mem_filter.2 ⟨Finset.mem_univ _, hL⟩⟩))
        have hdim_inter (p₁ p₂ : Fin k × Fin 3) (hne : p₁.1 ≠ p₂.1) :
            Module.finrank (ZMod 2)
              ↥(maskSubspace (mask₁ p₁.1 p₁.2) ⊓ maskSubspace (mask₁ p₂.1 p₂.2)) =
              3 * k - 4 := by
          let m12 : Fin k → Option (Fin 3) := Function.update (mask₁ p₁.1 p₁.2) p₂.1 (some p₂.2)
          have hsub_eq : maskSubspace (mask₁ p₁.1 p₁.2) ⊓ maskSubspace (mask₁ p₂.1 p₂.2) =
              maskSubspace m12 := by
            ext x
            simp only [Submodule.mem_inf, mem_maskSubspace]
            constructor
            · intro ⟨h1, h2⟩ idx hf
              obtain ⟨q, rfl⟩ := eCoord.surjective idx
              rw [hmask_e] at hf
              by_cases hq2 : q.1 = p₂.1
              · apply h2 (eCoord q); rw [hmask_e]; simpa [m12, mask₁, hq2] using hf
              · apply h1 (eCoord q); rw [hmask_e]; simpa [m12, mask₁, hq2] using hf
            · intro h
              refine ⟨fun idx hf => h idx ?_, fun idx hf => h idx ?_⟩
              · obtain ⟨q, rfl⟩ := eCoord.surjective idx
                rw [hmask_e] at hf ⊢
                have hq1 : q.1 = p₁.1 := by
                  by_contra hc; simp [mask₁, hc, mask₀] at hf
                have hq2 : q.1 ≠ p₂.1 := hq1 ▸ hne
                simpa [m12, hq2] using hf
              · obtain ⟨q, rfl⟩ := eCoord.surjective idx
                rw [hmask_e] at hf ⊢
                have hq2 : q.1 = p₂.1 := by
                  by_contra hc; simp [mask₁, hc, mask₀] at hf
                simpa [m12, mask₁, hq2] using hf
          rw [hsub_eq, finrank_maskSubspace, ← Finset.card_map eCoord.symm.toEmbedding]
          have himg : (Finset.univ.filter fun idx : Fin (3 * k) => maskKeeps m12 idx = true).map
              eCoord.symm.toEmbedding = Finset.univ.filter fun q : Fin k × Fin 3 =>
                (q.1 ≠ p₁.1 ∨ q.2 = p₁.2) ∧ (q.1 ≠ p₂.1 ∨ q.2 = p₂.2) := by
            ext ⟨i, r⟩
            simp only [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_filter, Finset.mem_univ,
              true_and, hmask_e]
            by_cases h2 : i = p₂.1
            · subst h2; simp [m12, hne.symm]
            · by_cases h1 : i = p₁.1
              · subst h1; simp [m12, mask₁, h2]
              · simp [m12, mask₁, h1, h2, mask₀]
          rw [himg]
          have hcompl : (Finset.univ.filter fun q : Fin k × Fin 3 =>
              ¬ ((q.1 ≠ p₁.1 ∨ q.2 = p₁.2) ∧ (q.1 ≠ p₂.1 ∨ q.2 = p₂.2))).card = 4 := by
            let A := (Finset.univ.erase p₁.2).image fun r => (p₁.1, r)
            let B := (Finset.univ.erase p₂.2).image fun r => (p₂.1, r)
            have heq : (Finset.univ.filter fun q : Fin k × Fin 3 =>
                ¬ ((q.1 ≠ p₁.1 ∨ q.2 = p₁.2) ∧ (q.1 ≠ p₂.1 ∨ q.2 = p₂.2))) = A ∪ B := by
              ext ⟨i, r⟩; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_union, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq,
                not_and_or, not_or, not_ne_iff, and_true]
              constructor
              · rintro (⟨rfl, hr⟩ | ⟨rfl, hr⟩)
                · left; exact ⟨r, hr, rfl, rfl⟩
                · right; exact ⟨r, hr, rfl, rfl⟩
              · rintro (⟨r', hr', rfl, rfl⟩ | ⟨r', hr', rfl, rfl⟩)
                · left; exact ⟨rfl, hr'⟩
                · right; exact ⟨rfl, hr'⟩
            have hd : Disjoint A B := Finset.disjoint_left.2 fun q hq1 hq2 => by
              obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hq1
              obtain ⟨_, _, h⟩ := Finset.mem_image.1 hq2
              exact hne (congrArg Prod.fst h).symm
            rw [heq, Finset.card_union_of_disjoint hd,
              Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
              Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
              Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          have htot := Finset.card_filter_add_card_filter_not (s :=
            (Finset.univ : Finset (Fin k × Fin 3)))
            (p := fun q => (q.1 ≠ p₁.1 ∨ q.2 = p₁.2) ∧ (q.1 ≠ p₂.1 ∨ q.2 = p₂.2))
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            hcompl] at htot
          omega
        -- Now compute `∑ L, ((ℒ_1 L).toReal - 1 / M)^2 ≤ (M / M₁ - 1) / (k * M) ≤ 2 * 4^ℓ / (k *
        -- M)`!
        have hℒ_val (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) : (ℒ L).toReal = 1 / M := by
          have : Nonempty (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :=
            nonempty_grassmannVertex_f2 (by omega)
          dsimp only [ℒ]
          rw [coveringDist_eq_uniform, uniformOfFintype_apply, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, hM_eq, one_div]
        have hμ1_val (p : Fin k × Fin 3) (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :
            (μ (mask₁ p.1 p.2) L).toReal =
              if L.1 ≤ maskSubspace (mask₁ p.1 p.2) then 1 / M₁ else 0 := by
          have hcard_eq : (Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
              L'.1 ≤ maskSubspace (mask₁ p.1 p.2)} : ℝ) = M₁ := by
            have := hcard_sub (maskSubspace (mask₁ p.1 p.2)) (by rw [hdim_m1 p]; omega)
            rw [hdim_m1 p] at this; dsimp only [M₁]; rw [← this]
            congr 1; exact Fintype.card_subtype _
          by_cases hL : L.1 ≤ maskSubspace (mask₁ p.1 p.2)
          · rw [ite_eq_left hL]
            have h1 : μ (mask₁ p.1 p.2) L =
              (Fintype.card {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
                L'.1 ≤ maskSubspace (mask₁ p.1 p.2)} : ℝ≥0∞)⁻¹ := by
              dsimp only [μ]; rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single ⟨L, hL⟩]
              · simp [uniformOfFintype_apply]
              · intro a _ hne; rw [ite_eq_right]; intro h; exact hne (Subtype.ext h.symm)
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h1, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_eq, one_div]
          · rw [ite_eq_right hL]
            have h0 : μ (mask₁ p.1 p.2) L = 0 := by
              dsimp only [μ]; rw [PMF.map_apply, tsum_fintype]
              apply Finset.sum_eq_zero; intro a _; rw [ite_eq_right]; intro h; exact hL (h ▸ a.2)
            rw [h0, ENNReal.toReal_zero]
        have hℒ1_val (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :
            (ℒ_1 L).toReal =
              (1 / (3 * (k : ℝ))) * ∑ p : Fin k × Fin 3,
                if L.1 ≤ maskSubspace (mask₁ p.1 p.2) then 1 / M₁ else 0 := by
          rw [Cslib.Probability.PMF.bind_apply_toReal]
          simp_rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, hμ1_val,
            ← Finset.mul_sum, one_div, mul_comm (k : ℝ)]
        -- Second moment `∑ L, (ℒ_1 L)^2`!
        have hsum_sq : ∑ L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ, (ℒ_1 L).toReal ^ 2 ≤
            1 / M + 1 / ((k : ℝ) * M₁) := by
          have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
          let f (p : Fin k × Fin 3) (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) : ℝ :=
            if L.1 ≤ maskSubspace (mask₁ p.1 p.2) then 1 / M₁ else 0
          have hpair_sum (p₁ p₂ : Fin k × Fin 3) :
              ∑ L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ, f p₁ L * f p₂ L ≤
                if p₁.1 = p₂.1 then 1 / M₁ else 1 / M := by
            have heq_f : ∀ L, f p₁ L * f p₂ L =
                if L.1 ≤ maskSubspace (mask₁ p₁.1 p₁.2) ⊓ maskSubspace (mask₁ p₂.1 p₂.2) then
                  (1 / M₁) ^ 2 else 0 := fun L => by
              dsimp only [f]; by_cases h1 : L.1 ≤ maskSubspace (mask₁ p₁.1 p₁.2) <;>
                by_cases h2 : L.1 ≤ maskSubspace (mask₁ p₂.1 p₂.2) <;>
                simp [h1, h2, le_inf_iff, sq]
            simp_rw [heq_f, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              nsmul_eq_mul]
            by_cases hsame : p₁.1 = p₂.1
            · rw [ite_eq_left hsame]
              have hcard_le :
                  ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
                    L.1 ≤ maskSubspace (mask₁ p₁.1 p₁.2) ⊓
                      maskSubspace (mask₁ p₂.1 p₂.2)).card : ℝ) ≤ M₁ := by
                have hsub :
                    (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
                      L.1 ≤ maskSubspace (mask₁ p₁.1 p₁.2) ⊓
                        maskSubspace (mask₁ p₂.1 p₂.2)) ⊆
                    Finset.univ.filter fun L => L.1 ≤ maskSubspace (mask₁ p₁.1 p₁.2) :=
                  fun _ hL => Finset.mem_filter.2 ⟨Finset.mem_univ _,
                    (Finset.mem_filter.1 hL).2.trans inf_le_left⟩
                have hc := hcard_sub (maskSubspace (mask₁ p₁.1 p₁.2)) (by rw [hdim_m1 p₁]; omega)
                rw [hdim_m1 p₁] at hc
                calc _ ≤ ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
                      L.1 ≤ maskSubspace (mask₁ p₁.1 p₁.2)).card : ℝ) := by
                        exact_mod_cast Finset.card_le_card hsub
                  _ = M₁ := hc
              calc _ ≤ M₁ * (1 / M₁) ^ 2 := mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
                _ = 1 / M₁ := by field_simp [hM1_pos.ne']
            · rw [ite_eq_right hsame]
              have hc := hcard_sub (maskSubspace (mask₁ p₁.1 p₁.2) ⊓ maskSubspace (mask₁ p₂.1 p₂.2))
                (by rw [hdim_inter p₁ p₂ hsame]; omega)
              rw [hdim_inter p₁ p₂ hsame] at hc
              rw [hc]
              have hnc := qBinom_codim2_neg_corr (k := k) (ℓ := ℓ) (by omega)
              calc M₂ * (1 / M₁) ^ 2 = M₂ / M₁ ^ 2 := by ring
                _ ≤ 1 / M := by
                    rw [div_le_div_iff₀ (sq_pos_of_pos hM1_pos) hM_pos]; linarith
          have hbody (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :
              (ℒ_1 L).toReal ^ 2 = (1 / (3 * (k : ℝ))) ^ 2 *
                ∑ p₁ : Fin k × Fin 3, ∑ p₂ : Fin k × Fin 3, f p₁ L * f p₂ L := by
            rw [hℒ1_val, mul_pow]
            congr 1
            change (∑ p : Fin k × Fin 3, f p L) ^ 2 = _
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p₁ _ => Finset.mul_sum ..
          simp_rw [hbody]
          rw [← Finset.mul_sum]
          have hswap : ∑ L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ,
              ∑ p₁ : Fin k × Fin 3, ∑ p₂ : Fin k × Fin 3, f p₁ L * f p₂ L =
              ∑ p₁ : Fin k × Fin 3, ∑ p₂ : Fin k × Fin 3,
                ∑ L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ, f p₁ L * f p₂ L := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
          rw [hswap]
          have htot_le :
              ∑ p₁ : Fin k × Fin 3, ∑ p₂ : Fin k × Fin 3,
                ∑ L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ, f p₁ L * f p₂ L ≤
              ∑ p₁ : Fin k × Fin 3, ∑ p₂ : Fin k × Fin 3,
                if p₁.1 = p₂.1 then 1 / M₁ else 1 / M :=
            Finset.sum_le_sum fun p₁ _ => Finset.sum_le_sum fun p₂ _ => hpair_sum p₁ p₂
          have heval_rhs :
              (∑ p₁ : Fin k × Fin 3, ∑ p₂ : Fin k × Fin 3,
                if p₁.1 = p₂.1 then (1 / M₁ : ℝ) else (1 / M : ℝ)) ≤
              9 * (k : ℝ) * (1 / M₁) + (3 * (k : ℝ)) ^ 2 * (1 / M) := by
            have hinner (p₁ : Fin k × Fin 3) :
                (∑ p₂ : Fin k × Fin 3, if p₁.1 = p₂.1 then (1 / M₁ : ℝ) else (1 / M : ℝ)) ≤
                3 * (1 / M₁) + 3 * (k : ℝ) * (1 / M) := by
              rw [Fintype.sum_prod_type]
              have hrow (i : Fin k) :
                  (∑ _r : Fin 3, if p₁.1 = i then (1 / M₁ : ℝ) else (1 / M : ℝ)) =
                    if p₁.1 = i then 3 * (1 / M₁) else 3 * (1 / M) := by
                split_ifs <;> simp
              simp_rw [hrow]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₁.1), ite_eq_left rfl]
              have hrest : ∑ i ∈ Finset.univ.erase p₁.1,
                  (if p₁.1 = i then 3 * (1 / M₁) else 3 * (1 / M)) =
                    ((k - 1 : ℕ) : ℝ) * (3 * (1 / M)) := by
                have h1 : ∀ i ∈ Finset.univ.erase p₁.1,
                    (if p₁.1 = i then 3 * (1 / M₁) else 3 * (1 / M)) = 3 * (1 / M) :=
                  fun i hi => ite_eq_right (Finset.mem_erase.1 hi).1.symm
                rw [Finset.sum_congr rfl h1, Finset.sum_const,
                  Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
              rw [hrest]
              have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
              nlinarith [div_nonneg zero_le_one hM_pos.le]
            calc _ ≤ ∑ _p₁ : Fin k × Fin 3, (3 * (1 / M₁) + 3 * (k : ℝ) * (1 / M)) :=
                  Finset.sum_le_sum fun p₁ _ => hinner p₁
              _ = 9 * (k : ℝ) * (1 / M₁) + (3 * (k : ℝ)) ^ 2 * (1 / M) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                    Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
          calc (1 / (3 * (k : ℝ))) ^ 2 * _ ≤
                (1 / (3 * (k : ℝ))) ^ 2 * (9 * (k : ℝ) * (1 / M₁) + (3 * (k : ℝ)) ^ 2 * (1 / M)) :=
                mul_le_mul_of_nonneg_left (htot_le.trans heval_rhs) (sq_nonneg _)
            _ = 1 / M + 1 / ((k : ℝ) * M₁) := by field_simp [hkpos.ne']; ring
        -- Cauchy-Schwarz: `(2 * dist ℒ ℒ_1)^2 ≤ M * ∑ L, (ℒ_1 L - 1/M)^2 = M * (∑ (ℒ_1 L)^2 - 1/M)
        -- ≤ M / (k * M₁) ≤ 2 * 4^ℓ / k`!
        have hcs : (2 * dist ℒ ℒ_1) ^ 2 ≤ M * (1 / ((k : ℝ) * M₁)) := by
          rw [Cslib.Probability.PMF.dist_eq, mul_div_cancel₀ _ (by norm_num)]
          have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
            (f := fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ => |(ℒ L).toReal -
              (ℒ_1 L).toReal|)
          rw [Finset.card_univ, hM_eq] at h1
          have hvar : ∑ L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ,
              |(ℒ L).toReal - (ℒ_1 L).toReal| ^ 2 =
              (∑ L, (ℒ_1 L).toReal ^ 2) - 1 / M := by
            simp_rw [sq_abs, hℒ_val, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hM_eq,
              Cslib.Probability.PMF.sum_toReal]
            field_simp [hM_pos.ne']; ring
          rw [hvar] at h1
          nlinarith
        have hrat := qBinom_codim2_ratio_ge hk2 hℓ
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
        have hMM1 : M * (1 / ((k : ℝ) * M₁)) ≤ (2 * (4 : ℝ) ^ ℓ) / (k : ℝ) := by
          have hinv : M / M₁ ≤ 2 * (4 : ℝ) ^ ℓ := by
            rw [div_le_iff₀ hM1_pos]
            have := (le_div_iff₀ hM_pos).1 hrat
            rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)] at this
            linarith
          calc M * (1 / ((k : ℝ) * M₁)) = (M / M₁) / (k : ℝ) := by ring
            _ ≤ (2 * (4 : ℝ) ^ ℓ) / (k : ℝ) := div_le_div_of_nonneg_right hinv hkpos.le
        have hsq_le : (dist ℒ ℒ_1) ^ 2 ≤ ((2 : ℝ) ^ ℓ / Real.sqrt k) ^ 2 := by
          have hcs' : (2 * dist ℒ ℒ_1) ^ 2 ≤ (2 * (4 : ℝ) ^ ℓ) / (k : ℝ) := hcs.trans hMM1
          rw [mul_pow] at hcs'
          rw [div_pow, Real.sq_sqrt hkpos.le, ← pow_mul, mul_comm ℓ 2, pow_mul]
          norm_num
          have hnn4 : (0 : ℝ) ≤ (4 : ℝ) ^ ℓ / (k : ℝ) := by positivity
          have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
          have hmul2 : (2 * (4 : ℝ) ^ ℓ) / (k : ℝ) = 2 * ((4 : ℝ) ^ ℓ / (k : ℝ)) := by ring
          rw [h22, hmul2] at hcs'
          linarith
        have hnn : 0 ≤ (2 : ℝ) ^ ℓ / Real.sqrt k := by positivity
        rw [← Real.sqrt_sq (dist_nonneg (x := ℒ) (y := ℒ_1)), ← Real.sqrt_sq hnn]
        exact Real.sqrt_le_sqrt hsq_le
      -- Combine `w1 * dist ℒ ℒ_1 + w2 ≤ β √k * 2^ℓ + β √k ≤ β √k * 2^{ℓ + 4}`!
      have hw1_le : w1 ≤ (k : ℝ) * β := by
        have h1 : (1 - β) ^ (k - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        dsimp only [w1]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hβ0]
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
      have hw1_term : w1 * dist ℒ ℒ_1 ≤ β * Real.sqrt k * (2 : ℝ) ^ ℓ := by
        calc w1 * dist ℒ ℒ_1 ≤ ((k : ℝ) * β) * ((2 : ℝ) ^ ℓ / Real.sqrt k) :=
              mul_le_mul hw1_le hdist_L1 dist_nonneg (by positivity)
          _ = β * Real.sqrt k * (2 : ℝ) ^ ℓ := by
              have hsq : Real.sqrt k * Real.sqrt k = (k : ℝ) := Real.mul_self_sqrt hkpos.le
              have hne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hkpos).ne'
              rw [mul_div_assoc', div_eq_iff hne]
              calc ((k : ℝ) * β) * (2 : ℝ) ^ ℓ
                  = (Real.sqrt k * Real.sqrt k) * β * (2 : ℝ) ^ ℓ := by rw [hsq]
                _ = β * Real.sqrt k * (2 : ℝ) ^ ℓ * Real.sqrt k := by ring
      have hw2_term : w2 ≤ β * Real.sqrt k := by
        have hk2k : (k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
          rw [zpow_neg, zpow_natCast, mul_inv_le_iff₀ (by positivity), one_mul]
          exact_mod_cast Nat.lt_two_pow_self.le
        have h1 : ((k : ℝ) * β) ^ 2 = (β * Real.sqrt k) * ((k : ℝ) * (β * Real.sqrt k)) := by
          have hsq : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt hkpos.le
          nlinarith
        have h2 : (k : ℝ) * (β * Real.sqrt k) ≤ 1 :=
          (mul_le_mul_of_nonneg_left hbulk.le hkpos.le).trans hk2k
        calc w2 ≤ ((k : ℝ) * β) ^ 2 := hw2_le
          _ = (β * Real.sqrt k) * ((k : ℝ) * (β * Real.sqrt k)) := h1
          _ ≤ (β * Real.sqrt k) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = β * Real.sqrt k := mul_one _
      have h2ℓ_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
      calc dist ℒ ℒ' ≤ w1 * dist ℒ ℒ_1 + w2 := hdist_split
        _ ≤ β * Real.sqrt k * (2 : ℝ) ^ ℓ + β * Real.sqrt k := add_le_add hw1_term hw2_term
        _ ≤ β * Real.sqrt k * (2 : ℝ) ^ (ℓ + 4) := by
            rw [pow_add]; nlinarith [mul_nonneg hβ0 (Real.sqrt_nonneg k)]

/-! ### Lemma 4.7: Conditional Covering Property Given a `q`-Subspace `Q` -/

private theorem exists_superspace {k ℓ q : ℕ} (hℓ : ℓ ≤ 3 * k) (hqℓ : q ≤ ℓ)
    (Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q) :
    ∃ L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ, Q.1 ≤ L.1 := by
  obtain ⟨L₀⟩ := nonempty_grassmannVertex_f2 (n := 3 * k - q) (ℓ := ℓ - q) (by omega)
  have hdimQ : Module.finrank (ZMod 2) (F2Vec (3 * k) ⧸ Q.1) = 3 * k - q := by
    have h1 := Submodule.finrank_quotient_add_finrank Q.1
    rw [Q.2, Module.finrank_pi, Fintype.card_fin] at h1; omega
  let eQ : (F2Vec (3 * k) ⧸ Q.1) ≃ₗ[ZMod 2] F2Vec (3 * k - q) :=
    (Module.finBasis (ZMod 2) (F2Vec (3 * k) ⧸ Q.1)).equivFun.trans
      (LinearEquiv.piCongrLeft' (ZMod 2) _ (finCongr hdimQ))
  let K : GrassmannVertex (ZMod 2) (F2Vec (3 * k) ⧸ Q.1) (ℓ - q) :=
    ⟨L₀.1.comap eQ.toLinearMap, by
      rw [← finrank_map_of_injective eQ.injective,
        Submodule.map_comap_eq_self
          (by rw [LinearMap.range_eq_top.2 eQ.surjective]; exact le_top),
        L₀.2]⟩
  let L := (zoomEquiv Q.1 Q.2 hqℓ).symm K
  exact ⟨L.1, L.2⟩

/-- `ℒ_Q`: uniform distribution over `ℓ`-subspaces of `𝔽₂^{3k}` containing `Q`. -/
@[expose] noncomputable def coveringDistCond {k ℓ q : ℕ} (hℓ : ℓ ≤ 3 * k) (hqℓ : q ≤ ℓ)
    (Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q) :
    PMF (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :=
  have hne : ∃ L ∈ {L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ | Q.1 ≤ L.1},
      L ∈ (coveringDist k ℓ hℓ).support := by
    classical
    obtain ⟨L, hQL⟩ := exists_superspace hℓ hqℓ Q
    exact ⟨L, hQL, by simp [coveringDist_eq_uniform]⟩
  (coveringDist k ℓ hℓ).filter {L | Q.1 ≤ L.1} hne

/-- Filter formula for `coveringDistCond`. -/
theorem coveringDistCond_eq_filter {k ℓ q : ℕ} (hℓ : ℓ ≤ 3 * k) (hqℓ : q ≤ ℓ)
    (Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q)
    (hne : ∃ L ∈ {L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ | Q.1 ≤ L.1},
      L ∈ (coveringDist k ℓ hℓ).support) :
    coveringDistCond hℓ hqℓ Q = (coveringDist k ℓ hℓ).filter {L | Q.1 ≤ L.1} hne := rfl

/-- `ℒ'_Q`: distribution `ℒ'` conditioned on `Q ≤ L` (well-defined whenever `β < 1`). -/
@[expose] noncomputable def coveringDistCond' {k ℓ q : ℕ} (hℓ : ℓ ≤ k) (hqℓ : q ≤ ℓ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβlt1 : β < 1)
    (Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q) :
    PMF (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :=
  have hne : ∃ L ∈ {L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ | Q.1 ≤ L.1},
      L ∈ (coveringDist' k ℓ hℓ β hβ0 hβlt1.le).support := by
    classical
    obtain ⟨L, hQL⟩ := exists_superspace (by omega) hqℓ Q
    refine ⟨L, hQL, ?_⟩
    rw [PMF.mem_support_iff, coveringDist'_eq_bind, PMF.bind_apply]
    intro hzero
    have hmask0 := tsum_eq_zero_iff.1 hzero (fun _ => none)
    have hp0 : coveringMaskDist k β hβ0 hβlt1.le (fun _ => none) ≠ 0 := by
      rw [coveringMaskDist_eq_iid, Cslib.Probability.PMF.iid_apply]
      refine Finset.prod_ne_zero_iff.2 fun _ _ h0 => ?_
      have := coveringMaskSingle_none hβ0 hβlt1.le; rw [h0, ENNReal.toReal_zero] at this; linarith
    have htop0 : maskSubspace (fun _ : Fin k => (none : Option (Fin 3))) = ⊤ := by
      rw [eq_top_iff]; intro x _ idx hf; simp [maskKeeps_eq] at hf
    have : Nonempty {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
        L'.1 ≤ maskSubspace (fun _ : Fin k => (none : Option (Fin 3)))} :=
      nonempty_subspace_le_maskSubspace hℓ _
    have hu0 : ((uniformOfFintype {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
        L'.1 ≤ maskSubspace (fun _ : Fin k => (none : Option (Fin 3)))}).map Subtype.val) L ≠
          0 := by
      rw [PMF.map_apply]; intro hz
      have hterm := tsum_eq_zero_iff.1 hz ⟨L, by rw [htop0]; exact le_top⟩
      simp [uniformOfFintype_apply] at hterm
    exact (mul_ne_zero hp0 hu0) hmask0
  (coveringDist' k ℓ hℓ β hβ0 hβlt1.le).filter {L | Q.1 ≤ L.1} hne

/-- Filter formula for `coveringDistCond'`. -/
theorem coveringDistCond'_eq_filter {k ℓ q : ℕ} (hℓ : ℓ ≤ k) (hqℓ : q ≤ ℓ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβlt1 : β < 1) (Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q)
    (hne : ∃ L ∈ {L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ | Q.1 ≤ L.1},
      L ∈ (coveringDist' k ℓ hℓ β hβ0 hβlt1.le).support) :
    coveringDistCond' hℓ hqℓ hβ0 hβlt1 Q =
      (coveringDist' k ℓ hℓ β hβ0 hβlt1.le).filter {L | Q.1 ≤ L.1} hne := rfl

/-- Average conditional statistical distance identity (Section 8, proof of Lemma 4.7):
`𝔼_{Q ~ 𝒬}[dist ℒ_Q ℒ'_Q] ≤ dist ℒ ℒ' + dist 𝒬 𝒬'`. -/
theorem expect_dist_coveringDistCond_le {k ℓ q : ℕ} (hℓ : ℓ ≤ k) (hqℓ : q ≤ ℓ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβlt1 : β < 1) :
    ∑ Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q,
      (coveringDist k q (by omega) Q).toReal *
        dist (coveringDistCond (by omega) hqℓ Q) (coveringDistCond' hℓ hqℓ hβ0 hβlt1 Q) ≤
      dist (coveringDist k ℓ (by omega)) (coveringDist' k ℓ hℓ β hβ0 hβlt1.le) +
        dist (coveringDist k q (by omega)) (coveringDist' k q (hqℓ.trans hℓ) β hβ0 hβlt1.le) := by
  classical
  set ℒ := coveringDist k ℓ (by omega)
  set ℒ' := coveringDist' k ℓ hℓ β hβ0 hβlt1.le
  set 𝒬 := coveringDist k q (by omega)
  set 𝒬' := coveringDist' k q (hqℓ.trans hℓ) β hβ0 hβlt1.le
  -- Number of `q`-subspaces inside a fixed `ℓ`-subspace `L` is constant `C_qℓ = [ℓ choose q]_2 >
  -- 0`!
  set Cqℓ : ℝ := qBinom 2 ℓ q
  have hCqℓ_pos : 0 < Cqℓ := by
    have hgr := card_grassmannVertex (F := ZMod 2) (V := F2Vec ℓ) (ℓ := q) (by
      rw [Module.finrank_pi, Fintype.card_fin]; exact hqℓ)
    rw [ZMod.card, Module.finrank_pi, Fintype.card_fin] at hgr
    dsimp only [Cqℓ]; rw [← hgr]
    exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 (nonempty_grassmannVertex_f2 hqℓ))
  have hsub_count (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :
      ((Finset.univ.filter fun Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q => Q.1 ≤
        L.1).card : ℝ) =
        Cqℓ := by
    have h := card_subspaces_le_eq_qBinom (k := q) L.1 (L.2.symm ▸ hqℓ)
    rwa [L.2] at h
  -- Key two-stage sampling identity for ANY `μ ∈ {ℒ, ℒ'}` and its `q`-marginal `ν ∈ {𝒬, 𝒬'}`:
  -- `(ν Q).toReal = (1 / Cqℓ) * ∑_{L ≥ Q} (μ L).toReal`, hence `(ν Q).toReal * (μ_Q L).toReal = (μ
  -- L).toReal / Cqℓ`!
  have hQ_marg (Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q) :
      (𝒬 Q).toReal = (ℒ.toOuterMeasure {L | Q.1 ≤ L.1}).toReal / Cqℓ := by
    -- Double counting on `(Q, L)` with `Q ≤ L`:
    have hM := card_grassmannVertex (F := ZMod 2) (V := F2Vec (3 * k)) (ℓ := ℓ) (by
      rw [Module.finrank_pi, Fintype.card_fin]; omega)
    have hQcard := card_grassmannVertex (F := ZMod 2) (V := F2Vec (3 * k)) (ℓ := q) (by
      rw [Module.finrank_pi, Fintype.card_fin]; omega)
    have hZ := card_zoomSet_eq_qBinom (F := ZMod 2) (V := F2Vec (3 * k)) Q.1 Q.2 hqℓ (by
      rw [Module.finrank_pi, Fintype.card_fin]; omega)
    rw [ZMod.card, Module.finrank_pi, Fintype.card_fin] at hM hQcard hZ
    have : Nonempty (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q) :=
      nonempty_grassmannVertex_f2 (by omega)
    have : Nonempty (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :=
      nonempty_grassmannVertex_f2 (by omega)
    dsimp only [𝒬, ℒ]
    rw [coveringDist_eq_uniform, coveringDist_eq_uniform, uniformOfFintype_apply,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype,
      ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← div_eq_mul_inv]
    have hZ' : ((Finset.univ.filter fun x : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
        x ∈ {L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ | Q.1 ≤ L.1}).card : ℝ) =
        qBinom 2 (3 * k - q) (ℓ - q) := hZ
    rw [hQcard, hM, hZ']
    -- Double count `{(Q, L) | Q ≤ L}`: `|G(3k, q)| * [3k-q choose ℓ-q]_2 = |G(3k, ℓ)| * [ℓ choose
    -- q]_2`!
    have hdc : qBinom 2 (3 * k) q * qBinom 2 (3 * k - q) (ℓ - q) = qBinom 2 (3 * k) ℓ * Cqℓ := by
      have hsum_eq :
          (∑ Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q,
            ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ => Q'.1 ≤
              L.1).card : ℝ)) =
          (∑ L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ,
            ((Finset.univ.filter fun Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q => Q'.1 ≤
              L.1).card : ℝ)) := by
        simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        exact Finset.sum_comm
      have hlhs : ∀ Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q,
          ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ => Q'.1 ≤
            L.1).card : ℝ) =
            qBinom 2 (3 * k - q) (ℓ - q) := fun Q' => by
        have hz' := card_zoomSet_eq_qBinom (F := ZMod 2) (V := F2Vec (3 * k)) Q'.1 Q'.2 hqℓ (by
          rw [Module.finrank_pi, Fintype.card_fin]; omega)
        rw [ZMod.card, Module.finrank_pi, Fintype.card_fin] at hz'; exact hz'
      simp_rw [hlhs, hsub_count, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hQcard,
        hM] at hsum_eq
      exact hsum_eq
    have hM_pos : 0 < qBinom 2 (3 * k) ℓ := by
      rw [← hM]
      exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 (nonempty_grassmannVertex_f2 (by omega)))
    have hQ_pos : 0 < qBinom 2 (3 * k) q := by
      rw [← hQcard]
      exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 (nonempty_grassmannVertex_f2 (by omega)))
    field_simp [hM_pos.ne', hQ_pos.ne', hCqℓ_pos.ne']
    linarith
  have hQ'_marg (Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q) :
      (𝒬' Q).toReal = (ℒ'.toOuterMeasure {L | Q.1 ≤ L.1}).toReal / Cqℓ := by
    dsimp only [𝒬', ℒ']
    rw [coveringDist'_eq_bind, Cslib.Probability.PMF.bind_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp_rw [coveringDist'_eq_bind, Cslib.Probability.PMF.bind_apply_toReal]
    simp only [Set.mem_ofPred_eq]
    -- Exchange `∑ L` and `∑ mask`!
    have hswap : (∑ L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ,
        if Q.1 ≤ L.1 then ∑ mask, (coveringMaskDist k β hβ0 hβlt1.le mask).toReal *
          ((have := nonempty_subspace_le_maskSubspace hℓ mask
            (uniformOfFintype {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
              L'.1 ≤ maskSubspace mask}).map Subtype.val) L).toReal else 0) =
        ∑ mask, (coveringMaskDist k β hβ0 hβlt1.le mask).toReal *
          ∑ L, if Q.1 ≤ L.1 then
            ((have := nonempty_subspace_le_maskSubspace hℓ mask
              (uniformOfFintype {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
                L'.1 ≤ maskSubspace mask}).map Subtype.val) L).toReal else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ => ?_
      split_ifs <;> simp
    rw [hswap, Finset.sum_div]
    refine Finset.sum_congr rfl fun mask _ => ?_
    rw [mul_div_assoc]
    congr 1
    set W := maskSubspace mask
    have : Nonempty {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ // L'.1 ≤ W} :=
      nonempty_subspace_le_maskSubspace hℓ mask
    have : Nonempty {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q // Q'.1 ≤ W} :=
      nonempty_subspace_le_maskSubspace (hqℓ.trans hℓ) mask
    have hℓW : ℓ ≤ Module.finrank (ZMod 2) W := hℓ.trans (le_finrank_maskSubspace mask)
    by_cases hQW : Q.1 ≤ W
    · -- Inside `W`: `Pr[Q ≤ L] = [d - q choose ℓ - q]_2 / [d choose ℓ]_2`.
      have hcard_L : (Fintype.card {L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ // L.1 ≤
        W} : ℝ) =
          qBinom 2 (Module.finrank (ZMod 2) W) ℓ :=
        card_subtype_subspaces_le_eq_qBinom W hℓW
      have hcard_Q : (Fintype.card {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q // Q'.1 ≤
        W} : ℝ) =
          qBinom 2 (Module.finrank (ZMod 2) W) q :=
        card_subtype_subspaces_le_eq_qBinom W (hqℓ.trans hℓW)
      have hlhs : ((have := nonempty_subspace_le_maskSubspace (hqℓ.trans hℓ) mask
          (uniformOfFintype {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q // Q'.1 ≤ W}).map
            Subtype.val) Q).toReal = (qBinom 2 (Module.finrank (ZMod 2) W) q)⁻¹ := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single ⟨Q, hQW⟩]
        · simp [uniformOfFintype_apply, hcard_Q]
        · intro a _ hne; rw [ite_eq_right]; intro h; exact hne (Subtype.ext h.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      have hrhs_num :
          (∑ L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ, if Q.1 ≤ L.1 then
            ((have := nonempty_subspace_le_maskSubspace hℓ mask
              (uniformOfFintype {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
                L'.1 ≤ W}).map Subtype.val) L).toReal else 0) =
          qBinom 2 (Module.finrank (ZMod 2) W - q) (ℓ -
            q) / qBinom 2 (Module.finrank (ZMod 2) W) ℓ := by
        have hterm (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :
            (if Q.1 ≤ L.1 then ((have := nonempty_subspace_le_maskSubspace hℓ mask
              (uniformOfFintype {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
                L'.1 ≤ W}).map Subtype.val) L).toReal else 0) =
            if Q.1 ≤ L.1 ∧ L.1 ≤ W then (qBinom 2 (Module.finrank (ZMod 2) W) ℓ)⁻¹ else 0 := by
          by_cases h1 : Q.1 ≤ L.1
          · by_cases h2 : L.1 ≤ W
            · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩, PMF.map_apply, tsum_fintype,
                Finset.sum_eq_single ⟨L, h2⟩]
              · simp [uniformOfFintype_apply, hcard_L]
              · intro a _ hne; rw [ite_eq_right]; intro h; exact hne (Subtype.ext h.symm)
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [ite_eq_left h1, ite_eq_right (fun h => h2 h.2), PMF.map_apply, tsum_fintype,
                Finset.sum_eq_zero (fun a _ => by rw [ite_eq_right]; intro h; exact h2 (h ▸ a.2)),
                ENNReal.toReal_zero]
          · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
        simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, ← div_eq_mul_inv]
        congr 1
        let Q_W : Submodule (ZMod 2) W := Q.1.comap W.subtype
        have hQW_dim : Module.finrank (ZMod 2) Q_W = q := by
          rw [← finrank_map_of_injective (Submodule.injective_subtype W),
            map_comap_subtype_eq_self hQW, Q.2]
        have hcard_z : (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ =>
            Q.1 ≤ L.1 ∧ L.1 ≤ W).card =
            (Finset.univ.filter fun K : GrassmannVertex (ZMod 2) W ℓ => Q_W ≤ K.1).card := by
          refine Finset.card_bij
            (fun L hL => ⟨L.1.comap W.subtype, by
              rw [← finrank_map_of_injective (Submodule.injective_subtype W),
                map_comap_subtype_eq_self (Finset.mem_filter.1 hL).2.2, L.2]⟩)
            (fun L hL => Finset.mem_filter.2 ⟨Finset.mem_univ _,
              Submodule.comap_mono (Finset.mem_filter.1 hL).2.1⟩)
            (fun L₁ h₁ L₂ h₂ h => Subtype.ext <| by
              have h1 := congrArg (fun K : GrassmannVertex (ZMod 2) W ℓ => K.1.map W.subtype) h
              simpa [map_comap_subtype_eq_self (Finset.mem_filter.1 h₁).2.2,
                map_comap_subtype_eq_self (Finset.mem_filter.1 h₂).2.2] using h1)
            (fun K hK => ⟨⟨K.1.map W.subtype, by
                rw [finrank_map_of_injective (Submodule.injective_subtype W), K.2]⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                rw [← map_comap_subtype_eq_self hQW]
                exact Submodule.map_mono (Finset.mem_filter.1 hK).2,
                Submodule.map_subtype_le _ _⟩,
              Subtype.ext
                (Submodule.comap_map_eq_of_injective (Submodule.injective_subtype W) K.1)⟩)
        rw [hcard_z]
        have hz := card_zoomSet_eq_qBinom (F := ZMod 2) (V := W) Q_W hQW_dim hqℓ hℓW
        rw [ZMod.card] at hz; exact hz
      rw [hlhs, hrhs_num]
      -- Double count inside `W`!
      have hW_dc : qBinom 2 (Module.finrank (ZMod 2) W) q *
          qBinom 2 (Module.finrank (ZMod 2) W - q) (ℓ - q) =
          qBinom 2 (Module.finrank (ZMod 2) W) ℓ * Cqℓ := by
        have hsum_eq :
            (∑ Q' : GrassmannVertex (ZMod 2) W q,
              ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) W ℓ => Q'.1 ≤ L.1).card : ℝ)) =
            (∑ L : GrassmannVertex (ZMod 2) W ℓ,
              ((Finset.univ.filter fun Q' : GrassmannVertex (ZMod 2) W q => Q'.1 ≤
                L.1).card : ℝ)) := by
          simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          exact Finset.sum_comm
        have hl : ∀ Q' : GrassmannVertex (ZMod 2) W q,
            ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) W ℓ => Q'.1 ≤ L.1).card : ℝ) =
              qBinom 2 (Module.finrank (ZMod 2) W - q) (ℓ - q) := fun Q' => by
          have := card_zoomSet_eq_qBinom (F := ZMod 2) (V := W) Q'.1 Q'.2 hqℓ hℓW
          rw [ZMod.card] at this; exact this
        have hr : ∀ L : GrassmannVertex (ZMod 2) W ℓ,
            ((Finset.univ.filter fun Q' : GrassmannVertex (ZMod 2) W q => Q'.1 ≤ L.1).card : ℝ) =
              Cqℓ := fun L => by
          have h := card_subspaces_le_eq_qBinom (k := q) L.1 (L.2.symm ▸ hqℓ)
          rwa [L.2] at h
        have hgQ := card_grassmannVertex (F := ZMod 2) (V := W) (hqℓ.trans hℓW)
        have hgL := card_grassmannVertex (F := ZMod 2) (V := W) hℓW
        rw [ZMod.card] at hgQ hgL
        simp_rw [hl, hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hgQ, hgL] at hsum_eq
        exact hsum_eq
      have hWL_pos : 0 < qBinom 2 (Module.finrank (ZMod 2) W) ℓ := by
        rw [← hcard_L]
        exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 (nonempty_subspace_le_maskSubspace hℓ mask))
      have hWQ_pos : 0 < qBinom 2 (Module.finrank (ZMod 2) W) q := by
        rw [← hcard_Q]
        exact Nat.cast_pos.2
          (Fintype.card_pos_iff.2 (nonempty_subspace_le_maskSubspace (hqℓ.trans hℓ) mask))
      field_simp [hWL_pos.ne', hWQ_pos.ne', hCqℓ_pos.ne']
      linarith
    · -- `¬ (Q.1 ≤ W)`: both sides are `0`!
      have hlhs : ((have := nonempty_subspace_le_maskSubspace (hqℓ.trans hℓ) mask
          (uniformOfFintype {Q' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q // Q'.1 ≤ W}).map
            Subtype.val) Q).toReal = 0 := by
        rw [PMF.map_apply, tsum_fintype,
          Finset.sum_eq_zero (fun a _ => by rw [ite_eq_right]; intro h; exact hQW (h ▸ a.2)),
          ENNReal.toReal_zero]
      have hrhs : (∑ L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ, if Q.1 ≤ L.1 then
          ((have := nonempty_subspace_le_maskSubspace hℓ mask
            (uniformOfFintype {L' : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ //
              L'.1 ≤ W}).map Subtype.val) L).toReal else 0) = 0 := by
        apply Finset.sum_eq_zero; intro L _
        by_cases h1 : Q.1 ≤ L.1
        · rw [ite_eq_left h1, PMF.map_apply, tsum_fintype,
            Finset.sum_eq_zero (fun a _ => by
              rw [ite_eq_right]; intro h; exact hQW (h1.trans (h ▸ a.2))),
            ENNReal.toReal_zero]
        · rw [ite_eq_right h1]
      rw [hlhs, hrhs, zero_div]
  -- Now run the 4-line triangle inequality of Section 8 (lines 818–827 of paper.md)!
  have hjoint (Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q)
      (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :
      (𝒬 Q).toReal * (coveringDistCond (by omega) hqℓ Q L).toReal =
        if Q.1 ≤ L.1 then (ℒ L).toReal / Cqℓ else 0 := by
    rw [coveringDistCond, Cslib.Probability.PMF.filter_apply_toReal, hQ_marg Q]
    simp only [Set.mem_ofPred_eq]
    have hpos : 0 < (ℒ.toOuterMeasure {L' | Q.1 ≤ L'.1}).toReal := by
      have hq : 0 < (𝒬 Q).toReal := by
        have : Nonempty (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q) :=
          nonempty_grassmannVertex_f2 (by omega)
        dsimp only [𝒬]
        rw [coveringDist_eq_uniform, uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
        exact inv_pos.2
          (Nat.cast_pos.2 (Fintype.card_pos_iff.2 (nonempty_grassmannVertex_f2 (by omega))))
      rw [hQ_marg Q] at hq
      exact (div_pos_iff_of_pos_right hCqℓ_pos).1 hq
    dsimp only [ℒ] at hpos ⊢
    split_ifs with h
    · field_simp [hpos.ne', hCqℓ_pos.ne']
    · simp
  have hjoint' (Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q)
      (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :
      (𝒬' Q).toReal * (coveringDistCond' hℓ hqℓ hβ0 hβlt1 Q L).toReal =
        if Q.1 ≤ L.1 then (ℒ' L).toReal / Cqℓ else 0 := by
    rw [coveringDistCond', Cslib.Probability.PMF.filter_apply_toReal, hQ'_marg Q]
    simp only [Set.mem_ofPred_eq]
    have hpos : 0 < (ℒ'.toOuterMeasure {L' | Q.1 ≤ L'.1}).toReal := by
      have hq : 0 < (𝒬' Q).toReal := by
        dsimp only [𝒬']
        rw [coveringDist'_eq_bind, Cslib.Probability.PMF.bind_apply_toReal]
        refine Finset.sum_pos'
          (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
        refine ⟨fun _ => none, Finset.mem_univ _, mul_pos ?_ ?_⟩
        · rw [coveringMaskDist_eq_iid, Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
          exact Finset.prod_pos fun _ _ => by rw [coveringMaskSingle_none hβ0 hβlt1.le]; linarith
        · have htop0 : maskSubspace (fun _ : Fin k => (none : Option (Fin 3))) = ⊤ := by
            rw [eq_top_iff]; intro x _ idx hf; simp [maskKeeps_eq] at hf
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single ⟨Q, by rw [htop0]; exact le_top⟩]
          · simp [uniformOfFintype_apply,
            Fintype.card_pos_iff.2 (nonempty_subspace_le_maskSubspace (hqℓ.trans hℓ) _)]
          · intro a _ hne; rw [ite_eq_right]; intro h; exact hne (Subtype.ext h.symm)
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [hQ'_marg Q] at hq
      exact (div_pos_iff_of_pos_right hCqℓ_pos).1 hq
    dsimp only [ℒ'] at hpos ⊢
    split_ifs with h
    · field_simp [hpos.ne', hCqℓ_pos.ne']
    · simp
  -- Assemble the sum over `(Q, L)`!
  simp_rw [Cslib.Probability.PMF.dist_eq, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  calc ∑ Q, ∑ L, (𝒬 Q).toReal * |(coveringDistCond (by omega) hqℓ Q L).toReal -
          (coveringDistCond' hℓ hqℓ hβ0 hβlt1 Q L).toReal|
      = ∑ Q, ∑ L, |(𝒬 Q).toReal * (coveringDistCond (by omega) hqℓ Q L).toReal -
          (𝒬 Q).toReal * (coveringDistCond' hℓ hqℓ hβ0 hβlt1 Q L).toReal| := by
        refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun L _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ Q, ∑ L, (|(𝒬 Q).toReal * (coveringDistCond (by omega) hqℓ Q L).toReal -
            (𝒬' Q).toReal * (coveringDistCond' hℓ hqℓ hβ0 hβlt1 Q L).toReal| +
          |(𝒬' Q).toReal * (coveringDistCond' hℓ hqℓ hβ0 hβlt1 Q L).toReal -
            (𝒬 Q).toReal * (coveringDistCond' hℓ hqℓ hβ0 hβlt1 Q L).toReal|) :=
        Finset.sum_le_sum fun Q _ => Finset.sum_le_sum fun L _ => abs_sub_le _ _ _
    _ = (∑ L, |(ℒ L).toReal - (ℒ' L).toReal|) + (∑ Q, |(𝒬 Q).toReal - (𝒬' Q).toReal|) := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun L _ => ?_
          simp_rw [hjoint, hjoint']
          have hpt (Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q) :
              |(if Q.1 ≤ L.1 then (ℒ L).toReal / Cqℓ else 0) -
                (if Q.1 ≤ L.1 then (ℒ' L).toReal / Cqℓ else 0)| =
              if Q.1 ≤ L.1 then |(ℒ L).toReal - (ℒ' L).toReal| / Cqℓ else 0 := by
            split_ifs
            · rw [← sub_div, abs_div, abs_of_pos hCqℓ_pos]
            · simp
          simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul, hsub_count L]
          field_simp [hCqℓ_pos.ne']
        · refine Finset.sum_congr rfl fun Q _ => ?_
          have hpt (L : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) ℓ) :
              |(𝒬' Q).toReal * (coveringDistCond' hℓ hqℓ hβ0 hβlt1 Q L).toReal -
                (𝒬 Q).toReal * (coveringDistCond' hℓ hqℓ hβ0 hβlt1 Q L).toReal| =
              |(𝒬 Q).toReal - (𝒬' Q).toReal| *
                (coveringDistCond' hℓ hqℓ hβ0 hβlt1 Q L).toReal := by
            rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg ENNReal.toReal_nonneg]
          simp_rw [hpt, ← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal, mul_one]

/-- **Lemma 4.7**: For `0 ≤ q ≤ ℓ ≤ k` and `0 < β` with `2 ^ ℓ * β ≤ 1 / 8`, at least a
`1 - √β * k ^ (1 / 4)` fraction of `q`-subspaces `Q` satisfy
`dist ℒ_Q ℒ'_Q ≤ √β * k ^ (1 / 4) * 2 ^ (ℓ + 5)`. -/
theorem covering_cond_good_fraction {k ℓ q : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ k) (hqℓ : q ≤ ℓ)
    {β : ℝ} (hβ0 : 0 < β) (hβℓ : (2 : ℝ) ^ ℓ * β ≤ 1 / 8) :
    have hβlt1 : β < 1 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
      nlinarith
    1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤
      ((Finset.univ.filter fun Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q =>
        dist (coveringDistCond (by omega) hqℓ Q) (coveringDistCond' hℓ hqℓ hβ0.le hβlt1 Q) ≤
          Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (ℓ + 5)).card : ℝ) /
        (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q) : ℝ) := by
  intro hβlt1
  have hβq : (2 : ℝ) ^ q * β ≤ 1 / 8 := by
    have hpow : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hqℓ
    nlinarith
  have hexp := expect_dist_coveringDistCond_le hℓ hqℓ hβ0.le hβlt1
  have hl1 := dist_coveringDist_le hℓ hβ0.le hβlt1.le hβℓ
  have hl2 := dist_coveringDist_le (hqℓ.trans hℓ) hβ0.le hβlt1.le hβq
  have h2q : (2 : ℝ) ^ (q + 4) ≤ (2 : ℝ) ^ (ℓ + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
  have havg : ∑ Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q,
      (coveringDist k q (by omega) Q).toReal *
        dist (coveringDistCond (by omega) hqℓ Q) (coveringDistCond' hℓ hqℓ hβ0.le hβlt1 Q) ≤
      β * Real.sqrt k * (2 : ℝ) ^ (ℓ + 5) := by
    have h25 : (2 : ℝ) ^ (ℓ + 5) = 2 * (2 : ℝ) ^ (ℓ + 4) := by rw [pow_succ]; ring
    have h2 : β * Real.sqrt k * (2 : ℝ) ^ (q + 4) ≤ β * Real.sqrt k * (2 : ℝ) ^ (ℓ + 4) :=
      mul_le_mul_of_nonneg_left h2q (by positivity)
    rw [h25]; linarith
  -- Apply Markov's inequality!
  set Nq : ℝ := (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q) : ℝ)
  have hNq_pos : 0 < Nq :=
    Nat.cast_pos.2 (Fintype.card_pos_iff.2 (nonempty_grassmannVertex_f2 (by omega)))
  set T : ℝ := Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (ℓ + 5)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hT_pos : 0 < T := by positivity
  let bad : Finset (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q) :=
    Finset.univ.filter fun Q => T <
      dist (coveringDistCond (by omega) hqℓ Q) (coveringDistCond' hℓ hqℓ hβ0.le hβlt1 Q)
  have hmarkov : ((bad.card : ℝ) / Nq) * T ≤ β * Real.sqrt k * (2 : ℝ) ^ (ℓ + 5) := by
    have h1 : ((bad.card : ℝ) / Nq) * T = ∑ _Q ∈ bad, (1 / Nq) * T := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [h1]
    calc ∑ _Q ∈ bad, (1 / Nq) * T
        ≤ ∑ Q ∈ bad, (coveringDist k q (by omega) Q).toReal *
            dist (coveringDistCond (by omega) hqℓ Q) (coveringDistCond' hℓ hqℓ hβ0.le hβlt1 Q) := by
          refine Finset.sum_le_sum fun Q hQ => ?_
          have : Nonempty (GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q) :=
            nonempty_grassmannVertex_f2 (by omega)
          rw [coveringDist_eq_uniform, uniformOfFintype_apply, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, one_div]
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hQ).2.le (by positivity)
      _ ≤ ∑ Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q,
            (coveringDist k q (by omega) Q).toReal *
              dist (coveringDistCond (by omega) hqℓ Q) (coveringDistCond' hℓ hqℓ hβ0.le hβlt1 Q) :=
          Finset.sum_le_univ_sum_of_nonneg fun Q => mul_nonneg ENNReal.toReal_nonneg dist_nonneg
      _ ≤ β * Real.sqrt k * (2 : ℝ) ^ (ℓ + 5) := havg
  have hfac : β * Real.sqrt k * (2 : ℝ) ^ (ℓ + 5) =
      (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) * T := by
    dsimp only [T]
    have hβsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ0.le
    have hksq : (k : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt k := by
      rw [← Real.rpow_add hk_pos, show (1 : ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    calc β * Real.sqrt k * (2 : ℝ) ^ (ℓ + 5)
        = (Real.sqrt β * Real.sqrt β) * ((k : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 4)) *
            (2 : ℝ) ^ (ℓ + 5) := by rw [hβsq, hksq]
      _ = _ := by ring
  have hbad_le : (bad.card : ℝ) / Nq ≤ Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) :=
    le_of_mul_le_mul_right (hfac ▸ hmarkov) hT_pos
  have hsum_card : ((Finset.univ.filter fun Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q =>
      dist (coveringDistCond (by omega) hqℓ Q) (coveringDistCond' hℓ hqℓ hβ0.le hβlt1 Q) ≤
        T).card : ℝ) + (bad.card : ℝ) = Nq := by
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q =>
        dist (coveringDistCond (by omega) hqℓ Q) (coveringDistCond' hℓ hqℓ hβ0.le hβlt1 Q) ≤ T)
    have hbad_eq : bad = Finset.univ.filter fun Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q =>
        ¬ dist (coveringDistCond (by omega) hqℓ Q) (coveringDistCond' hℓ hqℓ hβ0.le hβlt1 Q) ≤ T :=
      by ext Q; simp [bad]
    rw [← hbad_eq, Finset.card_univ] at hc; dsimp only [Nq]; exact_mod_cast hc
  have hdiv_sum : ((Finset.univ.filter fun Q : GrassmannVertex (ZMod 2) (F2Vec (3 * k)) q =>
      dist (coveringDistCond (by omega) hqℓ Q) (coveringDistCond' hℓ hqℓ hβ0.le hβlt1 Q) ≤
        T).card : ℝ) / Nq + (bad.card : ℝ) / Nq = 1 := by
    rw [← add_div, hsum_card, div_self hNq_pos.ne']
  linarith

end Papers.toc_v021a010
