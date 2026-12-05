/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. De Carvalho, Fábio P. Machado,
   "Frog model on Z with random survival parameter", arXiv:2503.09766,
   https://arxiv.org/abs/2503.09766, DOI: https://doi.org/10.1016/j.spa.2025.104856. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.09766/README.md.
-/

public import Papers.arxiv_2503_09766.Firework
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Instances.ENat

/-!
# Spreader-Radius Firework Extinction Thresholds

This module defines the compound spreader radius `spreaderRadius` (Equation 2.4) and proves
its law/independence identities together with the subcritical extinction parts of Lemma 2.3
(`\label{lem:liminf_limsup}`, lines 322–346 of
`beta-ressubmissao_SPA-02Out.tex`).

## Main declarations

- `spreaderRadius`, `spreaderRadius_def`, `spreaderRadius_apply`: compound radius
  `I_z = max_{i < N_z} R_{z,i}` (Equation 2.4).
- `spreader_law`, `spreader_pmf_summable`: independence, identical distribution, CDF formula, and
  `E(N)` expansion for `spreaderRadius`.
- `not_summable_of_eventually_ge_inv`: harmonic comparison for divergent partial products.
- `fw_spreader_percolates_zero`: Lemma 2.3(ii), `P(FW(I) percolates) = 0`.
- `bfw_spreader_percolates_zero`: Lemma 2.3(i), `P(BFW(I) percolates) = 0`.

## Source correspondence

- Equation (2.4) (`\label{eq:i_n_r}`, line 324): `spreaderRadius`.
- Lemma 2.3(i)–(ii) (`\label{lem:liminf_limsup}`, lines 329–346):
  `bfw_spreader_percolates_zero`, `fw_spreader_percolates_zero`.
-/

public section

namespace Papers.arxiv_2503_09766

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Spreader-radius process and subcritical thresholds (Equation 2.4 & Lemma 2.3(i)–(ii)) -/

/-- Total propagation radius `I_z = max_{i ∈ {1, ..., N_z}} R_{z, i}` at vertex `z`
(Equation 2.4, `\label{eq:i_n_r}`). When `N z = 0`, the supremum is `0`. -/
noncomputable def spreaderRadius (N : ℤ → ℕ) (R : ℤ → ℕ → ℕ∞) (z : ℤ) : ℕ∞ :=
  (Finset.range (N z)).sup (R z)

/-- Definitional unfolding of `spreaderRadius`. -/
theorem spreaderRadius_def (N : ℤ → ℕ) (R : ℤ → ℕ → ℕ∞) (z : ℤ) :
    spreaderRadius N R z = (Finset.range (N z)).sup (R z) := by
  rw [spreaderRadius]

@[simp] theorem spreaderRadius_apply (N : ℤ → ℕ) (R : ℤ → ℕ → ℕ∞) (z : ℤ) :
    spreaderRadius N R z = (Finset.range (N z)).sup (R z) := by
  rw [spreaderRadius]

private theorem tsum_pi_finset (S : Finset ℤ) (f : S → ℕ → ℝ≥0∞) :
    (∑' k : S → ℕ, ∏ z : S, f z (k z)) = ∏ z : S, ∑' m : ℕ, f z m := by
  induction S using Finset.induction_on with
  | empty =>
      have : Unique ((∅ : Finset ℤ) → ℕ) :=
        ⟨⟨fun x ↦ absurd x.2 (Finset.notMem_empty x.1)⟩,
         fun _ ↦ funext fun x ↦ absurd x.2 (Finset.notMem_empty x.1)⟩
      rw [tsum_fintype]; simp
  | @insert z S' hzS ih =>
      let T : Type := ↥(insert z S'); let T' : Type := ↥S'
      let e : (T → ℕ) ≃ ℕ × (T' → ℕ) :=
        { toFun := fun k ↦
            (k ⟨z, Finset.mem_insert_self z S'⟩, fun w ↦ k ⟨w.1, Finset.mem_insert_of_mem w.2⟩)
          invFun := fun p w ↦ if h : w.1 = z then p.1
            else p.2 ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left h⟩
          left_inv := fun k ↦ funext fun w ↦ by
            dsimp; split_ifs with h; · obtain ⟨_, _⟩ := w; dsimp at h; subst h; rfl
            · rfl
          right_inv := fun p ↦ Prod.ext (by simp)
            (funext fun w ↦ by
              dsimp; split_ifs with h
              · exact absurd (h ▸ w.2) hzS
              · rfl) }
      let eT : Unit ⊕ T' ≃ T :=
        { toFun := Sum.elim (fun _ ↦ ⟨z, Finset.mem_insert_self z S'⟩)
            (fun w ↦ ⟨w.1, Finset.mem_insert_of_mem w.2⟩)
          invFun := fun w ↦ if h : w.1 = z then Sum.inl ()
            else Sum.inr ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left h⟩
          left_inv := fun s ↦ by
            cases s with
            | inl u => simp
            | inr w =>
                have hw : w.1 ≠ z := fun h ↦ hzS (h ▸ w.2)
                simp [hw]
          right_inv := fun w ↦ by
            dsimp; split_ifs with h
            · ext; exact h.symm
            · rfl }
      have hatt : ∀ (g : T → ℝ≥0∞), (∏ w : T, g w) =
          g ⟨z, Finset.mem_insert_self z S'⟩ * ∏ w : T', g ⟨w.1, Finset.mem_insert_of_mem w.2⟩ := by
        intro g
        rw [← eT.prod_comp, Fintype.prod_sum_type, Fintype.prod_unique]
        rfl
      rw [← e.symm.tsum_eq, tsum_prod (f := fun m k' ↦ ∏ w : T, f w (e.symm (m, k') w))]
      have hprod : ∀ (m : ℕ) (k' : T' → ℕ), (∏ w : T, f w (e.symm (m, k') w)) =
          f ⟨z, Finset.mem_insert_self z S'⟩ m *
            ∏ w : T', f ⟨w.1, Finset.mem_insert_of_mem w.2⟩ (k' w) := fun m k' ↦ by
        rw [hatt]; congr 1
        · dsimp [e]; simp
        · refine Finset.prod_congr rfl fun w _ ↦ ?_
          dsimp [e]; split_ifs with h
          · exact absurd (h ▸ w.2) hzS
          · rfl
      calc
        _ = ∑' m : ℕ, ∑' k' : T' → ℕ,
              f ⟨z, Finset.mem_insert_self z S'⟩ m *
                ∏ w : T', f ⟨w.1, Finset.mem_insert_of_mem w.2⟩ (k' w) :=
            tsum_congr fun m ↦ tsum_congr fun k' ↦ hprod m k'
        _ = ∑' m : ℕ, f ⟨z, Finset.mem_insert_self z S'⟩ m *
              ∏ w : T', ∑' m' : ℕ, f ⟨w.1, Finset.mem_insert_of_mem w.2⟩ m' :=
            tsum_congr fun m ↦ by rw [ENNReal.tsum_mul_left, ih]
        _ = (∑' m : ℕ, f ⟨z, Finset.mem_insert_self z S'⟩ m) *
              ∏ w : T', ∑' m' : ℕ, f ⟨w.1, Finset.mem_insert_of_mem w.2⟩ m' :=
            ENNReal.tsum_mul_right
        _ = ∏ w : T, ∑' m : ℕ, f w m := (hatt fun w ↦ ∑' m : ℕ, f w m).symm

/-- Joint law, site-wise i.i.d. property, and CDF representation of `spreaderRadius`. -/
theorem spreader_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : Ω → ℤ → ℕ} {R : Ω → ℤ → ℕ → ℕ∞}
    (hN_meas : ∀ z : ℤ, Measurable (fun ω ↦ N ω z))
    (hR_meas : ∀ (z : ℤ) (i : ℕ), Measurable (fun ω ↦ R ω z i))
    (hN_indep : iIndepFun (fun z : ℤ ↦ fun ω ↦ N ω z) P)
    (hR_indep : iIndepFun (fun p : ℤ × ℕ ↦ fun ω ↦ R ω p.1 p.2) P)
    (hNR_indep : IndepFun (fun ω z ↦ N ω z) (fun ω (p : ℤ × ℕ) ↦ R ω p.1 p.2) P)
    (hN_ident : ∀ z : ℤ, IdentDistrib (fun ω ↦ N ω z) (fun ω ↦ N ω 0) P P)
    (hR_ident : ∀ (z : ℤ) (i : ℕ), IdentDistrib (fun ω ↦ R ω z i) (fun ω ↦ R ω 0 0) P P) :
    (∀ z : ℤ, Measurable (fun ω ↦ spreaderRadius (N ω) (R ω) z)) ∧
    iIndepFun (fun z : ℤ ↦ fun ω ↦ spreaderRadius (N ω) (R ω) z) P ∧
    (∀ z : ℤ, IdentDistrib (fun ω ↦ spreaderRadius (N ω) (R ω) z)
      (fun ω ↦ spreaderRadius (N ω) (R ω) 0) P P) ∧
    (∀ m : ℕ, P.real {ω | spreaderRadius (N ω) (R ω) 0 ≤ (m : ℕ∞)} =
      ∑' k : ℕ, P.real {ω | N ω 0 = k} *
        (1 - P.real {ω | ((m + 1 : ℕ) : ℕ∞) ≤ R ω 0 0}) ^ k) ∧
    (∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P = ∑' k : ℕ, (k : ℝ≥0∞) * P {ω | N ω 0 = k}) := by
  have : IsProbabilityMeasure P := hN_indep.isProbabilityMeasure
  let I (ω : Ω) (z : ℤ) : ℕ∞ := spreaderRadius (N ω) (R ω) z
  have hpi_sup_meas : ∀ (z : ℤ) (k : ℕ),
      Measurable (fun x : ℤ × ℕ → ℕ∞ ↦ (Finset.range k).sup (fun i ↦ x (z, i))) := fun z k ↦ by
    rw [show (fun x : ℤ × ℕ → ℕ∞ ↦ (Finset.range k).sup (fun i ↦ x (z, i))) =
        (fun f : Finset.range k → ℕ∞ ↦ Finset.univ.sup f) ∘
          (fun x (i : Finset.range k) ↦ x (z, i.1))
      by funext x; exact (Finset.sup_attach (Finset.range k) (fun i ↦ x (z, i))).symm]
    exact (measurable_of_countable _).comp
      (Measurable.of_eval fun i : Finset.range k ↦ measurable_pi_apply (z, i.1))
  have hsup_meas : ∀ (z : ℤ) (k : ℕ), Measurable (fun ω ↦ (Finset.range k).sup (R ω z)) :=
    fun z k ↦ (hpi_sup_meas z k).comp (Measurable.of_eval fun p ↦ hR_meas p.1 p.2)
  have hI_meas : ∀ z : ℤ, Measurable (fun ω ↦ I ω z) := fun z s _ ↦ by
    have heq : (fun ω ↦ I ω z) ⁻¹' s =
        ⋃ k : ℕ, {ω | N ω z = k} ∩ {ω | (Finset.range k).sup (R ω z) ∈ s} := by
      ext ω; simp only [I, spreaderRadius_apply, Set.mem_preimage, Set.mem_iUnion,
        Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨N ω z, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
    rw [heq]; exact MeasurableSet.iUnion fun k ↦
      (hN_meas z (MeasurableSet.of_discrete (s := {k}))).inter
        (hsup_meas z k (MeasurableSet.of_discrete (s := s)))
  have hmeas_univ : ∀ {ι : Type} [Fintype ι] {Y : ι → Ω → ℕ∞} (hY : iIndepFun Y P)
      (A : ι → Set ℕ∞), P (⋂ i : ι, {ω | Y i ω ∈ A i}) =
        ∏ i : ι, P {ω | Y i ω ∈ A i} := by
    intro ι _ Y hY A
    rw [show (⋂ i : ι, {ω | Y i ω ∈ A i}) =
        ⋂ i ∈ (Finset.univ : Finset ι), (fun ω ↦ Y i ω) ⁻¹' A i by ext ω; simp,
      hY.meas_biInter (S := Finset.univ) (s := fun i ↦ (fun ω ↦ Y i ω) ⁻¹' A i)
        fun i _ ↦ ⟨A i, MeasurableSet.of_discrete, rfl⟩]
    rfl
  have hslice_prob : ∀ (S : Finset ℤ) (G : ℤ → Set ℕ∞),
      P (⋂ z ∈ S, {ω | I ω z ∈ G z}) =
        ∏ z ∈ S, ∑' m : ℕ, P {ω | N ω z = m} * P {ω | (Finset.range m).sup (R ω z) ∈ G z} := by
    intro S G
    have hdecomp : (⋂ z ∈ S, {ω | I ω z ∈ G z}) =
        ⋃ k : S → ℕ, (⋂ z : S, {ω | N ω z.1 = k z}) ∩
          (⋂ z : S, {ω | (Finset.range (k z)).sup (R ω z.1) ∈ G z.1}) := by
      ext ω; simp only [I, spreaderRadius_apply, Set.mem_iInter, Set.mem_iUnion,
        Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨fun z ↦ N ω z.1, fun _ ↦ rfl, fun z ↦ h z.1 z.2⟩,
        fun ⟨k, hk, hg⟩ z hz ↦ hk ⟨z, hz⟩ ▸ hg ⟨z, hz⟩⟩
    have hmu :
        P (⋃ k : S → ℕ, (⋂ z : S, {ω | N ω z.1 = k z}) ∩
            (⋂ z : S, {ω | (Finset.range (k z)).sup (R ω z.1) ∈ G z.1})) =
          ∑' k : S → ℕ, P ((⋂ z : S, {ω | N ω z.1 = k z}) ∩
            (⋂ z : S, {ω | (Finset.range (k z)).sup (R ω z.1) ∈ G z.1})) :=
      measure_iUnion
        (fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne <| funext fun z ↦ by
          have h1z := Set.mem_iInter.mp h1.1 z; have h2z := Set.mem_iInter.mp h2.1 z
          simp only [Set.mem_ofPred_eq] at h1z h2z; exact h1z.symm.trans h2z)
        (fun k ↦ (MeasurableSet.iInter fun z : S ↦
            hN_meas z.1 (MeasurableSet.of_discrete (s := {k z}))).inter
          (MeasurableSet.iInter fun z : S ↦
            hsup_meas z.1 (k z) (MeasurableSet.of_discrete (s := G z.1))))
    rw [hdecomp, hmu]
    have hterm : ∀ k : S → ℕ,
        P ((⋂ z : S, {ω | N ω z.1 = k z}) ∩
            (⋂ z : S, {ω | (Finset.range (k z)).sup (R ω z.1) ∈ G z.1})) =
          ∏ z : S, P {ω | N ω z.1 = k z} * P {ω | (Finset.range (k z)).sup (R ω z.1) ∈ G z.1} := by
      intro k
      rw [hNR_indep.meas_inter
        ⟨⋂ z : S, (fun x : ℤ → ℕ ↦ x z.1) ⁻¹' {k z},
          MeasurableSet.iInter fun z : S ↦ (measurable_pi_apply z.1) MeasurableSet.of_discrete,
          by ext ω; simp⟩
        ⟨⋂ z : S, (fun x : ℤ × ℕ → ℕ∞ ↦ (Finset.range (k z)).sup (fun i ↦ x (z.1, i))) ⁻¹' G z.1,
          MeasurableSet.iInter fun z : S ↦ hpi_sup_meas z.1 (k z) MeasurableSet.of_discrete,
          by ext ω; simp⟩]
      have hPA : P (⋂ z : S, {ω | N ω z.1 = k z}) = ∏ z : S, P {ω | N ω z.1 = k z} := by
        rw [show (⋂ z : S, {ω | N ω z.1 = k z}) =
            ⋂ z ∈ (Finset.univ : Finset S), (fun ω ↦ N ω z.1) ⁻¹' {k z} by ext ω; simp,
          (hN_indep.precomp Subtype.val_injective).meas_biInter
            fun z _ ↦ ⟨{k z}, MeasurableSet.of_discrete, rfl⟩]; rfl
      have hR_slices : iIndepFun (fun z : S ↦ fun ω ↦ (Finset.range (k z)).sup (R ω z.1)) P := by
        have hraw := iIndepFun_slices (β := ℕ∞) (fun p : ℤ × ℕ ↦ hR_meas p.1 p.2) hR_indep
          (S := fun z : S ↦ ({z.1} : Finset ℤ) ×ˢ Finset.range (k z))
          (f := fun z : S ↦ fun g ↦ Finset.univ.sup fun i : Finset.range (k z) ↦
            g ⟨(z.1, i.1), Finset.mk_mem_product (Finset.mem_singleton_self z.1) i.2⟩)
          (fun z₁ z₂ hne ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
            simp only [Finset.mem_product, Finset.mem_singleton] at hp1 hp2
            exact hne (Subtype.ext (hp1.1.symm.trans hp2.1)))
          (fun _ ↦ measurable_of_countable _)
        rwa [show (fun z : S ↦ fun ω ↦ Finset.univ.sup fun i : Finset.range (k z) ↦ R ω z.1 i.1) =
            (fun z : S ↦ fun ω ↦ (Finset.range (k z)).sup (R ω z.1)) by
          funext z ω; exact Finset.sup_attach (Finset.range (k z)) (R ω z.1)] at hraw
      rw [hPA, hmeas_univ hR_slices (fun z : S ↦ G z.1), ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [tsum_pi_finset S
      (fun z m ↦ P {ω | N ω z.1 = m} * P {ω | (Finset.range m).sup (R ω z.1) ∈ G z.1}),
      ← Finset.prod_attach S
        (fun z ↦ ∑' m : ℕ, P {ω | N ω z = m} * P {ω | (Finset.range m).sup (R ω z) ∈ G z})]; rfl
  have hI_indep : iIndepFun (fun z : ℤ ↦ fun ω ↦ I ω z) P := by
    rw [iIndepFun_iff]; intro S G hG; classical
    choose A _ hA_eq using fun z (hz : z ∈ S) ↦ hG z hz
    let A' : ℤ → Set ℕ∞ := fun z ↦ if hz : z ∈ S then A z hz else Set.univ
    have hG_eq : ∀ z ∈ S, G z = {ω | I ω z ∈ A' z} := fun z hz ↦ by
      simp [A', hz, ← hA_eq z hz, Set.preimage]
    rw [Set.iInter₂_congr hG_eq, hslice_prob S A']
    simp_rw [← fun z ↦ show P {ω | I ω z ∈ A' z} =
        ∑' m : ℕ, P {ω | N ω z = m} * P {ω | (Finset.range m).sup (R ω z) ∈ A' z} by
      simpa only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton] using
        hslice_prob {z} A']
    exact Finset.prod_congr rfl fun z hz ↦ congrArg P (hG_eq z hz).symm
  have hsup_ident : ∀ (z : ℤ) (k : ℕ) (s : Set ℕ∞),
      P {ω | (Finset.range k).sup (R ω z) ∈ s} = P {ω | (Finset.range k).sup (R ω 0) ∈ s} := by
    intro z k s
    have heq_f : ∀ w : ℤ, {ω | (Finset.range k).sup (R ω w) ∈ s} =
        ⋃ f ∈ {f : Finset.range k → ℕ∞ | Finset.univ.sup f ∈ s},
          ⋂ i : Finset.range k, (fun ω ↦ R ω w i.1) ⁻¹' {f i} := fun w ↦ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Set.mem_iInter,
        Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ⟨fun i ↦ R ω w i.1, ?_, fun _ ↦ rfl⟩, fun ⟨f, hf, hfi⟩ ↦ ?_⟩
      · change ((Finset.range k).attach.sup fun i ↦ R ω w i.1) ∈ s
        rwa [Finset.sup_attach]
      · rwa [(Finset.sup_attach (Finset.range k) (R ω w)).symm.trans
          (Finset.sup_congr rfl fun i _ ↦ hfi i)]
    rw [heq_f z, heq_f 0]
    have hcnt : {f : Finset.range k → ℕ∞ | Finset.univ.sup f ∈ s}.Countable := Set.to_countable _
    have hdisj_f : ∀ w : ℤ, Pairwise (Function.onFun Disjoint fun f : Finset.range k → ℕ∞ ↦
        ⋂ i : Finset.range k, (fun ω ↦ R ω w i.1) ⁻¹' {f i}) := fun _ f₁ f₂ hne ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (funext fun i ↦
        (Set.mem_iInter.mp h1 i).symm.trans (Set.mem_iInter.mp h2 i))
    rw [measure_biUnion hcnt ((hdisj_f z).set_pairwise _)
        (fun f _ ↦ MeasurableSet.iInter fun i : Finset.range k ↦
          hR_meas z i.1 MeasurableSet.of_discrete),
      measure_biUnion hcnt ((hdisj_f 0).set_pairwise _)
        (fun f _ ↦ MeasurableSet.iInter fun i : Finset.range k ↦
          hR_meas 0 i.1 MeasurableSet.of_discrete)]
    refine tsum_congr fun f ↦ ?_; let g : Finset.range k → ℕ∞ := f.1
    have hLz := hmeas_univ (hR_indep.precomp (g := fun i : Finset.range k ↦ (z, i.1))
      fun _ _ hij ↦ Subtype.ext (Prod.mk.inj hij).2) (fun i ↦ {g i})
    have hL0 := hmeas_univ (hR_indep.precomp (g := fun i : Finset.range k ↦ (0, i.1))
      fun _ _ hij ↦ Subtype.ext (Prod.mk.inj hij).2) (fun i ↦ {g i})
    change P (⋂ i : Finset.range k, {ω | R ω z i.1 ∈ ({g i} : Set ℕ∞)}) =
      P (⋂ i : Finset.range k, {ω | R ω 0 i.1 ∈ ({g i} : Set ℕ∞)})
    rw [hLz, hL0]
    exact Finset.prod_congr rfl fun i _ ↦
      ((hR_ident z i.1).trans (hR_ident 0 i.1).symm).measure_mem_eq
        (MeasurableSet.of_discrete (s := {g i}))
  have hI_ident : ∀ z : ℤ, IdentDistrib (fun ω ↦ I ω z) (fun ω ↦ I ω 0) P P := fun z ↦ by
    refine ⟨(hI_meas z).aemeasurable, (hI_meas 0).aemeasurable, Measure.ext fun s _ ↦ ?_⟩
    rw [Measure.map_apply (hI_meas z) MeasurableSet.of_discrete,
      Measure.map_apply (hI_meas 0) MeasurableSet.of_discrete]
    have h1 := hslice_prob {z} (fun _ ↦ s); have h0 := hslice_prob {0} (fun _ ↦ s)
    simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton] at h1 h0
    change P {ω | I ω z ∈ s} = P {ω | I ω 0 ∈ s}; rw [h1, h0]
    refine tsum_congr fun k ↦ ?_
    have hNk := (hN_ident z).measure_mem_eq (MeasurableSet.of_discrete (s := {k}))
    simp only [Set.preimage, Set.mem_singleton_iff] at hNk; rw [hNk, hsup_ident z k s]
  have hcdf : ∀ m : ℕ, P.real {ω | I ω 0 ≤ (m : ℕ∞)} =
      ∑' k : ℕ, P.real {ω | N ω 0 = k} *
        (1 - P.real {ω | ((m + 1 : ℕ) : ℕ∞) ≤ R ω 0 0}) ^ k := fun m ↦ by
    have h0 := hslice_prob {0} (fun _ ↦ Set.Iic (m : ℕ∞))
    simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton] at h0
    have h0_real : P.real {ω | I ω 0 ≤ (m : ℕ∞)} =
        ∑' k : ℕ, P.real {ω | N ω 0 = k} *
          P.real {ω | (Finset.range k).sup (R ω 0) ≤ (m : ℕ∞)} := by
      change P.real {ω | I ω 0 ∈ Set.Iic (m : ℕ∞)} = _
      rw [Measure.real, h0, ENNReal.tsum_toReal_eq fun k ↦
        ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _)]
      simp [Measure.real, ENNReal.toReal_mul]
    rw [h0_real]; refine tsum_congr fun k ↦ ?_; congr 1
    rw [show {ω | (Finset.range k).sup (R ω 0) ≤ (m : ℕ∞)} =
        ⋂ i ∈ Finset.range k, (fun ω ↦ R ω 0 i) ⁻¹' Set.Iic (m : ℕ∞) by
      ext ω; simp [Finset.sup_le_iff], Measure.real,
      (hR_indep.precomp (g := fun i : ℕ ↦ (0, i))
        fun _ _ hij ↦ (Prod.mk.inj hij).2).meas_biInter
        fun i _ ↦ ⟨Set.Iic (m : ℕ∞), MeasurableSet.of_discrete, rfl⟩, ENNReal.toReal_prod]
    have hterm : ∀ i ∈ Finset.range k,
        (P ((fun ω ↦ R ω 0 i) ⁻¹' Set.Iic (m : ℕ∞))).toReal =
          1 - P.real {ω | ((m + 1 : ℕ) : ℕ∞) ≤ R ω 0 0} := fun i _ ↦ by
      have hid := (hR_ident 0 i).measure_mem_eq (MeasurableSet.of_discrete (s := Set.Iic (m : ℕ∞)))
      change (P ((fun ω ↦ R ω 0 i) ⁻¹' Set.Iic (m : ℕ∞))).toReal = _; rw [hid]
      rw [show (fun ω ↦ R ω 0 0) ⁻¹' Set.Iic (m : ℕ∞) =
          ((fun ω ↦ R ω 0 0) ⁻¹' Set.Ici ((m + 1 : ℕ) : ℕ∞))ᶜ by
        ext ω; simp [ENat.add_one_le_iff (ENat.natCast_ne_top m)],
        prob_compl_eq_one_sub (hR_meas 0 0 MeasurableSet.of_discrete),
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]; rfl
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  have hEN_eq : ∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P = ∑' k : ℕ, (k : ℝ≥0∞) * P {ω | N ω 0 = k} := by
    have hNk_meas : ∀ k : ℕ, MeasurableSet {ω | N ω 0 = k} :=
      fun k ↦ hN_meas 0 (MeasurableSet.of_discrete (s := {k}))
    rw [← setLIntegral_univ, show (Set.univ : Set Ω) = ⋃ k : ℕ, {ω | N ω 0 = k} by ext ω; simp,
      lintegral_iUnion hNk_meas (fun _ _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hij (h1.symm.trans h2))]
    exact tsum_congr fun k ↦ by
      rw [setLIntegral_congr_fun (hNk_meas k) (g := fun _ ↦ (k : ℝ≥0∞))
        (fun ω (hω : N ω 0 = k) ↦ by simp [hω]), setLIntegral_const]
  exact ⟨hI_meas, hI_indep, hI_ident, hcdf, hEN_eq⟩

private theorem bernoulli_lower {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      push_cast; rw [pow_succ]; have hquad : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
      have hexp : (1 - (k : ℝ) * x) * (1 - x) = 1 - ((k : ℝ) + 1) * x + (k : ℝ) * x ^ 2 := by ring
      nlinarith [pow_nonneg (sub_nonneg.mpr hx1) k]

/-- Harmonic comparison test: if `q i ≥ i / (i + 1)` eventually and `q i > 0` for small `i`, then
the partial products `∏ i ≤ n, q i` are not summable. -/
theorem not_summable_of_eventually_ge_inv {q : ℕ → ℝ} (hq_nn : ∀ i : ℕ, 0 ≤ q i)
    {M : ℕ} (hM : 2 ≤ M) (hpos : ∀ i < M, 0 < q i)
    (hstep : ∀ i : ℕ, M ≤ i → (i : ℝ) / ((i : ℝ) + 1) ≤ q i) :
    ¬ Summable (fun n : ℕ ↦ ∏ i ∈ Finset.range (n + 1), q i) := by
  let C : ℝ := (∏ i ∈ Finset.range M, q i) * (M : ℝ)
  have hC_pos : 0 < C :=
    mul_pos (Finset.prod_pos fun i hi ↦ hpos i (Finset.mem_range.mp hi)) (by positivity)
  have hlow : ∀ n : ℕ, M ≤ n → C / ((n : ℝ) + 1) ≤ ∏ i ∈ Finset.range (n + 1), q i := by
    intro n hn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
    have h2 : (∏ i ∈ Finset.Ico M (M + d + 1), ((i : ℝ) / ((i : ℝ) + 1))) =
        (M : ℝ) / (((M + d : ℕ) : ℝ) + 1) := by
      induction d with
      | zero => simp
      | succ d ih =>
          rw [show M + (d + 1) + 1 = (M + d + 1) + 1 by omega,
            Finset.prod_Ico_succ_top (by omega : M ≤ M + d + 1), ih]; push_cast
          have hne : (M : ℝ) + (d : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]; ring
    rw [← Finset.prod_range_mul_prod_Ico _ (by omega : M ≤ M + d + 1),
      div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (h2 ▸ Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        fun i hi ↦ hstep i (Finset.mem_Ico.mp hi).1)
      (Finset.prod_nonneg fun i _ ↦ hq_nn i)
  intro hsum
  have hg_sum : Summable (fun d : ℕ ↦ ∏ i ∈ Finset.range (d + M + 1), q i) :=
    (summable_nat_add_iff M).mpr hsum
  have hinv_sum : Summable (fun d : ℕ ↦ C * ((d : ℝ) + (M : ℝ) + 1)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun d ↦ by
        have h := hlow (d + M) (by omega)
        rwa [div_eq_mul_inv, Nat.cast_add] at h)
      hg_sum
  refine Real.not_summable_one_div_natCast ?_; rw [← summable_nat_add_iff (M + 1)]
  refine (hinv_sum.mul_left C⁻¹).congr fun d ↦ ?_
  rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul, one_div]; congr 1; push_cast; ring

/-- Summability of the probability mass function of `N ω 0` with unit sum. -/
theorem spreader_pmf_summable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : Ω → ℤ → ℕ} (hN_meas : ∀ z : ℤ, Measurable (fun ω ↦ N ω z))
    (hN_indep : iIndepFun (fun z : ℤ ↦ fun ω ↦ N ω z) P) :
    Summable (fun k : ℕ ↦ P.real {ω | N ω 0 = k}) ∧
      (∑' k : ℕ, P.real {ω | N ω 0 = k}) = 1 := by
  have : IsProbabilityMeasure P := hN_indep.isProbabilityMeasure
  have hp_enn1 : (∑' k : ℕ, P {ω | N ω 0 = k}) = 1 := by
    have hmu := measure_iUnion (μ := P)
      (f := fun k : ℕ ↦ {ω | N ω 0 = k})
      (fun _ _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        change N _ 0 = _ at h1 h2; exact hij (h1.symm.trans h2))
      (fun k ↦ hN_meas 0 (MeasurableSet.of_discrete (s := {k})))
    rw [← hmu, show (⋃ k : ℕ, {ω | N ω 0 = k}) = Set.univ by ext ω; simp, measure_univ]
  refine ⟨ENNReal.summable_toReal (hp_enn1 ▸ ENNReal.one_ne_top), ?_⟩
  have h := congrArg ENNReal.toReal hp_enn1
  rwa [ENNReal.toReal_one, ENNReal.tsum_toReal_eq fun k ↦ measure_ne_top P _] at h

private theorem spreader_expectation_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : Ω → ℤ → ℕ} {R : Ω → ℤ → ℕ → ℕ∞}
    (hN_meas : ∀ z : ℤ, Measurable (fun ω ↦ N ω z))
    (hN_indep : iIndepFun (fun z : ℤ ↦ fun ω ↦ N ω z) P)
    (hEN_fin : (∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P) ≠ ⊤)
    (hEN_eq : ∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P = ∑' k : ℕ, (k : ℝ≥0∞) * P {ω | N ω 0 = k})
    (h0_lt : P.real {ω | spreaderRadius (N ω) (R ω) 0 = 0} < 1) :
    0 < (∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P).toReal := by
  have : IsProbabilityMeasure P := hN_indep.isProbabilityMeasure
  refine ENNReal.toReal_pos (fun h0 ↦ ?_) hEN_fin
  have hterm0 := tsum_eq_zero_iff.mp (h0 ▸ hEN_eq.symm)
  have hpos_null : P {ω | N ω 0 ≠ 0} = 0 :=
    le_antisymm ((measure_mono (s := {ω | N ω 0 ≠ 0}) (t := ⋃ k : ℕ, {ω | N ω 0 = k + 1})
        fun ω (hne : N ω 0 ≠ 0) ↦ Set.mem_iUnion.mpr
          ⟨N ω 0 - 1, by simp only [Set.mem_ofPred_eq] at hne ⊢; omega⟩).trans
      (measure_iUnion_null fun k ↦ (mul_eq_zero.mp (hterm0 (k + 1))).resolve_left (by simp)).le)
      bot_le
  have hN0_eq1 : P {ω | N ω 0 = 0} = 1 := by
    have h1 := prob_compl_eq_one_sub (μ := P)
      (hN_meas 0 (MeasurableSet.of_discrete (s := ({0} : Set ℕ))))
    change P {ω | N ω 0 ≠ 0} = _ at h1; rw [hpos_null] at h1
    exact (prob_le_one (μ := P)).antisymm (tsub_eq_zero_iff_le.mp h1.symm)
  have hI0_eq1 : P {ω | spreaderRadius (N ω) (R ω) 0 = 0} = 1 :=
    le_antisymm (prob_le_one (μ := P)) (hN0_eq1 ▸ measure_mono fun ω (hN0 : N ω 0 = 0) ↦ by
      simp [spreaderRadius_apply, hN0])
  simp only [Measure.real, hI0_eq1, ENNReal.toReal_one] at h0_lt; linarith

private theorem spreader_cdf_lower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : Ω → ℤ → ℕ} {R : Ω → ℤ → ℕ → ℕ∞}
    (hN_meas : ∀ z : ℤ, Measurable (fun ω ↦ N ω z))
    (hN_indep : iIndepFun (fun z : ℤ ↦ fun ω ↦ N ω z) P)
    (hEN_fin : (∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P) ≠ ⊤)
    (hEN_eq : ∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P = ∑' k : ℕ, (k : ℝ≥0∞) * P {ω | N ω 0 = k})
    (hcdf : ∀ m : ℕ, P.real {ω | spreaderRadius (N ω) (R ω) 0 ≤ (m : ℕ∞)} =
      ∑' k : ℕ, P.real {ω | N ω 0 = k} * (1 - P.real {ω | ((m + 1 : ℕ) : ℕ∞) ≤ R ω 0 0}) ^ k)
    (m : ℕ) :
    1 - (∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P).toReal * P.real {ω | ((m + 1 : ℕ) : ℕ∞) ≤ R ω 0 0} ≤
      P.real {ω | spreaderRadius (N ω) (R ω) 0 ≤ (m : ℕ∞)} := by
  have : IsProbabilityMeasure P := hN_indep.isProbabilityMeasure
  let p : ℕ → ℝ := fun k ↦ P.real {ω | N ω 0 = k}
  let r : ℝ := P.real {ω | ((m + 1 : ℕ) : ℕ∞) ≤ R ω 0 0}
  let EN : ℝ := (∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P).toReal
  obtain ⟨hp_sum, hp_sum1⟩ := spreader_pmf_summable P hN_meas hN_indep
  have hEN_sum : Summable (fun k : ℕ ↦ (k : ℝ) * p k) :=
    (ENNReal.summable_toReal (hEN_eq ▸ hEN_fin)).congr
      fun k ↦ by simp [Measure.real, ENNReal.toReal_mul, p]
  have hEN_tsum : ∑' k : ℕ, (k : ℝ) * p k = EN := by
    dsimp [EN]; rw [hEN_eq, ENNReal.tsum_toReal_eq
      (fun k ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top (n := k)) (measure_ne_top P _))]
    exact tsum_congr fun k ↦ by simp [Measure.real, ENNReal.toReal_mul, p]
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hr1 : r ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  rw [hcdf m]
  calc 1 - EN * r = ∑' k : ℕ, (p k - (k : ℝ) * p k * r) := by
        rw [← hp_sum1, ← hEN_tsum, ← tsum_mul_right, ← hp_sum.tsum_sub (hEN_sum.mul_right _)]
    _ ≤ ∑' k : ℕ, p k * (1 - r) ^ k :=
        (hp_sum.sub (hEN_sum.mul_right _)).tsum_le_tsum (fun k ↦ by
          have hb := bernoulli_lower hr1 k; have hp_nn : 0 ≤ p k := ENNReal.toReal_nonneg
          nlinarith) (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
            (fun _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
              (pow_le_one₀ (by linarith) (by linarith))) hp_sum)

private theorem spreader_q_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → ℤ → ℕ) (R : Ω → ℤ → ℕ → ℕ∞)
    (h0_pos : 0 < P.real {ω | spreaderRadius (N ω) (R ω) 0 = 0}) (i : ℕ) :
    0 < P.real {ω | spreaderRadius (N ω) (R ω) 0 ≤ (i : ℕ∞)} :=
  h0_pos.trans_le (ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono fun ω (h : spreaderRadius (N ω) (R ω) 0 = 0) ↦ by
      simp only [Set.mem_ofPred_eq]; rw [h]; exact bot_le))

private theorem spreader_atom_zero_bfw_null {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : Ω → ℤ → ℕ} {R : Ω → ℤ → ℕ → ℕ∞}
    (hI_meas : ∀ z : ℤ, Measurable (fun ω ↦ spreaderRadius (N ω) (R ω) z))
    (hI_ident : ∀ z : ℤ, IdentDistrib (fun ω ↦ spreaderRadius (N ω) (R ω) z)
      (fun ω ↦ spreaderRadius (N ω) (R ω) 0) P P)
    (h0_ge : ¬ P.real {ω | spreaderRadius (N ω) (R ω) 0 = 0} < 1) :
    P {ω | BfwPercolates (spreaderRadius (N ω) (R ω))} = 0 := by
  have hq0_eq1 : P {ω | spreaderRadius (N ω) (R ω) 0 = 0} = 1 :=
    le_antisymm prob_le_one
      (ENNReal.ofReal_one ▸ (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).mpr
        (not_lt.mp h0_ge))
  have hnull_z : ∀ z : ℤ, P {ω | spreaderRadius (N ω) (R ω) z ≠ 0} = 0 := fun z ↦ by
    have hid := (hI_ident z).measure_mem_eq (MeasurableSet.of_discrete (s := ({0} : Set ℕ∞)))
    change P ((fun ω ↦ spreaderRadius (N ω) (R ω) z) ⁻¹' {0}) =
      P {ω | spreaderRadius (N ω) (R ω) 0 = 0} at hid
    rw [show {ω | spreaderRadius (N ω) (R ω) z ≠ 0} =
        ((fun ω ↦ spreaderRadius (N ω) (R ω) z) ⁻¹' {0})ᶜ from rfl,
      prob_compl_eq_one_sub (hI_meas z MeasurableSet.of_discrete), hid, hq0_eq1, tsub_self]
  refine le_antisymm ((measure_mono fun ω hperc ↦ ?_).trans (measure_iUnion_null hnull_z).le) bot_le
  change BfwPercolates (spreaderRadius (N ω) (R ω)) at hperc
  rw [bfwPercolates_iff] at hperc
  by_contra hall; simp only [Set.mem_iUnion, ne_eq, not_exists] at hall
  refine hperc ((Set.finite_singleton 0).subset (Set.iUnion_subset fun n ↦ ?_))
  induction n with
  | zero => simp
  | succ n ih =>
      rw [bfwAware_succ]; refine Set.union_subset ih ?_
      rw [bfwNewAware_succ]; refine Set.iUnion₂_subset fun u hu z ⟨_, hle⟩ ↦ ?_
      have hu0 := Set.mem_singleton_iff.mp (ih (bfwNewAware_subset_bfwAware _ n hu))
      rw [hu0, not_ne_iff.mp (hall 0)] at hle
      simp only [nonpos_iff_eq_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at hle
      simp [show z = 0 by omega]

private theorem spreader_limsup_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {R : Ω → ℤ → ℕ → ℕ∞} {E : ℝ≥0∞} {c : ℝ}
    (hdiv_eq : (1 : ℝ≥0∞) / E = ENNReal.ofReal c)
    (hlimsup : Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) * P {ω | (n : ℕ∞) ≤ R ω 0 0})
      Filter.atTop < (1 : ℝ≥0∞) / E) :
    ∃ M₀ : ℕ, ∀ i : ℕ, M₀ ≤ i →
      ((i + 1 : ℕ) : ℝ) * P.real {ω | ((i + 1 : ℕ) : ℕ∞) ≤ R ω 0 0} < c := by
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlimsup)
  refine ⟨M₀, fun i hi ↦ ?_⟩
  have h1 := (ENNReal.lt_ofReal_iff_toReal_lt
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (n := i + 1)) (measure_ne_top P _))).mp
    (hdiv_eq ▸ hM₀ (i + 1) (by omega))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1

private theorem spreader_limsup_not_summable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : Ω → ℤ → ℕ} {R : Ω → ℤ → ℕ → ℕ∞}
    (hN_meas : ∀ z : ℤ, Measurable (fun ω ↦ N ω z))
    (hN_indep : iIndepFun (fun z : ℤ ↦ fun ω ↦ N ω z) P)
    (h0_pos : 0 < P.real {ω | spreaderRadius (N ω) (R ω) 0 = 0})
    (h0_lt : P.real {ω | spreaderRadius (N ω) (R ω) 0 = 0} < 1)
    (hEN_fin : (∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P) ≠ ⊤)
    (hEN_eq : ∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P = ∑' k : ℕ, (k : ℝ≥0∞) * P {ω | N ω 0 = k})
    (hcdf : ∀ m : ℕ, P.real {ω | spreaderRadius (N ω) (R ω) 0 ≤ (m : ℕ∞)} =
      ∑' k : ℕ, P.real {ω | N ω 0 = k} * (1 - P.real {ω | ((m + 1 : ℕ) : ℕ∞) ≤ R ω 0 0}) ^ k)
    (k : ℕ) (hk : k = 1 ∨ k = 2)
    (hlimsup : Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) * P {ω | (n : ℕ∞) ≤ R ω 0 0}) Filter.atTop <
      (1 : ℝ≥0∞) / ((k : ℝ≥0∞) * ∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P)) :
    ¬ Summable (fun n : ℕ ↦ ∏ i ∈ Finset.range (n + 1),
      (P.real {ω | spreaderRadius (N ω) (R ω) 0 ≤ (i : ℕ∞)}) ^ k) := by
  have : IsProbabilityMeasure P := hN_indep.isProbabilityMeasure
  let r : ℕ → ℝ := fun m ↦ P.real {ω | (m : ℕ∞) ≤ R ω 0 0}
  let q : ℕ → ℝ := fun m ↦ P.real {ω | spreaderRadius (N ω) (R ω) 0 ≤ (m : ℕ∞)}
  let EN : ℝ := (∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P).toReal
  have hEN_pos : 0 < EN := spreader_expectation_pos P hN_meas hN_indep hEN_fin hEN_eq h0_lt
  have hk_pos : (0 : ℝ) < (k : ℝ) := by rcases hk with rfl | rfl <;> norm_num
  have hdiv_eq : (1 : ℝ≥0∞) / ((k : ℝ≥0∞) * ∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P) =
      ENNReal.ofReal (1 / ((k : ℝ) * EN)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hEN_fin]
  obtain ⟨M₀, hM₀⟩ := spreader_limsup_bound P hdiv_eq hlimsup
  refine not_summable_of_eventually_ge_inv (fun _ ↦ pow_nonneg ENNReal.toReal_nonneg _)
    (le_max_right M₀ 2) (fun i _ ↦ pow_pos (spreader_q_pos P N R h0_pos i) _) fun i hi ↦ ?_
  have hi1 : ((i + 1 : ℕ) : ℝ) * r (i + 1) < 1 / ((k : ℝ) * EN) := hM₀ i (by omega)
  have hpos_i : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hkEN_r : (k : ℝ) * EN * r (i + 1) < 1 / ((i : ℝ) + 1) := by
    rw [lt_div_iff₀ hpos_i]
    have h2 := mul_lt_mul_of_pos_left hi1 (by positivity : 0 < (k : ℝ) * EN)
    rw [mul_one_div_cancel (by positivity : (k : ℝ) * EN ≠ 0)] at h2; push_cast at h2; linarith
  have hlow := spreader_cdf_lower P hN_meas hN_indep hEN_fin hEN_eq hcdf i
  have hdiv : (i : ℝ) / ((i : ℝ) + 1) = 1 - 1 / ((i : ℝ) + 1) := by field_simp [hpos_i.ne']; ring
  rcases hk with rfl | rfl
  · simp only [Nat.cast_one, one_mul, pow_one] at hkEN_r ⊢; linarith
  · simp only [Nat.cast_ofNat] at hkEN_r ⊢
    have hnonneg : 0 ≤ 1 - EN * r (i + 1) := by
      have h1 : 1 / ((i : ℝ) + 1) ≤ 1 := by rw [div_le_one hpos_i]; linarith
      linarith [show 0 ≤ EN * r (i + 1) by positivity]
    have hsq1 : (1 - EN * r (i + 1)) ^ 2 ≤ (q i) ^ 2 := by nlinarith
    have hsq2 : 1 - 2 * EN * r (i + 1) ≤ (1 - EN * r (i + 1)) ^ 2 := by
      nlinarith [sq_nonneg (EN * r (i + 1))]
    linarith

/-- Lemma 2.3(ii) (`\label{lem:liminf_limsup}`): if `E(N) < ∞` and
`limsup_{n → ∞} n P(R ≥ n) < 1 / E(N)` (with `1 / 0 := ∞`), then `P(FW(I) percolates) = 0`. -/
theorem fw_spreader_percolates_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : Ω → ℤ → ℕ} {R : Ω → ℤ → ℕ → ℕ∞}
    (hN_meas : ∀ z : ℤ, Measurable (fun ω ↦ N ω z))
    (hR_meas : ∀ (z : ℤ) (i : ℕ), Measurable (fun ω ↦ R ω z i))
    (hN_indep : iIndepFun (fun z : ℤ ↦ fun ω ↦ N ω z) P)
    (hR_indep : iIndepFun (fun p : ℤ × ℕ ↦ fun ω ↦ R ω p.1 p.2) P)
    (hNR_indep : IndepFun (fun ω z ↦ N ω z) (fun ω (p : ℤ × ℕ) ↦ R ω p.1 p.2) P)
    (hN_ident : ∀ z : ℤ, IdentDistrib (fun ω ↦ N ω z) (fun ω ↦ N ω 0) P P)
    (hR_ident : ∀ (z : ℤ) (i : ℕ), IdentDistrib (fun ω ↦ R ω z i) (fun ω ↦ R ω 0 0) P P)
    (h0_pos : 0 < P.real {ω | spreaderRadius (N ω) (R ω) 0 = 0})
    (hEN_fin : (∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P) ≠ ⊤)
    (hlimsup : Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) * P {ω | (n : ℕ∞) ≤ R ω 0 0}) Filter.atTop <
      (1 : ℝ≥0∞) / (∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P)) :
    P {ω | FwPercolates (spreaderRadius (N ω) (R ω))} = 0 := by
  have : IsProbabilityMeasure P := hN_indep.isProbabilityMeasure
  obtain ⟨hI_meas, hI_indep, hI_ident, hcdf, hEN_eq⟩ :=
    spreader_law P hN_meas hR_meas hN_indep hR_indep hNR_indep hN_ident hR_ident
  by_cases h0_lt : P.real {ω | spreaderRadius (N ω) (R ω) 0 = 0} < 1
  · have hnsum := spreader_limsup_not_summable P hN_meas hN_indep h0_pos h0_lt hEN_fin hEN_eq hcdf 1
      (Or.inl rfl) (by simpa using hlimsup)
    simp only [pow_one] at hnsum
    by_contra hne
    exact hnsum ((fw_percolates_pos_iff_summable P hI_meas hI_indep hI_ident h0_pos h0_lt).mp
      (pos_iff_ne_zero.mpr hne))
  · exact le_antisymm ((measure_mono (t := {ω | BfwPercolates (spreaderRadius (N ω) (R ω))})
        fun ω h ↦ fwPercolates_imp_bfwPercolates _ h).trans
      (spreader_atom_zero_bfw_null P hI_meas hI_ident h0_lt).le) bot_le

/-- Lemma 2.3(i) (`\label{lem:liminf_limsup}`): if `E(N) < ∞` and
`limsup_{n → ∞} n P(R ≥ n) < 1 / (2 E(N))` (with `1 / 0 := ∞`), then
`P(BFW(I) percolates) = 0`. -/
theorem bfw_spreader_percolates_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : Ω → ℤ → ℕ} {R : Ω → ℤ → ℕ → ℕ∞}
    (hN_meas : ∀ z : ℤ, Measurable (fun ω ↦ N ω z))
    (hR_meas : ∀ (z : ℤ) (i : ℕ), Measurable (fun ω ↦ R ω z i))
    (hN_indep : iIndepFun (fun z : ℤ ↦ fun ω ↦ N ω z) P)
    (hR_indep : iIndepFun (fun p : ℤ × ℕ ↦ fun ω ↦ R ω p.1 p.2) P)
    (hNR_indep : IndepFun (fun ω z ↦ N ω z) (fun ω (p : ℤ × ℕ) ↦ R ω p.1 p.2) P)
    (hN_ident : ∀ z : ℤ, IdentDistrib (fun ω ↦ N ω z) (fun ω ↦ N ω 0) P P)
    (hR_ident : ∀ (z : ℤ) (i : ℕ), IdentDistrib (fun ω ↦ R ω z i) (fun ω ↦ R ω 0 0) P P)
    (h0_pos : 0 < P.real {ω | spreaderRadius (N ω) (R ω) 0 = 0})
    (hEN_fin : (∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P) ≠ ⊤)
    (hlimsup : Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) * P {ω | (n : ℕ∞) ≤ R ω 0 0}) Filter.atTop <
      (1 : ℝ≥0∞) / (2 * ∫⁻ ω, (N ω 0 : ℝ≥0∞) ∂P)) :
    P {ω | BfwPercolates (spreaderRadius (N ω) (R ω))} = 0 := by
  have : IsProbabilityMeasure P := hN_indep.isProbabilityMeasure
  obtain ⟨hI_meas, hI_indep, hI_ident, hcdf, hEN_eq⟩ :=
    spreader_law P hN_meas hR_meas hN_indep hR_indep hNR_indep hN_ident hR_ident
  by_cases h0_lt : P.real {ω | spreaderRadius (N ω) (R ω) 0 = 0} < 1
  · exact bfw_percolates_zero_of_not_summable_sq P hI_meas hI_indep hI_ident h0_pos h0_lt
      (spreader_limsup_not_summable P hN_meas hN_indep h0_pos h0_lt hEN_fin hEN_eq hcdf 2
        (Or.inr rfl) (by simpa using hlimsup))
  · exact spreader_atom_zero_bfw_null P hI_meas hI_ident h0_lt

end Papers.arxiv_2503_09766
