module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen Thomas, Tarun Rambha, "A
   Branch-and-Cut Algorithm for the Optimal Design of Parking Lots with One-way and Two-way
   Lanes", arXiv:2506.09961v3, https://arxiv.org/abs/2506.09961, DOI:
   https://doi.org/10.1016/j.trb.2026.103587. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09961.BendersTwoWay

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extreme Rays, Layer-Cake Duality, and Theorem 1 Equivalence (`arXiv:2506.09961v3`)

This module completes Appendix A Benders decomposition and Theorem 1 (`theorem:two_way`) from
Thomas and Rambha (2026), *A Branch-and-Cut Algorithm for the Optimal Design of Parking Lots with
One-way and Two-way Lanes* (`arXiv:2506.09961v3`), proved under standard Lean axioms:

- **Extremality of `E₃(S)` (`main_v3.tex:1405`)**: `GridLot.twoWayDualRayE3_coneDecomposition`
  and `GridLot.twoWayDualRayE3_isExtreme`.
- **Layer-cake dual characterization (`main_v3.tex:1409–1452`)**:
  `GridLot.twoWayDualObj_nonneg_iff_simplifiedCut` and connected-component reduction
  `GridLot.twoWaySimplifiedCut_iff_twoWayConnectedOn`.
- **Vertex-cut equivalence and Theorem 1 (`theorem:two_way`, `main_v3.tex:1335–1338`)**:
  `GridLot.twoWaySimplifiedCut_iff_twoWayVertexCut`,
  `GridLot.theorem1_twoWayFlow_iff_twoWayCCC`, and
  `GridLot.theorem1_twoWayFlowLit_iff_twoWayCCCLit`.
-/

public section

namespace Papers.arxiv_2506_09961

open Finset Relation

namespace GridLot

section BendersEquiv

variable {μ ν : ℕ}

/-- Cone-extremality decomposition for `twoWayDualRayE3 S` (`main_v3.tex:1405`): any positive
conic combination on `D` and `A` of two dual cone elements matching `twoWayDualRayE3 S` forces
both summands to be nonnegative scalar multiples of `twoWayDualRayE3 S` on `D` and `A`. -/
theorem twoWayDualRayE3_coneDecomposition {L : GridLot μ ν} {S : Finset (Fin μ × Fin ν)}
    (hS : S ⊆ L.validDrive \ {L.entrance}) (hne : S.Nonempty)
    (hconn : L.TwoWayConnectedOn S)
    {d₁ d₂ : TwoWayDualAssignment μ ν} (hd₁ : L.TwoWayDualCone d₁)
    (hd₂ : L.TwoWayDualCone d₂) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hcomb_alpha : ∀ u ∈ L.validDrive,
      (L.twoWayDualRayE3 S).alpha u = lam₁ * d₁.alpha u + lam₂ * d₂.alpha u)
    (hcomb_beta : ∀ e ∈ L.gridArcs,
      (L.twoWayDualRayE3 S).beta e = lam₁ * d₁.beta e + lam₂ * d₂.beta e) :
    ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ lam₁ * t₁ + lam₂ * t₂ = 1 ∧
      (∀ u ∈ L.validDrive,
        d₁.alpha u = t₁ * (L.twoWayDualRayE3 S).alpha u ∧
        d₂.alpha u = t₂ * (L.twoWayDualRayE3 S).alpha u) ∧
      (∀ e ∈ L.gridArcs,
        d₁.beta e = t₁ * (L.twoWayDualRayE3 S).beta e ∧
        d₂.beta e = t₂ * (L.twoWayDualRayE3 S).beta e) := by
  have hent_not : L.entrance ∉ S := fun h ↦
    (Finset.mem_sdiff.mp (hS h)).2 (Finset.mem_singleton_self _)
  obtain ⟨hd1_1, _, hd1_3, hd1_4, hd1_45, hd1_5⟩ := (L.twoWayDualCone_def d₁).mp hd₁
  obtain ⟨hd2_1, _, hd2_3, hd2_4, hd2_45, hd2_5⟩ := (L.twoWayDualCone_def d₂).mp hd₂
  have halpha_zero : ∀ u ∈ L.validDrive, u ∉ S → d₁.alpha u = 0 ∧ d₂.alpha u = 0 := by
    intro u huD huS
    have hcomb := hcomb_alpha u huD
    simp only [twoWayDualRayE3_alpha, huS, ↓reduceIte] at hcomb
    by_cases hent_eq : u = L.entrance
    · subst hent_eq
      constructor <;> nlinarith [hd1_45, hd2_45]
    · have hu_sdiff : u ∈ L.validDrive \ {L.entrance} :=
        Finset.mem_sdiff.mpr ⟨huD, Finset.notMem_singleton.mpr hent_eq⟩
      constructor <;> nlinarith [hd1_4 u hu_sdiff, hd2_4 u hu_sdiff]
  have hbeta_zero : ∀ e ∈ L.gridArcs, ¬ (e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S) →
      d₁.beta e = 0 ∧ d₂.beta e = 0 := by
    intro e he hnot
    have hcomb := hcomb_beta e he
    have hcond : ¬ (e ∈ L.gridArcs ∧ e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S) := fun h ↦ hnot h.2
    simp only [twoWayDualRayE3_beta, hcond, ↓reduceIte] at hcomb
    constructor <;> nlinarith [hd1_5 e he, hd2_5 e he]
  have hadj_eq : ∀ {a b : Fin μ × Fin ν}, a ∈ S → b ∈ S → L.driveDigraph.Adj a b →
      d₁.alpha a = d₁.alpha b ∧ d₂.alpha a = d₂.alpha b := by
    intro a b ha hb hab
    have ha_ne : a ≠ L.entrance := fun h ↦ hent_not (h ▸ ha)
    have hb_ne : b ≠ L.entrance := fun h ↦ hent_not (h ▸ hb)
    have hab_arc : (a, b) ∈ L.gridArcs := mem_gridArcs.mpr hab
    have hba_arc : (b, a) ∈ L.gridArcs := mem_gridArcs.mpr (L.isSymmetric_driveDigraph hab)
    have hnot1 : ¬ (a ∈ S ∧ b ∈ L.validDrive \ S) := fun h ↦ (Finset.mem_sdiff.mp h.2).2 hb
    have hnot2 : ¬ (b ∈ S ∧ a ∈ L.validDrive \ S) := fun h ↦ (Finset.mem_sdiff.mp h.2).2 ha
    have hb1 := hbeta_zero (a, b) hab_arc hnot1
    have hb2 := hbeta_zero (b, a) hba_arc hnot2
    have h1ab := hd1_1 (a, b) hab_arc ha_ne hb_ne
    have h1ba := hd1_1 (b, a) hba_arc hb_ne ha_ne
    have h2ab := hd2_1 (a, b) hab_arc ha_ne hb_ne
    have h2ba := hd2_1 (b, a) hba_arc hb_ne ha_ne
    exact ⟨by linarith, by linarith⟩
  obtain ⟨u₀, hu₀⟩ := hne
  have hconst : ∀ u ∈ S, d₁.alpha u = d₁.alpha u₀ ∧ d₂.alpha u = d₂.alpha u₀ := by
    intro u hu
    have hpath := (L.twoWayConnectedOn_def S).mp hconn u₀ hu₀ u hu
    induction hpath with
    | refl => exact ⟨rfl, rfl⟩
    | @tail a b _ hab ih =>
      have heq := hadj_eq hab.1 hab.2.1 hab.2.2
      have ih' := ih hab.1
      exact ⟨heq.1.symm.trans ih'.1, heq.2.symm.trans ih'.2⟩
  refine ⟨-d₁.alpha u₀, -d₂.alpha u₀, ?_, ?_, ?_, ?_, ?_⟩
  · exact neg_nonneg.mpr (hd1_4 u₀ (hS hu₀))
  · exact neg_nonneg.mpr (hd2_4 u₀ (hS hu₀))
  · have hcomb0 := hcomb_alpha u₀ (Finset.mem_sdiff.mp (hS hu₀)).1
    simp only [twoWayDualRayE3_alpha, hu₀, ↓reduceIte] at hcomb0
    linarith
  · intro u huD
    by_cases huS : u ∈ S
    · obtain ⟨h1, h2⟩ := hconst u huS
      simp only [twoWayDualRayE3_alpha, huS, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨h1, h2⟩ := halpha_zero u huD huS
      simp only [twoWayDualRayE3_alpha, huS, ↓reduceIte, mul_zero]
      exact ⟨h1, h2⟩
  · intro e he
    by_cases hcut : e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S
    · simp only [twoWayDualRayE3_beta, he, hcut, and_self, ↓reduceIte, mul_one]
      have h1S := hconst e.1 hcut.1
      have he2_notS : e.2 ∉ S := (Finset.mem_sdiff.mp hcut.2).2
      have he2D : e.2 ∈ L.validDrive := (Finset.mem_sdiff.mp hcut.2).1
      have h2_0 := halpha_zero e.2 he2D he2_notS
      have h1_le : -d₁.alpha u₀ ≤ d₁.beta e := by
        by_cases he2_ent : e.2 = L.entrance
        · have hin : e.1 ∈ L.driveInAdjSet L.entrance :=
            mem_driveInAdjSet.mpr (he2_ent ▸ mem_gridArcs.mp he)
          have h3 := hd1_3 e.1 hin
          have heq : (e.1, L.entrance) = e := Prod.ext rfl he2_ent.symm
          rw [heq] at h3
          have h_ent_0 := (halpha_zero L.entrance (he2_ent ▸ he2D) hent_not).1
          linarith
        · have he1_ent : e.1 ≠ L.entrance := fun h ↦ hent_not (h ▸ hcut.1)
          have h1 := hd1_1 e he he1_ent he2_ent
          linarith
      have h2_le : -d₂.alpha u₀ ≤ d₂.beta e := by
        by_cases he2_ent : e.2 = L.entrance
        · have hin : e.1 ∈ L.driveInAdjSet L.entrance :=
            mem_driveInAdjSet.mpr (he2_ent ▸ mem_gridArcs.mp he)
          have h3 := hd2_3 e.1 hin
          have heq : (e.1, L.entrance) = e := Prod.ext rfl he2_ent.symm
          rw [heq] at h3
          have h_ent_0 := (halpha_zero L.entrance (he2_ent ▸ he2D) hent_not).2
          linarith
        · have he1_ent : e.1 ≠ L.entrance := fun h ↦ hent_not (h ▸ hcut.1)
          have h1 := hd2_1 e he he1_ent he2_ent
          linarith
      have hcomb_b : 1 = lam₁ * d₁.beta e + lam₂ * d₂.beta e := by
        have hb' := hcomb_beta e he
        rw [twoWayDualRayE3_beta] at hb'
        have hcond : e ∈ L.gridArcs ∧ e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S := ⟨he, hcut⟩
        split_ifs at hb'
        exact hb'
      have hcomb_a := hcomb_alpha u₀ (Finset.mem_sdiff.mp (hS hu₀)).1
      simp only [twoWayDualRayE3_alpha, hu₀, ↓reduceIte] at hcomb_a
      constructor <;> nlinarith
    · obtain ⟨h1, h2⟩ := hbeta_zero e he hcut
      simp only [twoWayDualRayE3_beta, he, hcut, and_false, ↓reduceIte, mul_zero]
      exact ⟨h1, h2⟩

/-- **Extreme ray property of `E₃(S)` (`main_v3.tex:1405`)**: for any nonempty connected subset
`S ⊆ D \ {(p, q)}`, `twoWayDualRayE3 S` cannot be decomposed on `(D, A)` as a positive linear
combination of two nonzero dual cone directions that are not positive scalar multiples of each
other on `(D, A)`. -/
theorem twoWayDualRayE3_isExtreme {L : GridLot μ ν} {S : Finset (Fin μ × Fin ν)}
    (hS : S ⊆ L.validDrive \ {L.entrance}) (hne : S.Nonempty)
    (hconn : L.TwoWayConnectedOn S) :
    ¬ ∃ (lam₁ lam₂ : ℝ) (d₁ d₂ : TwoWayDualAssignment μ ν),
        0 < lam₁ ∧ 0 < lam₂ ∧ L.TwoWayDualCone d₁ ∧ L.TwoWayDualCone d₂ ∧
        ((∃ u ∈ L.validDrive, d₁.alpha u ≠ 0) ∨ (∃ e ∈ L.gridArcs, d₁.beta e ≠ 0)) ∧
        ((∃ u ∈ L.validDrive, d₂.alpha u ≠ 0) ∨ (∃ e ∈ L.gridArcs, d₂.beta e ≠ 0)) ∧
        (∀ u ∈ L.validDrive,
          (L.twoWayDualRayE3 S).alpha u = lam₁ * d₁.alpha u + lam₂ * d₂.alpha u) ∧
        (∀ e ∈ L.gridArcs,
          (L.twoWayDualRayE3 S).beta e = lam₁ * d₁.beta e + lam₂ * d₂.beta e) ∧
        ¬ ∃ c : ℝ, 0 < c ∧
          (∀ u ∈ L.validDrive, d₂.alpha u = c * d₁.alpha u) ∧
          (∀ e ∈ L.gridArcs, d₂.beta e = c * d₁.beta e) := by
  rintro ⟨lam₁, lam₂, d₁, d₂, hlam₁, hlam₂, hd₁, hd₂, hnz₁, hnz₂, hca, hcb, hnot⟩
  obtain ⟨t₁, t₂, ht₁, ht₂, _, hda, hdb⟩ :=
    twoWayDualRayE3_coneDecomposition hS hne hconn hd₁ hd₂ hlam₁ hlam₂ hca hcb
  have ht₁_pos : 0 < t₁ := by
    refine lt_of_le_of_ne ht₁ ?_
    rintro rfl
    rcases hnz₁ with ⟨u, hu, hne0⟩ | ⟨e, he, hne0⟩
    · exact hne0 (by simpa using (hda u hu).1)
    · exact hne0 (by simpa using (hdb e he).1)
  have ht₂_pos : 0 < t₂ := by
    refine lt_of_le_of_ne ht₂ ?_
    rintro rfl
    rcases hnz₂ with ⟨u, hu, hne0⟩ | ⟨e, he, hne0⟩
    · exact hne0 (by simpa using (hda u hu).2)
    · exact hne0 (by simpa using (hdb e he).2)
  refine hnot ⟨t₂ / t₁, div_pos ht₂_pos ht₁_pos, fun u hu ↦ ?_, fun e he ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hda u hu
    rw [h1, h2]
    field_simp [ht₁_pos.ne']
  · obtain ⟨h1, h2⟩ := hdb e he
    rw [h1, h2]
    field_simp [ht₁_pos.ne']

private lemma sum_Ico_sub_eq_of_le (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Finset.Ico a b, (f (r + 1) - f r) = f b - f a := by
  induction hab with
  | refl => simp
  | @step m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

/-- **Layer-cake Benders dual characterization (`main_v3.tex:1409–1452`)**: assuming
`(p, q) ∈ D`, `vars ≥ 0`, `y_{pq} = 1`, and `0 ≤ M`, the Benders feasibility cuts hold for all
dual cone assignments `d ∈ TwoWayDualCone` if and only if the simplified cut `(eq:simplified_cut)`
holds for every subset `S ⊆ D \ {(p, q)}`. -/
theorem twoWayDualObj_nonneg_iff_simplifiedCut {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {M : ℝ} (hent : L.entrance ∈ L.validDrive)
    (hnn : L.NonnegLayout vars) (hy_ent : vars.y L.entrance = 1) (hM : 0 ≤ M) :
    (∀ d : TwoWayDualAssignment μ ν, L.TwoWayDualCone d → 0 ≤ L.twoWayDualObj vars M d) ↔
      (∀ S : Finset (Fin μ × Fin ν), S ⊆ L.validDrive \ {L.entrance} →
        ∑ u ∈ S, vars.y u ≤
          ∑ e ∈ L.gridArcs.filter (fun e ↦ e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S), M * vars.y e.2) := by
  classical
  have hnn_y := ((L.nonnegLayout_def vars).mp hnn).2.2
  constructor
  · intro hdual S hS
    have h0 := hdual (L.twoWayDualRayE3 S) (twoWayDualRayE3_mem_cone hS)
    rw [twoWayDualObj_twoWayDualRayE3 hS] at h0
    linarith
  · intro hcut d hd
    obtain ⟨hd1, _, hd3, hd4, hd45, hd5⟩ := (L.twoWayDualCone_def d).mp hd
    let D' : Finset (Fin μ × Fin ν) := L.validDrive \ {L.entrance}
    let T : Finset ℝ := {0, d.alpha L.entrance} ∪ D'.image (fun u ↦ -d.alpha u)
    have h0T : (0 : ℝ) ∈ T := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    have hentT : d.alpha L.entrance ∈ T :=
      Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hT_pos : 0 < T.card := Finset.card_pos.mpr ⟨0, h0T⟩
    let n : ℕ := T.card - 1
    have hcard : T.card = n + 1 := (Nat.sub_add_cancel hT_pos).symm
    let iso : Fin (n + 1) ≃o T := T.orderIsoOfFin hcard
    let emb : Fin (n + 1) ↪o ℝ := T.orderEmbOfFin hcard
    let t : ℕ → ℝ := fun i ↦ if hi : i ≤ n then emb ⟨i, Nat.lt_succ_of_le hi⟩ else 0
    have hT_nn : ∀ x ∈ T, 0 ≤ x := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx0 | hximg
      · rcases Finset.mem_insert.mp hx0 with rfl | hx1
        · exact le_rfl
        · rw [Finset.mem_singleton.mp hx1]; exact hd45
      · obtain ⟨u, huD', rfl⟩ := Finset.mem_image.mp hximg
        exact neg_nonneg.mpr (hd4 u huD')
    have ht_mem : ∀ i ≤ n, t i ∈ T := fun i hi ↦ by
      dsimp [t]; simp only [hi, ↓reduceDIte]; exact Finset.orderEmbOfFin_mem T hcard _
    have ht_le_iff : ∀ {i j : ℕ}, i ≤ n → j ≤ n → (t i ≤ t j ↔ i ≤ j) := by
      intro i j hi hj
      dsimp [t]; simp only [hi, hj, ↓reduceDIte]
      exact emb.le_iff_le
    have ht_lt_iff : ∀ {i j : ℕ}, i ≤ n → j ≤ n → (t i < t j ↔ i < j) := by
      intro i j hi hj
      dsimp [t]; simp only [hi, hj, ↓reduceDIte]
      exact emb.lt_iff_lt
    have hidx : ∀ x ∈ T, ∃ i ≤ n, t i = x := by
      intro x hx
      let j : Fin (n + 1) := iso.symm ⟨x, hx⟩
      have hj_le : j.1 ≤ n := Nat.le_of_lt_succ j.2
      refine ⟨j.1, hj_le, ?_⟩
      dsimp [t]; simp only [hj_le, ↓reduceIte]
      rw [← Finset.coe_orderIsoOfFin_apply T hcard j]
      simp [j, iso]
    have ht_zero : t 0 = 0 := by
      obtain ⟨j, hj, hjt⟩ := hidx 0 h0T
      have hle : t 0 ≤ t j := (ht_le_iff (Nat.zero_le n) hj).mpr (Nat.zero_le j)
      have hge : 0 ≤ t 0 := hT_nn (t 0) (ht_mem 0 (Nat.zero_le n))
      linarith
    let Δ : ℕ → ℝ := fun r ↦ t (r + 1) - t r
    let S_step : ℕ → Finset (Fin μ × Fin ν) := fun r ↦
      D'.filter fun u ↦ t (r + 1) ≤ -d.alpha u
    let R : ℕ → TwoWayDualAssignment μ ν := fun r ↦
      if t (r + 1) ≤ d.alpha L.entrance then L.twoWayDualRayE4 (S_step r)
      else L.twoWayDualRayE3 (S_step r)
    have hS_sub : ∀ r, S_step r ⊆ D' := fun _ ↦ Finset.filter_subset _ _
    have hΔ_nonneg : ∀ r ∈ Finset.range n, 0 ≤ Δ r := by
      intro r hr
      have hrn : r < n := Finset.mem_range.mp hr
      have hlt : t r < t (r + 1) := (ht_lt_iff hrn.le hrn).mpr (Nat.lt_succ_self r)
      exact sub_nonneg.mpr hlt.le
    have hR_nonneg : ∀ r ∈ Finset.range n, 0 ≤ L.twoWayDualObj vars M (R r) := by
      intro r _
      dsimp [R]
      split_ifs with hle
      · exact twoWayDualObj_twoWayDualRayE4_nonneg hent hnn hy_ent hM (hS_sub r)
      · rw [twoWayDualObj_twoWayDualRayE3 (hS_sub r)]
        linarith [hcut (S_step r) (hS_sub r)]
    let d_sum : TwoWayDualAssignment μ ν :=
      { alpha := fun u ↦ ∑ r ∈ Finset.range n, Δ r * (R r).alpha u
        beta := fun e ↦ ∑ r ∈ Finset.range n, Δ r * (R r).beta e }
    have hd_sum_obj :
        L.twoWayDualObj vars M d_sum =
          ∑ r ∈ Finset.range n, Δ r * L.twoWayDualObj vars M (R r) := by
      have h1 :
          ∑ u ∈ D', vars.y u * d_sum.alpha u =
            ∑ r ∈ Finset.range n, Δ r * ∑ u ∈ D', vars.y u * (R r).alpha u := by
        calc
          ∑ u ∈ D', vars.y u * (∑ r ∈ Finset.range n, Δ r * (R r).alpha u) =
              ∑ u ∈ D', ∑ r ∈ Finset.range n, Δ r * (vars.y u * (R r).alpha u) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          _ = ∑ r ∈ Finset.range n, ∑ u ∈ D', Δ r * (vars.y u * (R r).alpha u) := Finset.sum_comm
          _ = ∑ r ∈ Finset.range n, Δ r * ∑ u ∈ D', vars.y u * (R r).alpha u := by
            refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
      have h2 :
          ((∑ u ∈ L.validDrive, vars.y u) - 1) * d_sum.alpha L.entrance =
            ∑ r ∈ Finset.range n, Δ r * (((∑ u ∈ L.validDrive, vars.y u) -
              1) * (R r).alpha L.entrance) := by
        dsimp [d_sum]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      have h3 :
          ∑ e ∈ L.gridArcs, M * vars.y e.2 * d_sum.beta e =
            ∑ r ∈ Finset.range n, Δ r * ∑ e ∈ L.gridArcs, M * vars.y e.2 * (R r).beta e := by
        calc
          ∑ e ∈ L.gridArcs, M * vars.y e.2 * (∑ r ∈ Finset.range n, Δ r * (R r).beta e) =
              ∑ e ∈ L.gridArcs, ∑ r ∈ Finset.range n, Δ r * (M * vars.y e.2 * (R r).beta e) := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          _ = ∑ r ∈ Finset.range n, ∑ e ∈ L.gridArcs, Δ r * (M * vars.y e.2 * (R r).beta e) :=
            Finset.sum_comm
          _ = ∑ r ∈ Finset.range n, Δ r * ∑ e ∈ L.gridArcs, M * vars.y e.2 * (R r).beta e := by
            refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
      simp only [twoWayDualObj_def] at ⊢
      rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hd_sum_nonneg : 0 ≤ L.twoWayDualObj vars M d_sum := by
      rw [hd_sum_obj]
      exact Finset.sum_nonneg fun r hr ↦ mul_nonneg (hΔ_nonneg r hr) (hR_nonneg r hr)
    obtain ⟨m, hm_le, htm⟩ := hidx (d.alpha L.entrance) hentT
    have halpha_ent : d_sum.alpha L.entrance = d.alpha L.entrance := by
      dsimp [d_sum]
      have hterm : ∀ r ∈ Finset.range n,
          Δ r * (R r).alpha L.entrance = if r < m then Δ r else 0 := by
        intro r hr
        have hr1 : r + 1 ≤ n := Finset.mem_range.mp hr
        have hent_not : ∀ k, L.entrance ∉ S_step k := fun k h ↦
          (Finset.mem_sdiff.mp (hS_sub k h)).2 (Finset.mem_singleton_self _)
        dsimp [R]
        by_cases hlt : r < m
        · have hle : t (r + 1) ≤ d.alpha L.entrance := by
            rw [← htm]; exact (ht_le_iff hr1 hm_le).mpr hlt
          simp only [hle, hlt, twoWayDualRayE4_alpha, ↓reduceIte, mul_one]
        · have hnot : ¬ t (r + 1) ≤ d.alpha L.entrance := by
            rw [← htm, ht_le_iff hr1 hm_le]; omega
          simp only [hnot, hlt, twoWayDualRayE3_alpha, hent_not r, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.range n).filter (· < m) = Finset.Ico 0 m := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Nat.zero_le,
          true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h hm_le, h⟩⟩
      rw [hfilt, sum_Ico_sub_eq_of_le t (Nat.zero_le m), htm, ht_zero, sub_zero]
    have halpha_sdiff : ∀ u ∈ D', d_sum.alpha u = d.alpha u := by
      intro u huD'
      have huT : -d.alpha u ∈ T := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, huD', rfl⟩)
      obtain ⟨a, ha_le, hta⟩ := hidx (-d.alpha u) huT
      have hu_ne : u ≠ L.entrance := fun h ↦
        (Finset.mem_sdiff.mp huD').2 (Finset.mem_singleton.mpr h)
      dsimp [d_sum]
      have hterm : ∀ r ∈ Finset.range n,
          Δ r * (R r).alpha u = if r < a then -Δ r else 0 := by
        intro r hr
        have hr1 : r + 1 ≤ n := Finset.mem_range.mp hr
        have hRa : (R r).alpha u = if u ∈ S_step r then -1 else 0 := by
          dsimp [R]
          by_cases hle : t (r + 1) ≤ d.alpha L.entrance
          · simp only [hle, ↓reduceIte, twoWayDualRayE4_alpha, hu_ne]
          · simp only [hle, ↓reduceIte, twoWayDualRayE3_alpha]
        rw [hRa]
        have hmem_iff : u ∈ S_step r ↔ r < a := by
          dsimp [S_step]
          rw [Finset.mem_filter, and_iff_right huD', ← hta, ht_le_iff hr1 ha_le]
          omega
        by_cases hlt : r < a
        · simp only [hmem_iff.mpr hlt, hlt, ↓reduceIte]; ring
        · simp only [mt hmem_iff.mp hlt, hlt, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl hterm]
      have hneg :
          ∑ r ∈ Finset.range n, (if r < a then -Δ r else 0) =
            - ∑ r ∈ (Finset.range n).filter (· < a), Δ r := by
        rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
      have hfilt : (Finset.range n).filter (· < a) = Finset.Ico 0 a := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Nat.zero_le,
          true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h ha_le, h⟩⟩
      rw [hneg, hfilt, sum_Ico_sub_eq_of_le t (Nat.zero_le a), hta, ht_zero]
      ring
    have hbeta_le : ∀ e ∈ L.gridArcs, d_sum.beta e ≤ d.beta e := by
      intro e he
      have he1D : e.1 ∈ L.validDrive := (driveDigraph_adj.mp (mem_gridArcs.mp he)).1
      have he2D : e.2 ∈ L.validDrive := (driveDigraph_adj.mp (mem_gridArcs.mp he)).2.1
      by_cases he1_ent : e.1 = L.entrance
      · have h0 : d_sum.beta e = 0 := by
          dsimp [d_sum]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have he1_not : e.1 ∉ S_step r := fun h ↦
            (Finset.mem_sdiff.mp (hS_sub r h)).2 (Finset.mem_singleton.mpr he1_ent)
          dsimp [R]
          split_ifs
          · simp [twoWayDualRayE4_beta, he1_not]
          · simp [twoWayDualRayE3_beta, he1_not]
        rw [h0]
        exact hd5 e he
      · have he1D' : e.1 ∈ D' :=
          Finset.mem_sdiff.mpr ⟨he1D, Finset.notMem_singleton.mpr he1_ent⟩
        have he1T : -d.alpha e.1 ∈ T :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.1, he1D', rfl⟩)
        obtain ⟨a, ha_le, hta⟩ := hidx (-d.alpha e.1) he1T
        by_cases he2_ent : e.2 = L.entrance
        · have hterm : ∀ r ∈ Finset.range n,
              Δ r * (R r).beta e = if m ≤ r ∧ r < a then Δ r else 0 := by
            intro r hr
            have hr1 : r + 1 ≤ n := Finset.mem_range.mp hr
            have hm_le_r_iff : m ≤ r ↔ ¬ t (r + 1) ≤ d.alpha L.entrance := by
              rw [← htm, ht_le_iff hr1 hm_le]; omega
            have ha_gt_r_iff : r < a ↔ e.1 ∈ S_step r := by
              dsimp [S_step]
              rw [Finset.mem_filter, and_iff_right he1D', ← hta, ht_le_iff hr1 ha_le]
              omega
            dsimp [R]
            by_cases hcond : m ≤ r ∧ r < a
            · have hnot : ¬ t (r + 1) ≤ d.alpha L.entrance := hm_le_r_iff.mp hcond.1
              have he1_in : e.1 ∈ S_step r := ha_gt_r_iff.mp hcond.2
              have he2_not : e.2 ∉ S_step r := fun h ↦
                (Finset.mem_sdiff.mp (hS_sub r h)).2 (Finset.mem_singleton.mpr he2_ent)
              have hmem : e ∈ L.gridArcs ∧ e.1 ∈ S_step r ∧ e.2 ∈ L.validDrive \ S_step r :=
                ⟨he, he1_in, Finset.mem_sdiff.mpr ⟨he2D, he2_not⟩⟩
              simp only [hnot, ↓reduceIte, twoWayDualRayE3_beta]
              split_ifs; exact mul_one _
            · by_cases hle : t (r + 1) ≤ d.alpha L.entrance
              · have he2_not : e.2 ∉ (L.validDrive \ S_step r) \ {L.entrance} := fun h ↦
                  (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton.mpr he2_ent)
                have hnot' : ¬ (e ∈ L.gridArcs ∧ e.1 ∈ S_step r ∧
                    e.2 ∈ (L.validDrive \ S_step r) \ {L.entrance}) := fun h ↦ he2_not h.2.2
                simp only [hcond, hle, twoWayDualRayE4_beta, hnot', ↓reduceIte, mul_zero]
              · have hm_r : m ≤ r := hm_le_r_iff.mpr hle
                have hra : ¬ r < a := fun h ↦ hcond ⟨hm_r, h⟩
                have he1_not : e.1 ∉ S_step r := fun h ↦ hra (ha_gt_r_iff.mpr h)
                have hnot' : ¬ (e ∈ L.gridArcs ∧ e.1 ∈ S_step r ∧
                    e.2 ∈ L.validDrive \ S_step r) := fun h ↦ he1_not h.2.1
                simp only [hcond, hle, twoWayDualRayE3_beta, hnot', ↓reduceIte, mul_zero]
          dsimp [d_sum]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
          by_cases hma : m ≤ a
          · have hfilt : (Finset.range n).filter (fun r ↦ m ≤ r ∧ r < a) = Finset.Ico m a := by
              ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h.2 ha_le, h⟩⟩
            rw [hfilt, sum_Ico_sub_eq_of_le t hma, hta, htm]
            have hin : e.1 ∈ L.driveInAdjSet L.entrance :=
              mem_driveInAdjSet.mpr (he2_ent ▸ mem_gridArcs.mp he)
            have h3 := hd3 e.1 hin
            have heq : (e.1, L.entrance) = e := Prod.ext rfl he2_ent.symm
            rw [heq] at h3
            linarith
          · have hfilt : (Finset.range n).filter (fun r ↦ m ≤ r ∧ r < a) = ∅ := by
              ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
                iff_false, not_and]
              intro _ hm_r ha_r; omega
            rw [hfilt, Finset.sum_empty]
            exact hd5 e he
        · have he2D' : e.2 ∈ D' :=
            Finset.mem_sdiff.mpr ⟨he2D, Finset.notMem_singleton.mpr he2_ent⟩
          have he2T : -d.alpha e.2 ∈ T :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.2, he2D', rfl⟩)
          obtain ⟨b, hb_le, htb⟩ := hidx (-d.alpha e.2) he2T
          have hterm : ∀ r ∈ Finset.range n,
              Δ r * (R r).beta e = if b ≤ r ∧ r < a then Δ r else 0 := by
            intro r hr
            have hr1 : r + 1 ≤ n := Finset.mem_range.mp hr
            have ha_gt_r_iff : r < a ↔ e.1 ∈ S_step r := by
              dsimp [S_step]
              rw [Finset.mem_filter, and_iff_right he1D', ← hta, ht_le_iff hr1 ha_le]
              omega
            have hb_le_r_iff : b ≤ r ↔ e.2 ∉ S_step r := by
              dsimp [S_step]
              rw [Finset.mem_filter, not_and, ← htb, ht_le_iff hr1 hb_le]
              exact ⟨fun h _ hle ↦ by omega,
                     fun h ↦ by by_contra hlt; exact h he2D' (by omega)⟩
            have hRbeta : (R r).beta e =
                if e.1 ∈ S_step r ∧ e.2 ∉ S_step r then 1 else 0 := by
              dsimp [R]; split_ifs with hle hc1 hc2 <;> simp_all
            rw [hRbeta]
            by_cases hcond : b ≤ r ∧ r < a
            · have h12 : e.1 ∈ S_step r ∧ e.2 ∉ S_step r :=
                ⟨ha_gt_r_iff.mp hcond.2, hb_le_r_iff.mp hcond.1⟩
              split_ifs; exact mul_one _
            · have hnot12 : ¬ (e.1 ∈ S_step r ∧ e.2 ∉ S_step r) :=
                fun h ↦ hcond ⟨hb_le_r_iff.mpr h.2, ha_gt_r_iff.mpr h.1⟩
              simp only [hcond, hnot12, ↓reduceIte, mul_zero]
          dsimp [d_sum]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
          by_cases hba : b ≤ a
          · have hfilt : (Finset.range n).filter (fun r ↦ b ≤ r ∧ r < a) = Finset.Ico b a := by
              ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h.2 ha_le, h⟩⟩
            rw [hfilt, sum_Ico_sub_eq_of_le t hba, hta, htb]
            linarith [hd1 e he he1_ent he2_ent]
          · have hfilt : (Finset.range n).filter (fun r ↦ b ≤ r ∧ r < a) = ∅ := by
              ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
                iff_false, not_and]
              intro _ hb_r ha_r; omega
            rw [hfilt, Finset.sum_empty]
            exact hd5 e he
    have hobj_le : L.twoWayDualObj vars M d_sum ≤ L.twoWayDualObj vars M d := by
      rw [twoWayDualObj_def, twoWayDualObj_def]
      have hsum1 :
          ∑ u ∈ D', vars.y u * d_sum.alpha u = ∑ u ∈ D', vars.y u * d.alpha u :=
        Finset.sum_congr rfl fun u hu ↦ by rw [halpha_sdiff u hu]
      have hterm2 :
          ((∑ u ∈ L.validDrive, vars.y u) - 1) * d_sum.alpha L.entrance =
            ((∑ u ∈ L.validDrive, vars.y u) - 1) * d.alpha L.entrance := by
        rw [halpha_ent]
      have hsum3 :
          ∑ e ∈ L.gridArcs, M * vars.y e.2 * d_sum.beta e ≤
            ∑ e ∈ L.gridArcs, M * vars.y e.2 * d.beta e := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have he2D : e.2 ∈ L.validDrive := (driveDigraph_adj.mp (mem_gridArcs.mp he)).2.1
        exact mul_le_mul_of_nonneg_left (hbeta_le e he) (mul_nonneg hM (hnn_y e.2 he2D))
      linarith
    exact hd_sum_nonneg.trans hobj_le

/-- Connected-component reduction for `(eq:simplified_cut)` (`main_v3.tex:1407`): it suffices to
enforce `(eq:simplified_cut)` only on nonempty subsets `S ⊆ D \ {(p, q)}` with connected
induced subgraph `G(S)`. -/
theorem twoWaySimplifiedCut_iff_twoWayConnectedOn {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {M : ℝ} (hnn : L.NonnegLayout vars) (hM : 0 ≤ M) :
    (∀ S : Finset (Fin μ × Fin ν), S ⊆ L.validDrive \ {L.entrance} →
      ∑ u ∈ S, vars.y u ≤
        ∑ e ∈ L.gridArcs.filter (fun e ↦ e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S), M * vars.y e.2) ↔
    (∀ S : Finset (Fin μ × Fin ν), S ⊆ L.validDrive \ {L.entrance} →
      S.Nonempty → L.TwoWayConnectedOn S →
      ∑ u ∈ S, vars.y u ≤
        ∑ e ∈ L.gridArcs.filter (fun e ↦ e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S), M * vars.y e.2) := by
  classical
  have hnn_y := ((L.nonnegLayout_def vars).mp hnn).2.2
  constructor
  · intro h S hS _ _
    exact h S hS
  · intro hconn S hS
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | ind k ih =>
      by_cases hemp : S = ∅
      · subst hemp
        simp only [Finset.sum_empty]
        exact Finset.sum_nonneg fun e he ↦ mul_nonneg hM
          (hnn_y e.2 (driveDigraph_adj.mp (mem_gridArcs.mp (Finset.mem_filter.mp he).1)).2.1)
      · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        let C : Finset (Fin μ × Fin ν) := S.filter fun v ↦
          ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ L.driveDigraph.Adj a b) u₀ v
        have hC_sub : C ⊆ S := Finset.filter_subset _ _
        have hu₀C : u₀ ∈ C := Finset.mem_filter.mpr ⟨hu₀, ReflTransGen.refl⟩
        have hC_ne : C.Nonempty := ⟨u₀, hu₀C⟩
        have hreach_symm : ∀ {T : Finset (Fin μ × Fin ν)} {x y : Fin μ × Fin ν},
            ReflTransGen (fun a b ↦ a ∈ T ∧ b ∈ T ∧ L.driveDigraph.Adj a b) x y →
            ReflTransGen (fun a b ↦ a ∈ T ∧ b ∈ T ∧ L.driveDigraph.Adj a b) y x := by
          intro T x y hp
          induction hp with
          | refl => exact ReflTransGen.refl
          | @tail a b _ hab ihp =>
            exact ReflTransGen.head ⟨hab.2.1, hab.1, L.isSymmetric_driveDigraph hab.2.2⟩ ihp
        have hC_closed : ∀ a ∈ C, ∀ b ∈ S, L.driveDigraph.Adj a b → b ∈ C := by
          intro a ha b hb hab
          have haS := (Finset.mem_filter.mp ha).1
          have hpa := (Finset.mem_filter.mp ha).2
          exact Finset.mem_filter.mpr ⟨hb, ReflTransGen.tail hpa ⟨haS, hb, hab⟩⟩
        have hC_conn : L.TwoWayConnectedOn C := by
          rw [twoWayConnectedOn_def]
          intro a ha b hb
          have lift : ∀ {x y : Fin μ × Fin ν},
              ReflTransGen (fun p q ↦ p ∈ S ∧ q ∈ S ∧ L.driveDigraph.Adj p q) u₀ x →
              ReflTransGen (fun p q ↦ p ∈ S ∧ q ∈ S ∧ L.driveDigraph.Adj p q) x y →
              ReflTransGen (fun p q ↦ p ∈ C ∧ q ∈ C ∧ L.driveDigraph.Adj p q) x y := by
            intro x y hux hxy
            induction hxy with
            | refl => exact ReflTransGen.refl
            | @tail p q hpq hpq_adj ihq =>
              have hpC : p ∈ C :=
                Finset.mem_filter.mpr ⟨hpq_adj.1, hux.trans hpq⟩
              have hqC : q ∈ C := hC_closed p hpC q hpq_adj.2.1 hpq_adj.2.2
              exact ReflTransGen.tail ihq ⟨hpC, hqC, hpq_adj.2.2⟩
          exact (hreach_symm (lift ReflTransGen.refl (Finset.mem_filter.mp ha).2)).trans
            (lift ReflTransGen.refl (Finset.mem_filter.mp hb).2)
        have hcut_C := hconn C (hC_sub.trans hS) hC_ne hC_conn
        let R := S \ C
        have hR_sub : R ⊆ L.validDrive \ {L.entrance} := Finset.sdiff_subset.trans hS
        have hR_card : R.card < k := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.sdiff_ssubset hC_sub hC_ne)
        have hcut_R := ih R.card hR_card R hR_sub rfl
        have hdisj_CR : Disjoint C R := disjoint_sdiff_self_right
        have hunion_CR : C ∪ R = S := Finset.union_sdiff_of_subset hC_sub
        have hlhs_split : ∑ u ∈ S, vars.y u = (∑ u ∈ C, vars.y u) + ∑ u ∈ R, vars.y u := by
          rw [← hunion_CR, Finset.sum_union hdisj_CR]
        let A_S := L.gridArcs.filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S
        let A_C := L.gridArcs.filter fun e ↦ e.1 ∈ C ∧ e.2 ∈ L.validDrive \ C
        let A_R := L.gridArcs.filter fun e ↦ e.1 ∈ R ∧ e.2 ∈ L.validDrive \ R
        have hAC_sub : A_C ⊆ A_S := by
          intro e he
          obtain ⟨heA, he1C, he2⟩ := Finset.mem_filter.mp he
          obtain ⟨he2D, he2_notC⟩ := Finset.mem_sdiff.mp he2
          refine Finset.mem_filter.mpr ⟨heA, hC_sub he1C, Finset.mem_sdiff.mpr ⟨he2D,
            fun he2S ↦ ?_⟩⟩
          exact he2_notC (hC_closed e.1 he1C e.2 he2S (mem_gridArcs.mp heA))
        have hAR_sub : A_R ⊆ A_S := by
          intro e he
          obtain ⟨heA, he1R, he2⟩ := Finset.mem_filter.mp he
          obtain ⟨he2D, he2_notR⟩ := Finset.mem_sdiff.mp he2
          refine Finset.mem_filter.mpr
            ⟨heA, Finset.sdiff_subset he1R, Finset.mem_sdiff.mpr ⟨he2D, fun he2S ↦ ?_⟩⟩
          have he2C : e.2 ∈ C := by
            by_contra he2_notC
            exact he2_notR (Finset.mem_sdiff.mpr ⟨he2S, he2_notC⟩)
          have he1C : e.1 ∈ C :=
            hC_closed e.2 he2C e.1 (Finset.sdiff_subset he1R)
              (L.isSymmetric_driveDigraph (mem_gridArcs.mp heA))
          exact (Finset.mem_sdiff.mp he1R).2 he1C
        have hdisj_AC_AR : Disjoint A_C A_R := by
          rw [Finset.disjoint_left]
          intro e heC heR
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp heR).2.1).2
            (Finset.mem_filter.mp heC).2.1
        have hrhs_le :
            (∑ e ∈ A_C, M * vars.y e.2) + ∑ e ∈ A_R, M * vars.y e.2 ≤
              ∑ e ∈ A_S, M * vars.y e.2 := by
          rw [← Finset.sum_union hdisj_AC_AR]
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hAC_sub hAR_sub)
            fun e he _ ↦ mul_nonneg hM
              (hnn_y e.2 (driveDigraph_adj.mp (mem_gridArcs.mp (Finset.mem_filter.mp he).1)).2.1)
        linarith

/-- Equivalence between `eq:simplified_cut` and vertex-cut connectivity `(29)` on binary layouts
with `y_{pq} = 1` and `M ≥ |D| - 1`. -/
theorem twoWaySimplifiedCut_iff_twoWayVertexCut {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {M : ℝ} (hent : L.entrance ∈ L.validDrive)
    (hb : L.BinaryLayout vars) (hfix : L.FixedTwoWayDrive vars) (hM : L.defaultBigM ≤ M) :
    (∀ S : Finset (Fin μ × Fin ν), S ⊆ L.validDrive \ {L.entrance} →
      ∑ u ∈ S, vars.y u ≤
        ∑ e ∈ L.gridArcs.filter (fun e ↦ e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S), M * vars.y e.2) ↔
    L.TwoWayVertexCut vars := by
  have hbin := ((L.binaryLayout_def vars).mp hb).2.2
  have hnn_y := ((L.nonnegLayout_def vars).mp hb.nonneg).2.2
  have hy_ent : vars.y L.entrance = 1 :=
    (L.fixedTwoWayDrive_def vars).mp hfix L.entrance
      (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hM_nn : 0 ≤ M := (defaultBigM_nonneg_of_entrance hent).trans hM
  constructor
  · intro hcut
    rw [twoWayVertexCut_def]
    intro V hV u hu
    obtain ⟨hV_sub, hV_ent⟩ := (L.isTwoWayVertexSep_def V).mp hV
    by_contra hlt
    push Not at hlt
    have huD : u ∈ L.validDrive := (mem_twoWayPartitionComp.mp hu).1
    have hsumV_nn : 0 ≤ ∑ v ∈ V, vars.y v :=
      Finset.sum_nonneg fun v hv ↦ hnn_y v (hV_sub hv)
    have hu1 : vars.y u = 1 := by
      rcases hbin u huD with h0 | h1 <;> [linarith; exact h1]
    have hv0 : ∀ v ∈ V, vars.y v = 0 := by
      intro v hv
      rcases hbin v (hV_sub hv) with h0 | h1
      · exact h0
      · exfalso
        have hle := Finset.single_le_sum (fun w hw ↦ hnn_y w (hV_sub hw)) hv
        linarith
    let W := L.twoWayPartitionComp V
    have hW_sub : W ⊆ L.validDrive \ {L.entrance} :=
      twoWayPartitionComp_subset_sdiff_entrance hV_ent
    have hW_cut := hcut W hW_sub
    have hrhs0 :
        ∑ e ∈ L.gridArcs.filter (fun e ↦ e.1 ∈ W ∧ e.2 ∈ L.validDrive \ W), M * vars.y e.2 = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      obtain ⟨heA, he1W, he2⟩ := Finset.mem_filter.mp he
      obtain ⟨he2D, he2_notW⟩ := Finset.mem_sdiff.mp he2
      have he2V : e.2 ∈ V := by
        by_contra he2_notV
        have he2_side : e.2 ∈ L.twoWayPartitionSide V := by
          by_contra he2_notSide
          exact he2_notW (mem_twoWayPartitionComp.mpr ⟨he2D, he2_notSide, he2_notV⟩)
        exact (no_adj_between_twoWayPartitions he2_side he1W).2 (mem_gridArcs.mp heA)
      rw [hv0 e.2 he2V, mul_zero]
    have hlhs1 : 1 ≤ ∑ w ∈ W, vars.y w := by
      rw [← hu1]
      exact Finset.single_le_sum (fun w hw ↦ hnn_y w (mem_twoWayPartitionComp.mp hw).1) hu
    linarith
  · intro hcut S hS
    by_cases hact : ∃ u₀ ∈ S, vars.y u₀ = 1
    · obtain ⟨u₀, hu₀, hu₀1⟩ := hact
      by_cases hex_out : ∃ e ∈ L.gridArcs.filter (fun e ↦ e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S),
          vars.y e.2 = 1
      · obtain ⟨e₀, he₀, he₀1⟩ := hex_out
        have hM_le_rhs :
            M ≤ ∑ e ∈ L.gridArcs.filter (fun e ↦ e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S),
              M * vars.y e.2 := by
          calc
            M = M * vars.y e₀.2 := by rw [he₀1, mul_one]
            _ ≤ ∑ e ∈ L.gridArcs.filter (fun e ↦ e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S),
                  M * vars.y e.2 :=
              Finset.single_le_sum (fun e he ↦ mul_nonneg hM_nn
                (hnn_y e.2 (driveDigraph_adj.mp (mem_gridArcs.mp (Finset.mem_filter.mp he).1)).2.1))
                he₀
        have hlhs_le_M : ∑ u ∈ S, vars.y u ≤ M := by
          have hsum_le_card : ∑ u ∈ S, vars.y u ≤ (S.card : ℝ) := by
            calc
              ∑ u ∈ S, vars.y u ≤ ∑ _u ∈ S, (1 : ℝ) :=
                Finset.sum_le_sum fun u hu ↦ by
                  rcases hbin u (Finset.mem_sdiff.mp (hS hu)).1 with h0 | h1 <;> linarith
              _ = (S.card : ℝ) := by simp
          have hcard_le : S.card ≤ L.validDrive.card - 1 := by
            have heq : (L.validDrive \ {L.entrance}).card = L.validDrive.card - 1 := by
              have hsdiff : L.validDrive \ {L.entrance} = L.validDrive.erase L.entrance := by
                ext u; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
              rw [hsdiff, Finset.card_erase_of_mem hent]
            exact (Finset.card_le_card hS).trans heq.le
          have hposD : 1 ≤ L.validDrive.card := Finset.card_pos.mpr ⟨L.entrance, hent⟩
          have hcard_real : (S.card : ℝ) ≤ L.defaultBigM := by
            rw [defaultBigM_def]
            have h1 : (S.card : ℝ) ≤ ((L.validDrive.card - 1 : ℕ) : ℝ) := by
              exact_mod_cast hcard_le
            rwa [Nat.cast_sub hposD, Nat.cast_one] at h1
          exact hsum_le_card.trans (hcard_real.trans hM)
        exact hlhs_le_M.trans hM_le_rhs
      · push Not at hex_out
        classical
        let V : Finset (Fin μ × Fin ν) :=
          (L.validDrive \ S).filter fun v ↦ ∃ a ∈ S, L.driveDigraph.Adj a v
        have hV_sub : V ⊆ L.validDrive := Finset.Subset.trans (Finset.filter_subset _ _)
          Finset.sdiff_subset
        have hV_ent : L.entrance ∉ V := by
          intro hentV
          obtain ⟨_, a, haS, hadj⟩ := Finset.mem_filter.mp hentV
          have hent_sdiff : L.entrance ∈ L.validDrive \ S :=
            Finset.mem_sdiff.mpr ⟨hent, fun h ↦ (Finset.mem_sdiff.mp (hS h)).2
              (Finset.mem_singleton_self _)⟩
          have he_mem : (a, L.entrance) ∈
              L.gridArcs.filter (fun e ↦ e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S) :=
            Finset.mem_filter.mpr ⟨mem_gridArcs.mpr hadj, haS, hent_sdiff⟩
          exact hex_out (a, L.entrance) he_mem hy_ent
        have hV_sep : L.IsTwoWayVertexSep V := (L.isTwoWayVertexSep_def V).mpr ⟨hV_sub, hV_ent⟩
        have hu₀_comp : u₀ ∈ L.twoWayPartitionComp V := by
          have hu₀D : u₀ ∈ L.validDrive := (Finset.mem_sdiff.mp (hS hu₀)).1
          have hu₀_notV : u₀ ∉ V := fun h ↦
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hu₀
          refine mem_twoWayPartitionComp.mpr ⟨hu₀D, fun hside ↦ ?_, hu₀_notV⟩
          obtain ⟨_, hreach⟩ := mem_twoWayPartitionSide.mp hside
          obtain ⟨_, hp⟩ := (L.reachableAvoidingEntrance_def V u₀).mp hreach
          have avoid_S : ∀ {x},
              ReflTransGen (fun a b ↦ a ∉ V ∧ b ∉ V ∧ L.driveDigraph.Adj a b) L.entrance x →
              x ∉ S := by
            intro x hx
            induction hx with
            | refl =>
              exact fun h ↦ (Finset.mem_sdiff.mp (hS h)).2 (Finset.mem_singleton_self _)
            | @tail a b _ hab ih =>
              intro hbS
              have haD : a ∈ L.validDrive := (driveDigraph_adj.mp hab.2.2).1
              exact hab.1 (Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨haD, ih⟩, b, hbS,
                 L.isSymmetric_driveDigraph hab.2.2⟩)
          exact avoid_S hp hu₀
        have hv0 : ∀ v ∈ V, vars.y v = 0 := by
          intro v hv
          obtain ⟨hv_sdiff, a, haS, hadj⟩ := Finset.mem_filter.mp hv
          have hvD := (Finset.mem_sdiff.mp hv_sdiff).1
          rcases hbin v hvD with h0 | h1
          · exact h0
          · exfalso
            have he_mem : (a, v) ∈
                L.gridArcs.filter (fun e ↦ e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S) :=
              Finset.mem_filter.mpr ⟨mem_gridArcs.mpr hadj, haS, hv_sdiff⟩
            exact hex_out (a, v) he_mem h1
        have hle := (L.twoWayVertexCut_def vars).mp hcut V hV_sep u₀ hu₀_comp
        have hsum0 : ∑ v ∈ V, vars.y v = 0 := Finset.sum_eq_zero hv0
        linarith
    · push Not at hact
      have hlhs0 : ∑ u ∈ S, vars.y u = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        rcases hbin u (Finset.mem_sdiff.mp (hS hu)).1 with h0 | h1
        · exact h0
        · exact absurd h1 (hact u hu)
      rw [hlhs0]
      exact Finset.sum_nonneg fun e he ↦ mul_nonneg hM_nn
        (hnn_y e.2 (driveDigraph_adj.mp (mem_gridArcs.mp (Finset.mem_filter.mp he).1)).2.1)

/-- **Theorem 1 (`theorem:two_way`, `main_v3.tex:1335–1338`)**: exact integer feasibility
equivalence between the flow-based two-way formulation `F^{flow}_{2W}` (`TwoWayMIPFeasible`) and
the strengthened connectivity-cut formulation `F^{CCC}_{2W}` (`TwoWayCCCFeasible`). -/
theorem theorem1_twoWayFlow_iff_twoWayCCC {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {M : ℝ} (hent : L.entrance ∈ L.validDrive) (hw : 0 < L.driveWidth)
    (hM : L.defaultBigM ≤ M) :
    (∃ f : FlowAssignment μ ν, L.TwoWayMIPFeasible vars f M) ↔
      L.TwoWayCCCFeasible vars :=
  (twoWayBranchCutFeasible_iff_exists_flow hent hM).trans
    (twoWayCCCFeasible_iff_branchCutFeasible hw).symm

/-- Literal `(3)`-only counterpart of Theorem 1 (`theorem:two_way`) between
`TwoWayMIPFeasibleLit` and `TwoWayCCCFeasibleLit`. -/
theorem theorem1_twoWayFlowLit_iff_twoWayCCCLit {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {M : ℝ} (hent : L.entrance ∈ L.validDrive)
    (hw : 0 < L.driveWidth) (hM : L.defaultBigM ≤ M) :
    (∃ f : FlowAssignment μ ν, L.TwoWayMIPFeasibleLit vars f M) ↔
      L.TwoWayCCCFeasibleLit vars :=
  (twoWayBranchCutFeasibleLit_iff_exists_flow hent hM).trans
    (twoWayCCCFeasibleLit_iff_branchCutFeasibleLit hw).symm

end BendersEquiv

end GridLot

end Papers.arxiv_2506_09961
