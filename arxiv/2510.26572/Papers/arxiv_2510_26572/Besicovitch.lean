module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sejal Babel, Martha Łącka,
   Marcel Mroczek, "Generic Points in a Characteristic Class for Amenable Group Actions
   Are Closed in the Besicovitch Pseudometric", arXiv:2510.26572,
   https://arxiv.org/abs/2510.26572. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26572.Defs

import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Besicovitch Pseudometric Equivalence and Quasigeneric Hausdorff Continuity

Formalization of Theorems 2.3, 2.4, and 2.5 of `arXiv:2510.26572` (Babel, Łącka, Mroczek):

- **Theorem 2.3 (`\label{lem:db-prim}`)**: Uniform equivalence of $D_{B,\mathcal{F}}$ and
  $D'_{B,\mathcal{F}}$ on $X^G$ (and on $X$ via orbits), with modulus of uniform equivalence
  independent of the Følner sequence $\mathcal{F}$
  (`uniformEquiv_besicovitchSeqDist_besicovitchDensityDist`,
  `uniformEquiv_besicovitchDist_besicovitchDensityDist`).
- **Theorem 2.4 (`\label{HD}`)**: Uniform continuity of $x \mapsto \hat{\omega}_{\mathcal{F}}(x)$
  with respect to $D_{B,\mathcal{F}}$ and the Hausdorff distance $\mathcal{H}_P$ induced by the
  Lévy–Prokhorov metric on $\mathcal{M}(X)$, with modulus independent of $\mathcal{F}$
  (`hausdorffDist_omegaHat_lt`).
- **Theorem 2.5 (`\label{unequ}`)**: Uniform equivalence of $D_{B,\mathcal{F}}$ (for any admissible
  metric on $\mathcal{A}^G$ with finite discrete $\mathcal{A}$) and the $\bar{d}_{\mathcal{F}}$
  pseudometric, with modulus independent of $\mathcal{F}$
  (`uniformEquiv_besicovitchDist_dbarSeqDist`).
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise symmDiff Topology

namespace Papers.arxiv_2510_26572

/-! ### Helper lemmas for `upperAsympDensityF` and `limsup` bounds -/

private lemma upperAsympDensityF_eq_limsup_filter {G : Type*} (F : ℕ → Finset G)
    (P : G → Prop) [DecidablePred P] :
    upperAsympDensityF F {g | P g} =
      Filter.limsup (fun n ↦ (((F n).filter P).card : ℝ) / ((F n).card : ℝ)) atTop := by
  rw [upperAsympDensityF_def]
  congr 1 with n
  have heq : {g | P g} ∩ (F n : Set G) = (((F n).filter P : Finset G) : Set G) := by
    ext g
    simp [and_comm]
  rw [heq, Set.ncard_coe_finset]

private lemma upperAsympDensityF_biUnion_le {G : Type*} (F : ℕ → Finset G)
    (K : Finset G) (A : G → Set G) :
    upperAsympDensityF F (⋃ h ∈ K, A h) ≤ ∑ h ∈ K, upperAsympDensityF F (A h) := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (upperAsympDensityF_union_le F _ _).trans (add_le_add le_rfl ih)

private lemma filter_card_div_nonneg {G : Type*} (F : ℕ → Finset G)
    (P : G → Prop) [DecidablePred P] (n : ℕ) :
    0 ≤ (((F n).filter P).card : ℝ) / ((F n).card : ℝ) := by
  positivity

private lemma filter_card_div_le_one {G : Type*} (F : ℕ → Finset G)
    (P : G → Prop) [DecidablePred P] (n : ℕ) :
    (((F n).filter P).card : ℝ) / ((F n).card : ℝ) ≤ 1 := by
  by_cases h0 : (F n).card = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    exact (div_le_one hpos).mpr (Nat.cast_le.mpr (Finset.card_filter_le _ _))

private lemma filter_card_div_bddAbove {G : Type*} (F : ℕ → Finset G)
    (P : G → Prop) [DecidablePred P] :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (((F n).filter P).card : ℝ) / ((F n).card : ℝ)) :=
  ⟨1, eventually_map.mpr (Eventually.of_forall (filter_card_div_le_one F P))⟩

private lemma filter_card_div_cobounded {G : Type*} (F : ℕ → Finset G)
    (P : G → Prop) [DecidablePred P] :
    IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ (((F n).filter P).card : ℝ) / ((F n).card : ℝ)) :=
  isCoboundedUnder_le_of_le atTop (filter_card_div_nonneg F P)

private lemma seq_avg_bddAbove_of_le {G X : Type*} [PseudoMetricSpace X]
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u v : X, dist u v ≤ M)
    (F : ℕ → Finset G) (x z : G → X) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun N ↦ ((F N).card : ℝ)⁻¹ * ∑ g ∈ F N, dist (x g) (z g)) := by
  refine ⟨M, eventually_map.mpr (Eventually.of_forall fun N ↦ ?_)⟩
  by_cases h0 : (F N).card = 0
  · simp [h0, hM0]
  · have hpos : (0 : ℝ) < (F N).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    calc ((F N).card : ℝ)⁻¹ * ∑ g ∈ F N, dist (x g) (z g)
        ≤ ((F N).card : ℝ)⁻¹ * ∑ _g ∈ F N, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ hM (x g) (z g))
            (inv_nonneg.mpr hpos.le)
      _ = M := by simp [Finset.sum_const, nsmul_eq_mul, hpos.ne']

/-! ### 1. Uniform equivalence of `D_{B,F}` and `D'_{B,F}` (Theorem 2.3) -/

section UniformEquivDbPrim

variable {G X : Type*} [PseudoMetricSpace X]

private lemma besicovitchDensityDist_le_of_besicovitchSeqDist_lt_of_diam
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u v : X, dist u v ≤ M)
    {F : ℕ → Finset G} (hF : ∀ n, (F n).Nonempty) {x z : G → X} {δ : ℝ} (hδ : 0 < δ)
    (hlt : besicovitchSeqDist F x z < δ ^ 2) :
    besicovitchDensityDist F x z ≤ δ := by
  classical
  rw [besicovitchSeqDist_def] at hlt
  have hbdd_avg := seq_avg_bddAbove_of_le hM0 hM F x z
  have hcobdd_avg : IsCoboundedUnder (· ≤ ·) atTop
      (fun N ↦ ((F N).card : ℝ)⁻¹ * ∑ g ∈ F N, dist (x g) (z g)) :=
    isCoboundedUnder_le_of_le atTop fun _ ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
  have htail : upperAsympDensityF F {g : G | δ ≤ dist (x g) (z g)} < δ := by
    rw [upperAsympDensityF_eq_limsup_filter]
    have hbdd_scaled : IsBoundedUnder (· ≤ ·) atTop
        (fun N ↦ δ⁻¹ * (((F N).card : ℝ)⁻¹ * ∑ g ∈ F N, dist (x g) (z g))) := by
      obtain ⟨C, hC⟩ := hbdd_avg
      refine ⟨δ⁻¹ * C, eventually_map.mpr ?_⟩
      filter_upwards [eventually_map.mp hC] with N hN
      exact mul_le_mul_of_nonneg_left hN (inv_nonneg.mpr hδ.le)
    have hmul_limsup :
        limsup (fun N ↦ δ⁻¹ * (((F N).card : ℝ)⁻¹ * ∑ g ∈ F N, dist (x g) (z g))) atTop =
          δ⁻¹ * limsup (fun N ↦ ((F N).card : ℝ)⁻¹ * ∑ g ∈ F N, dist (x g) (z g)) atTop :=
      ((Monotone.map_limsup_of_continuousAt (f := fun t : ℝ ↦ δ⁻¹ * t)
        (F := atTop) (a := fun N ↦ ((F N).card : ℝ)⁻¹ * ∑ g ∈ F N, dist (x g) (z g))
        (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hδ.le))
        (continuous_const_mul δ⁻¹).continuousAt
        hbdd_avg hcobdd_avg)).symm
    have hle : limsup (fun N ↦ (((F N).filter fun g ↦ δ ≤ dist (x g) (z g)).card : ℝ) /
        ((F N).card : ℝ)) atTop ≤
        δ⁻¹ * limsup (fun N ↦ ((F N).card : ℝ)⁻¹ * ∑ g ∈ F N, dist (x g) (z g)) atTop := by
      rw [← hmul_limsup]
      refine limsup_le_limsup ?_ (filter_card_div_cobounded F _) hbdd_scaled
      filter_upwards with N
      have hmarkov : δ * (((F N).filter fun g ↦ δ ≤ dist (x g) (z g)).card : ℝ) ≤
          ∑ g ∈ F N, dist (x g) (z g) := by
        calc δ * (((F N).filter fun g ↦ δ ≤ dist (x g) (z g)).card : ℝ)
            = ∑ _g ∈ (F N).filter (fun g ↦ δ ≤ dist (x g) (z g)), δ := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ g ∈ (F N).filter (fun g ↦ δ ≤ dist (x g) (z g)), dist (x g) (z g) :=
                Finset.sum_le_sum fun g hg ↦ (Finset.mem_filter.mp hg).2
          _ ≤ ∑ g ∈ F N, dist (x g) (z g) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ ↦ dist_nonneg
      have hcard_pos : (0 : ℝ) < (F N).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hF N))
      rw [div_eq_inv_mul]
      calc ((F N).card : ℝ)⁻¹ * (((F N).filter fun g ↦ δ ≤ dist (x g) (z g)).card : ℝ)
          = δ⁻¹ * (((F N).card : ℝ)⁻¹ *
              (δ * (((F N).filter fun g ↦ δ ≤ dist (x g) (z g)).card : ℝ))) := by
              field_simp [hδ.ne', hcard_pos.ne']
        _ ≤ δ⁻¹ * (((F N).card : ℝ)⁻¹ * ∑ g ∈ F N, dist (x g) (z g)) := by
              gcongr
    calc limsup (fun N ↦ (((F N).filter fun g ↦ δ ≤ dist (x g) (z g)).card : ℝ) /
          ((F N).card : ℝ)) atTop
        ≤ δ⁻¹ * limsup (fun N ↦ ((F N).card : ℝ)⁻¹ * ∑ g ∈ F N, dist (x g) (z g)) atTop := hle
      _ < δ⁻¹ * δ ^ 2 := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hδ)
      _ = δ := by field_simp [hδ.ne']
  have hbdd_below :
      BddBelow {r : ℝ | 0 < r ∧ upperAsympDensityF F {g : G | r ≤ dist (x g) (z g)} < r} :=
    ⟨0, fun _ hr ↦ hr.1.le⟩
  exact csInf_le hbdd_below ⟨hδ, htail⟩

private lemma besicovitchSeqDist_le_of_besicovitchDensityDist_lt_of_diam
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u v : X, dist u v ≤ M)
    {F : ℕ → Finset G} (hF : ∀ n, (F n).Nonempty) {x z : G → X} {δ : ℝ}
    (hlt : besicovitchDensityDist F x z < δ) :
    besicovitchSeqDist F x z ≤ δ * (1 + M) := by
  classical
  have hnonempty_set :
      {r : ℝ | 0 < r ∧ upperAsympDensityF F {g : G | r ≤ dist (x g) (z g)} < r}.Nonempty :=
    ⟨2, two_pos, (upperAsympDensityF_le_one F _).trans_lt one_lt_two⟩
  have hbdd_below :
      BddBelow {r : ℝ | 0 < r ∧ upperAsympDensityF F {g : G | r ≤ dist (x g) (z g)} < r} :=
    ⟨0, fun _ hr ↦ hr.1.le⟩
  obtain ⟨r, ⟨hr_pos, hr_dens⟩, hr_lt⟩ := (csInf_lt_iff hbdd_below hnonempty_set).mp hlt
  rw [upperAsympDensityF_eq_limsup_filter] at hr_dens
  have hfreq_r : ∀ᶠ N in atTop,
      (((F N).filter fun g ↦ r ≤ dist (x g) (z g)).card : ℝ) / ((F N).card : ℝ) < r :=
    eventually_lt_of_limsup_lt hr_dens (filter_card_div_bddAbove F _)
  rw [besicovitchSeqDist_def]
  have hlimsup_le : limsup (fun N ↦ ((F N).card : ℝ)⁻¹ * ∑ g ∈ F N, dist (x g) (z g)) atTop ≤
      r * (1 + M) := by
    refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun _ ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)) ?_
    filter_upwards [hfreq_r] with N hN
    have hcard_pos : (0 : ℝ) < (F N).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hF N))
    let S₁ := (F N).filter fun g ↦ r ≤ dist (x g) (z g)
    let S₂ := (F N).filter fun g ↦ ¬ (r ≤ dist (x g) (z g))
    have hsplit : ∑ g ∈ F N, dist (x g) (z g) =
        (∑ g ∈ S₁, dist (x g) (z g)) + ∑ g ∈ S₂, dist (x g) (z g) :=
      (Finset.sum_filter_add_sum_filter_not (F N) (fun g ↦ r ≤ dist (x g) (z g)) _).symm
    have hb₁ : ∑ g ∈ S₁, dist (x g) (z g) ≤ (S₁.card : ℝ) * M := by
      calc ∑ g ∈ S₁, dist (x g) (z g)
          ≤ ∑ _g ∈ S₁, M := Finset.sum_le_sum fun g _ ↦ hM (x g) (z g)
        _ = (S₁.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    have hb₂ : ∑ g ∈ S₂, dist (x g) (z g) ≤ ((F N).card : ℝ) * r := by
      calc ∑ g ∈ S₂, dist (x g) (z g)
          ≤ ∑ _g ∈ S₂, r := Finset.sum_le_sum fun g hg ↦
              le_of_not_ge (Finset.mem_filter.mp hg).2
        _ = (S₂.card : ℝ) * r := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((F N).card : ℝ) * r :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le (F N) _))
                hr_pos.le
    have hdiv_r : (S₁.card : ℝ) / ((F N).card : ℝ) ≤ r := hN.le
    calc ((F N).card : ℝ)⁻¹ * ∑ g ∈ F N, dist (x g) (z g)
        = ((F N).card : ℝ)⁻¹ * ((∑ g ∈ S₁, dist (x g) (z g)) + ∑ g ∈ S₂, dist (x g) (z g)) := by
            rw [hsplit]
      _ ≤ ((F N).card : ℝ)⁻¹ * ((S₁.card : ℝ) * M + ((F N).card : ℝ) * r) := by
            gcongr
      _ = ((S₁.card : ℝ) / ((F N).card : ℝ)) * M + r := by
            field_simp [hcard_pos.ne']
      _ ≤ r * M + r := by gcongr
      _ = r * (1 + M) := by ring
  exact hlimsup_le.trans (mul_le_mul_of_nonneg_right hr_lt.le (by positivity))

variable [BoundedSpace X]

/-- Markov-type tail bound for `besicovitchSeqDist`: if `besicovitchSeqDist F x z < δ ^ 2` with
`0 < δ`, then `besicovitchDensityDist F x z ≤ δ`. -/
theorem besicovitchDensityDist_le_of_besicovitchSeqDist_lt {F : ℕ → Finset G}
    (hF : ∀ n, (F n).Nonempty) {x z : G → X} {δ : ℝ} (hδ : 0 < δ)
    (hlt : besicovitchSeqDist F x z < δ ^ 2) :
    besicovitchDensityDist F x z ≤ δ :=
  besicovitchDensityDist_le_of_besicovitchSeqDist_lt_of_diam Metric.diam_nonneg
    (fun u v ↦ Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
      (mem_univ u) (mem_univ v))
    hF hδ hlt

/-- Converse bound for `besicovitchSeqDist` from `besicovitchDensityDist` on a bounded metric
space. -/
theorem besicovitchSeqDist_le_of_besicovitchDensityDist_lt
    {F : ℕ → Finset G} (hF : ∀ n, (F n).Nonempty) {x z : G → X} {δ : ℝ}
    (hlt : besicovitchDensityDist F x z < δ) :
    besicovitchSeqDist F x z ≤ δ * (1 + Metric.diam (Set.univ : Set X)) :=
  besicovitchSeqDist_le_of_besicovitchDensityDist_lt_of_diam Metric.diam_nonneg
    (fun u v ↦ Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
      (mem_univ u) (mem_univ v))
    hF hlt

/-- **Theorem 2.3 (`\label{lem:db-prim}`)**: On `G → X` (for a bounded metric space `X`),
`besicovitchSeqDist` and `besicovitchDensityDist` are uniformly equivalent, with modulus of
uniform equivalence independent of the sequence `F`. -/
theorem uniformEquiv_besicovitchSeqDist_besicovitchDensityDist :
    (∀ ε > 0, ∃ δ > 0, ∀ (F : ℕ → Finset G) (_ : ∀ n, (F n).Nonempty) (x z : G → X),
      besicovitchSeqDist F x z < δ → besicovitchDensityDist F x z < ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ (F : ℕ → Finset G) (_ : ∀ n, (F n).Nonempty) (x z : G → X),
      besicovitchDensityDist F x z < δ → besicovitchSeqDist F x z < ε) := by
  refine ⟨?_, ?_⟩
  · intro ε hε
    refine ⟨(ε / 2) ^ 2, by positivity, fun F hF x z hlt ↦ ?_⟩
    exact (besicovitchDensityDist_le_of_besicovitchSeqDist_lt hF (half_pos hε) hlt).trans_lt
      (half_lt_self hε)
  · intro ε hε
    let C : ℝ := 1 + Metric.diam (Set.univ : Set X)
    have hC_pos : 0 < C := by
      have : 0 ≤ Metric.diam (Set.univ : Set X) := Metric.diam_nonneg
      linarith
    refine ⟨ε / (2 * C), by positivity, fun F hF x z hlt ↦ ?_⟩
    have hbound := besicovitchSeqDist_le_of_besicovitchDensityDist_lt hF hlt
    calc besicovitchSeqDist F x z
        ≤ (ε / (2 * C)) * C := hbound
      _ = ε / 2 := by field_simp [hC_pos.ne']
      _ < ε := half_lt_self hε

/-- Orbit specialization of Theorem 2.3 (`\label{lem:db-prim}`) on a bounded `G`-metric space
`X`. -/
theorem uniformEquiv_besicovitchDist_besicovitchDensityDist [SMul G X] :
    (∀ ε > 0, ∃ δ > 0, ∀ (F : ℕ → Finset G) (_ : ∀ n, (F n).Nonempty) (x z : X),
      besicovitchDist F x z < δ →
        besicovitchDensityDist F (fun g ↦ g • x) (fun g ↦ g • z) < ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ (F : ℕ → Finset G) (_ : ∀ n, (F n).Nonempty) (x z : X),
      besicovitchDensityDist F (fun g ↦ g • x) (fun g ↦ g • z) < δ →
        besicovitchDist F x z < ε) := by
  obtain ⟨h1, h2⟩ := uniformEquiv_besicovitchSeqDist_besicovitchDensityDist (G := G) (X := X)
  exact ⟨fun ε hε ↦ let ⟨δ, hδ, H⟩ := h1 ε hε; ⟨δ, hδ, fun F hF x z h ↦ H F hF _ _ h⟩,
    fun ε hε ↦ let ⟨δ, hδ, H⟩ := h2 ε hε; ⟨δ, hδ, fun F hF x z h ↦ H F hF _ _ h⟩⟩

end UniformEquivDbPrim

/-! ### 2. Uniform continuity of `x ↦ ω̂_F(x)` in Hausdorff–Prokhorov distance (Theorem 2.4) -/

section HausdorffContinuity

variable {G X : Type*} [Group G] [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X]

omit [CompactSpace X] in
/-- Finite-step Lévy–Prokhorov bound between empirical measures: if fewer than an `η`-fraction of
`g ∈ F n` satisfy `η ≤ dist (g • x) (g • x')`, then the Lévy–Prokhorov distance between
`empiricalMeasure G X F n x` and `empiricalMeasure G X F n x'` is at most `η`. -/
theorem levyProkhorovDist_empiricalMeasure_le {F : ℕ → Finset G} {n : ℕ} (hF : (F n).Nonempty)
    {x x' : X} {η : ℝ} (hη : 0 < η)
    (hfrac : (((F n).filter fun g ↦ η ≤ dist (g • x) (g • x')).card : ℝ) / ((F n).card : ℝ) < η) :
    levyProkhorovDist (empiricalMeasure G X F n x : Measure X)
      (empiricalMeasure G X F n x' : Measure X) ≤ η := by
  classical
  apply levyProkhorovDist_le_of_forall_le _ _ hη.le
  intro ε B hε hB
  let Bad := (F n).filter fun g ↦ η ≤ dist (g • x) (g • x')
  have hcard_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hF)
  have heval : ∀ (y : X) (S : Set X), MeasurableSet S →
      (empiricalMeasure G X F n y : Measure X) S =
        ENNReal.ofReal ((((F n).filter fun g ↦ g • y ∈ S).card : ℝ) / ((F n).card : ℝ)) := by
    intro y S hS
    rw [toMeasure_empiricalMeasure_of_nonempty hF, smul_apply, smul_eq_mul]
    have hsum_dirac : (∑ f ∈ F n, Measure.dirac (f • y)) S =
        (((F n).filter fun g ↦ g • y ∈ S).card : ℝ≥0∞) := by
      induction F n using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, add_apply, ih, Finset.filter_insert]
          by_cases haS : a • y ∈ S
          · have hnot : a ∉ s.filter (fun g ↦ g • y ∈ S) :=
              fun h ↦ ha (Finset.mem_filter.mp h).1
            simp [Measure.dirac_apply' _ hS, haS, Finset.card_insert_of_notMem hnot, add_comm]
          · simp [Measure.dirac_apply' _ hS, haS]
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hcard_pos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, hsum_dirac]
  rw [heval x B hB, heval x' (thickening ε B) isOpen_thickening.measurableSet,
    ← ENNReal.ofReal_add (by positivity) (hη.trans hε).le]
  apply ENNReal.ofReal_le_ofReal
  have hsub : (F n).filter (fun g ↦ g • x ∈ B) ⊆
      (F n).filter (fun g ↦ g • x' ∈ thickening ε B) ∪ Bad := by
    intro g hg
    obtain ⟨hgF, hgB⟩ := Finset.mem_filter.mp hg
    by_cases hbad : η ≤ dist (g • x) (g • x')
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hgF, hbad⟩)
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hgF, ?_⟩)
      rw [mem_thickening_iff]
      refine ⟨g • x, hgB, ?_⟩
      rw [dist_comm]
      exact (lt_of_not_ge hbad).trans hε
  have hcard_le : (((F n).filter fun g ↦ g • x ∈ B).card : ℝ) ≤
      (((F n).filter fun g ↦ g • x' ∈ thickening ε B).card : ℝ) + (Bad.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc (((F n).filter fun g ↦ g • x ∈ B).card : ℝ) / ((F n).card : ℝ)
      ≤ (((F n).filter fun g ↦ g • x' ∈ thickening ε B).card : ℝ) / ((F n).card : ℝ) +
          (Bad.card : ℝ) / ((F n).card : ℝ) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right hcard_le hcard_pos.le
    _ ≤ (((F n).filter fun g ↦ g • x' ∈ thickening ε B).card : ℝ) / ((F n).card : ℝ) + ε := by
          gcongr
          exact (hfrac.trans hε).le

/-- **Theorem 2.4 (`\label{HD}`)**: For every `ε > 0`, there exists `δ > 0` (independent of `F`)
such that whenever `besicovitchDist F x x' < δ`, the Hausdorff distance induced by the
Lévy–Prokhorov metric between `omegaHat G X F x` and `omegaHat G X F x'` is `< ε`. -/
theorem hausdorffDist_omegaHat_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (F : ℕ → Finset G) (_ : ∀ n, (F n).Nonempty) (x x' : X),
      besicovitchDist F x x' < δ →
      Metric.hausdorffDist
        (LevyProkhorov.ofMeasure '' omegaHat G X F x)
        (LevyProkhorov.ofMeasure '' omegaHat G X F x') < ε := by
  classical
  let η : ℝ := ε / 2
  have hη : 0 < η := half_pos hε
  refine ⟨η ^ 2, by positivity, fun F hF x x' hlt ↦ ?_⟩
  have hdens : besicovitchDensityDist F (fun g ↦ g • x) (fun g ↦ g • x') ≤ η :=
    besicovitchDensityDist_le_of_besicovitchSeqDist_lt hF hη hlt
  have hhalf_asym : ∀ y y' : X,
      besicovitchDensityDist F (fun g ↦ g • y) (fun g ↦ g • y') ≤ η →
      ∀ μ ∈ LevyProkhorov.ofMeasure '' omegaHat G X F y,
        ∃ ν ∈ LevyProkhorov.ofMeasure '' omegaHat G X F y', dist μ ν ≤ η := by
    intro y y' hy μ hμ
    rcases hμ with ⟨μ₀, ⟨φ, hφ_mono, hφ_lim⟩, rfl⟩
    obtain ⟨ν₀, _, ψ, hψ_mono, hψ_lim⟩ :=
      isCompact_univ.tendsto_subseq
        (x := fun k ↦ empiricalMeasure G X F (φ k) y') (fun _ ↦ trivial)
    refine ⟨LevyProkhorov.ofMeasure ν₀, ⟨ν₀, ⟨φ ∘ ψ, hφ_mono.comp hψ_mono, hψ_lim⟩, rfl⟩, ?_⟩
    have hlim₁ : Tendsto
        (fun k ↦ LevyProkhorov.ofMeasure (empiricalMeasure G X F (φ (ψ k)) y))
        atTop (𝓝 (LevyProkhorov.ofMeasure μ₀)) :=
      LevyProkhorov.continuous_ofMeasure_probabilityMeasure.continuousAt.tendsto.comp
        (hφ_lim.comp hψ_mono.tendsto_atTop)
    have hlim₂ : Tendsto
        (fun k ↦ LevyProkhorov.ofMeasure (empiricalMeasure G X F (φ (ψ k)) y'))
        atTop (𝓝 (LevyProkhorov.ofMeasure ν₀)) :=
      LevyProkhorov.continuous_ofMeasure_probabilityMeasure.continuousAt.tendsto.comp hψ_lim
    refine le_of_forall_pos_le_add fun r hr ↦ ?_
    have hdens_lt : besicovitchDensityDist F (fun g ↦ g • y) (fun g ↦ g • y') < η + r :=
      lt_of_le_of_lt hy (lt_add_of_pos_right η hr)
    have hnonempty :
        {s : ℝ | 0 < s ∧ upperAsympDensityF F {g : G | s ≤ dist (g • y) (g • y')} < s}.Nonempty :=
      ⟨2, two_pos, (upperAsympDensityF_le_one F _).trans_lt one_lt_two⟩
    have hbdd_below :
        BddBelow {s : ℝ | 0 < s ∧ upperAsympDensityF F {g : G | s ≤ dist (g • y) (g • y')} < s} :=
      ⟨0, fun _ ht ↦ ht.1.le⟩
    obtain ⟨s, ⟨hs_pos, hs_dens⟩, hs_lt⟩ := (csInf_lt_iff hbdd_below hnonempty).mp hdens_lt
    rw [upperAsympDensityF_eq_limsup_filter] at hs_dens
    have hfreq_s : ∀ᶠ N in atTop,
        (((F N).filter fun g ↦ s ≤ dist (g • y) (g • y')).card : ℝ) / ((F N).card : ℝ) < s :=
      eventually_lt_of_limsup_lt hs_dens (filter_card_div_bddAbove F _)
    have hev_dist : ∀ᶠ k in atTop,
        dist (LevyProkhorov.ofMeasure (empiricalMeasure G X F (φ (ψ k)) y))
          (LevyProkhorov.ofMeasure (empiricalMeasure G X F (φ (ψ k)) y')) ≤ η + r := by
      filter_upwards [(hφ_mono.comp hψ_mono).tendsto_atTop.eventually hfreq_s] with k hk
      rw [LevyProkhorov.dist_probabilityMeasure_def]
      exact (levyProkhorovDist_empiricalMeasure_le (hF _) hs_pos hk).trans hs_lt.le
    exact le_of_tendsto (hlim₁.dist hlim₂) hev_dist
  have hdens' : besicovitchDensityDist F (fun g ↦ g • x') (fun g ↦ g • x) ≤ η := by
    have heq : besicovitchDensityDist F (fun g ↦ g • x') (fun g ↦ g • x) =
        besicovitchDensityDist F (fun g ↦ g • x) (fun g ↦ g • x') := by
      simp only [besicovitchDensityDist_def, dist_comm]
    rwa [heq]
  have hhd_le : Metric.hausdorffDist
      (LevyProkhorov.ofMeasure '' omegaHat G X F x)
      (LevyProkhorov.ofMeasure '' omegaHat G X F x') ≤ η := by
    refine Metric.hausdorffDist_le_of_mem_dist hη.le
      (fun μ hμ ↦ hhalf_asym x x' hdens μ hμ) fun ν hν ↦ ?_
    obtain ⟨μ, hμ, hdist⟩ := hhalf_asym x' x hdens' ν hν
    exact ⟨μ, hμ, dist_comm ν μ ▸ hdist⟩
  exact hhd_le.trans_lt (half_lt_self hε)

end HausdorffContinuity

/-! ### 3. Uniform equivalence of `D_{B,F}` and `d̄_F` on symbolic shifts `A^G` (Theorem 2.5) -/

section SymbolicShiftEquiv

private lemma exists_dist_lt_of_open_diag {Y : Type*} [MetricSpace Y]
    (hcomp : IsCompact (Set.univ : Set Y))
    {U : Set (Y × Y)} (hU : IsOpen U) (hdiag : ∀ y : Y, (y, y) ∈ U) :
    ∃ r > 0, ∀ y₁ y₂ : Y, dist y₁ y₂ < r → (y₁, y₂) ∈ U := by
  have hdiag_comp : IsCompact (Set.diagonal Y) := by
    have heq : Set.diagonal Y = (Set.univ ×ˢ Set.univ) ∩ Set.diagonal Y := by ext; simp
    rw [heq]
    exact (hcomp.prod hcomp).inter_right isClosed_diagonal
  obtain ⟨r, hr_pos, hr_sub⟩ := hdiag_comp.exists_thickening_subset_open hU <| by
    rintro ⟨y₁, y₂⟩ (rfl : y₁ = y₂)
    exact hdiag y₁
  refine ⟨r, hr_pos, fun y₁ y₂ hdist ↦ hr_sub ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨(y₁, y₁), rfl, ?_⟩
  simpa [Prod.dist_eq] using dist_comm y₁ y₂ ▸ hdist

private lemma diam_univ_nonneg_and_le {Y : Type*} [MetricSpace Y]
    (hcomp : IsCompact (Set.univ : Set Y)) :
    0 ≤ Metric.diam (Set.univ : Set Y) ∧ ∀ u v : Y, dist u v ≤ Metric.diam (Set.univ : Set Y) :=
  ⟨Metric.diam_nonneg,
    fun u v ↦ Metric.dist_le_diam_of_mem hcomp.isBounded (mem_univ u) (mem_univ v)⟩

private lemma continuous_dist_prod {Y : Type*} [MetricSpace Y] :
    Continuous (fun p : Y × Y ↦ dist p.1 p.2) :=
  continuous_fst.dist continuous_snd

private lemma exists_finset_eq_of_open_diag {G A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {V : Set ((G → A) × (G → A))} (hV : IsOpen V)
    (hdiag : ∀ u : G → A, (u, u) ∈ V) :
    ∃ K : Finset G, ∀ u v : G → A, (∀ h ∈ K, u h = v h) → (u, v) ∈ V := by
  classical
  have htube : ∀ u : G → A, ∃ Ku : Finset G, ∀ u' v' : G → A,
      (∀ h ∈ Ku, u' h = u h) → (∀ h ∈ Ku, v' h = u h) → (u', v') ∈ V := by
    intro u
    rw [isOpen_prod_iff] at hV
    obtain ⟨W₁, W₂, hW₁, hW₂, hu₁, hu₂, hsub⟩ := hV u u (hdiag u)
    obtain ⟨K₁, t₁, ht₁, hK₁⟩ := isOpen_pi_iff.mp hW₁ u hu₁
    obtain ⟨K₂, t₂, ht₂, hK₂⟩ := isOpen_pi_iff.mp hW₂ u hu₂
    refine ⟨K₁ ∪ K₂, fun u' v' hu' hv' ↦ hsub ⟨hK₁ ?_, hK₂ ?_⟩⟩
    · intro h hh
      dsimp only
      rw [hu' h (Finset.mem_union_left _ hh)]
      exact (ht₁ h hh).2
    · intro h hh
      dsimp only
      rw [hv' h (Finset.mem_union_right _ hh)]
      exact (ht₂ h hh).2
  choose Ku hKu using htube
  let Cover : (G → A) → Set (G → A) := fun u ↦ {u' | ∀ h ∈ Ku u, u' h = u h}
  have hCover_open : ∀ u : G → A, IsOpen (Cover u) := fun u ↦ by
    rw [isOpen_pi_iff]
    intro w hw
    exact ⟨Ku u, fun h ↦ {a | a = u h}, fun h hh ↦ ⟨isOpen_discrete _, hw h hh⟩,
      fun v hv h hh ↦ hv h hh⟩
  have hCover_sub : Set.univ ⊆ ⋃ u : G → A, Cover u := fun u _ ↦
    Set.mem_iUnion.mpr ⟨u, fun _ _ ↦ rfl⟩
  obtain ⟨T, hT⟩ := (isCompact_univ (X := G → A)).elim_finite_subcover Cover hCover_open hCover_sub
  refine ⟨T.biUnion Ku, fun u v huv ↦ ?_⟩
  obtain ⟨w, hwT, huw⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ u))
  refine hKu w u v huw fun h hh ↦ ?_
  exact (huv h (Finset.mem_biUnion.mpr ⟨w, hwT, hh⟩)).symm.trans (huw h hh)

/-- Right-regular shift action `(g • x) h = x (h * g)` on `G → A`, which is a left `MulAction`
compatible with left Følner sequences. -/
@[instance_reducible]
def shiftMulAction (G A : Type*) [Monoid G] : MulAction G (G → A) where
  smul g x := fun h ↦ x (h * g)
  one_smul x := funext fun h ↦ by
    change x (h * 1) = x h
    rw [mul_one]
  mul_smul g₁ g₂ x := funext fun h ↦ by
    change x (h * (g₁ * g₂)) = x (h * g₁ * g₂)
    rw [mul_assoc]

/-- **Theorem 2.5 (`\label{unequ}`)**: For a finite discrete alphabet `A`, any admissible metric
`m : MetricSpace (G → A)` generating the product topology yields a Besicovitch pseudometric
(under `shiftMulAction`) uniformly equivalent to `dbarSeqDist`, with modulus of uniform
equivalence independent of the left Følner sequence `F`. -/
theorem uniformEquiv_besicovitchDist_dbarSeqDist {G A : Type*} [Group G] [DecidableEq G]
    [Finite A] [TopologicalSpace A] [DiscreteTopology A] (m : MetricSpace (G → A))
    (hmet : m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace) :
    (∀ ε > 0, ∃ δ > 0, ∀ (F : ℕ → Finset G) (_ : IsLeftFolnerSeq F) (x z : G → A),
      @besicovitchDist G (G → A) m.toPseudoMetricSpace (shiftMulAction G A).toSMul F x z < δ →
        dbarSeqDist F x z < ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ (F : ℕ → Finset G) (_ : IsLeftFolnerSeq F) (x z : G → A),
      dbarSeqDist F x z < δ →
        @besicovitchDist G (G → A) m.toPseudoMetricSpace
          (shiftMulAction G A).toSMul F x z < ε) := by
  classical
  have hcomp_m : @IsCompact (G → A) m.toUniformSpace.toTopologicalSpace Set.univ := by
    rw [hmet]
    exact isCompact_univ
  let dM : (G → A) → (G → A) → ℝ := @dist (G → A) m.toPseudoMetricSpace.toDist
  let M : ℝ := @Metric.diam (G → A) m.toPseudoMetricSpace (Set.univ : Set (G → A))
  obtain ⟨hM0, hM_le⟩ := @diam_univ_nonneg_and_le (G → A) m hcomp_m
  have hcont_dM : Continuous (fun p : (G → A) × (G → A) ↦ dM p.1 p.2) := by
    have hcont_m := @continuous_dist_prod (G → A) m
    have heq_prod : (@instTopologicalSpaceProd _ _
        m.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace) =
        (@instTopologicalSpaceProd _ _ Pi.topologicalSpace Pi.topologicalSpace) := by
      rw [hmet]
    rwa [heq_prod] at hcont_m
  refine ⟨?_, ?_⟩
  · intro ε hε
    let U : Set ((G → A) × (G → A)) := {p | p.1 (1 : G) = p.2 (1 : G)}
    have hU_open_pi : IsOpen U := by
      rw [isOpen_prod_iff]
      rintro u v huv
      refine ⟨{u' | u' (1 : G) = u (1 : G)}, {v' | v' (1 : G) = u (1 : G)}, ?_, ?_,
        rfl, huv.symm, fun p ⟨hp1, hp2⟩ ↦ hp1.trans hp2.symm⟩
      · rw [isOpen_pi_iff]
        intro w hw
        exact ⟨{(1 : G)}, fun _ ↦ {a | a = u (1 : G)},
          fun g hg ↦ ⟨isOpen_discrete _, by rw [Finset.mem_singleton.mp hg]; exact hw⟩,
          fun w' hw' ↦ hw' (1 : G) (Finset.mem_singleton_self _)⟩
      · rw [isOpen_pi_iff]
        intro w hw
        exact ⟨{(1 : G)}, fun _ ↦ {a | a = u (1 : G)},
          fun g hg ↦ ⟨isOpen_discrete _, by rw [Finset.mem_singleton.mp hg]; exact hw⟩,
          fun w' hw' ↦ hw' (1 : G) (Finset.mem_singleton_self _)⟩
    have hU_open_m : @IsOpen ((G → A) × (G → A))
        (@instTopologicalSpaceProd _ _
          m.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace) U := by
      have heq_prod : (@instTopologicalSpaceProd _ _
          m.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace) =
          (@instTopologicalSpaceProd _ _ Pi.topologicalSpace Pi.topologicalSpace) := by
        rw [hmet]
      rw [heq_prod]
      exact hU_open_pi
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      @exists_dist_lt_of_open_diag (G → A) m hcomp_m U hU_open_m fun _ ↦ rfl
    let η₀ : ℝ := min (r / 2) (ε / 2)
    have hη₀_pos : 0 < η₀ := lt_min (half_pos hr_pos) (half_pos hε)
    refine ⟨η₀ ^ 2, by positivity, fun F hF x z hlt ↦ ?_⟩
    have hdens := besicovitchDensityDist_le_of_besicovitchSeqDist_lt_of_diam
      (X := G → A) hM0 hM_le hF.1 hη₀_pos hlt
    have hdens_lt : @besicovitchDensityDist G (G → A) m.toPseudoMetricSpace F
        (fun g ↦ (shiftMulAction G A).smul g x) (fun g ↦ (shiftMulAction G A).smul g z) <
        min r ε := by
      refine hdens.trans_lt ?_
      rw [lt_min_iff]
      exact ⟨(min_le_left _ _).trans_lt (half_lt_self hr_pos),
        (min_le_right _ _).trans_lt (half_lt_self hε)⟩
    have hnonempty_s : {s : ℝ | 0 < s ∧ upperAsympDensityF F
        {g : G | s ≤ dM ((shiftMulAction G A).smul g x)
          ((shiftMulAction G A).smul g z)} < s}.Nonempty :=
      ⟨2, two_pos, (upperAsympDensityF_le_one F _).trans_lt one_lt_two⟩
    have hbdd_s : BddBelow {s : ℝ | 0 < s ∧ upperAsympDensityF F
        {g : G | s ≤ dM ((shiftMulAction G A).smul g x)
          ((shiftMulAction G A).smul g z)} < s} :=
      ⟨0, fun _ hs ↦ hs.1.le⟩
    obtain ⟨s, ⟨_, hs_dens⟩, hs_lt⟩ := (csInf_lt_iff hbdd_s hnonempty_s).mp hdens_lt
    have hs_lt_r : s < r := hs_lt.trans_le (min_le_left _ _)
    have hs_lt_ε : s < ε := hs_lt.trans_le (min_le_right _ _)
    have hsub_set : {g : G | x g ≠ z g} ⊆
        {g : G | s ≤ dM ((shiftMulAction G A).smul g x) ((shiftMulAction G A).smul g z)} := by
      intro g hg
      by_contra hlt_dist
      have hd_lt_r : dM ((shiftMulAction G A).smul g x) ((shiftMulAction G A).smul g z) < r :=
        (lt_of_not_ge hlt_dist).trans hs_lt_r
      have heq1 : ((shiftMulAction G A).smul g x) (1 : G) =
          ((shiftMulAction G A).smul g z) (1 : G) :=
        hr_sub ((shiftMulAction G A).smul g x) ((shiftMulAction G A).smul g z) hd_lt_r
      have heq2 : x (1 * g) = z (1 * g) := heq1
      simp only [one_mul] at heq2
      exact hg heq2
    calc dbarSeqDist F x z
        = upperAsympDensityF F {g : G | x g ≠ z g} := rfl
      _ ≤ upperAsympDensityF F
            {g : G | s ≤ dM ((shiftMulAction G A).smul g x) ((shiftMulAction G A).smul g z)} :=
          upperAsympDensityF_mono F hsub_set
      _ < s := hs_dens
      _ < ε := hs_lt_ε
  · intro ε hε
    let C : ℝ := 1 + M
    have hC_pos : 0 < C := by linarith
    let V : Set ((G → A) × (G → A)) := {p | dM p.1 p.2 < ε / (2 * C)}
    have hV_open : IsOpen V := isOpen_lt hcont_dM continuous_const
    obtain ⟨K, hK⟩ := exists_finset_eq_of_open_diag hV_open fun u ↦ by
      change dM u u < ε / (2 * C)
      have hself : dM u u = 0 := @dist_self (G → A) m.toPseudoMetricSpace u
      rw [hself]
      positivity
    let kCard : ℝ := max 1 (K.card : ℝ)
    have hkCard_pos : 0 < kCard := by positivity
    let δ : ℝ := ε / (2 * C * kCard)
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, fun F hF x z hlt ↦ ?_⟩
    have hdens_lt : upperAsympDensityF F
        {g : G | ε / (2 * C) ≤
          dM ((shiftMulAction G A).smul g x) ((shiftMulAction G A).smul g z)} <
        ε / (2 * C) := by
      have hsub_bad : {g : G | ε / (2 * C) ≤ dM ((shiftMulAction G A).smul g x)
          ((shiftMulAction G A).smul g z)} ⊆ ⋃ h ∈ K, {g : G | x (h * g) ≠ z (h * g)} := by
        intro g hg
        simp only [mem_ofPred_eq] at hg
        by_contra hnot
        simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hnot
        have hd : dM ((shiftMulAction G A).smul g x) ((shiftMulAction G A).smul g z) <
            ε / (2 * C) :=
          hK ((shiftMulAction G A).smul g x) ((shiftMulAction G A).smul g z) hnot
        exact not_lt_of_ge hg hd
      have hshift_dens : ∀ h : G,
          upperAsympDensityF F {g : G | x (h * g) ≠ z (h * g)} ≤ dbarSeqDist F x z := by
        intro h
        rw [upperAsympDensityF_eq_limsup_filter, dbarSeqDist_def,
          upperAsympDensityF_eq_limsup_filter]
        have hb_symm : IsBoundedUnder (· ≤ ·) atTop
            (fun N ↦ ((symmDiff (h • F N) (F N)).card : ℝ) / ((F N).card : ℝ)) := by
          refine ⟨2, eventually_map.mpr (Eventually.of_forall fun N ↦ ?_)⟩
          have hpos : (0 : ℝ) < (F N).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hF.1 N))
          have hcard2 : (symmDiff (h • F N) (F N)).card ≤ 2 * (F N).card := by
            calc (symmDiff (h • F N) (F N)).card
                ≤ ((h • F N) ∪ F N).card := Finset.card_le_card Finset.symmDiff_subset_union
              _ ≤ (h • F N).card + (F N).card := Finset.card_union_le _ _
              _ ≤ (F N).card + (F N).card := add_le_add Finset.card_image_le le_rfl
              _ = 2 * (F N).card := by ring
          exact (div_le_iff₀ hpos).mpr (by exact_mod_cast hcard2)
        have hb_sum : IsBoundedUnder (· ≤ ·) atTop (fun N ↦
            (((F N).filter fun u ↦ x u ≠ z u).card : ℝ) / ((F N).card : ℝ) +
              ((symmDiff (h • F N) (F N)).card : ℝ) / ((F N).card : ℝ)) := by
          obtain ⟨C₁, hC₁⟩ := filter_card_div_bddAbove F (fun u ↦ x u ≠ z u)
          obtain ⟨C₂, hC₂⟩ := hb_symm
          refine ⟨C₁ + C₂, eventually_map.mpr ?_⟩
          filter_upwards [eventually_map.mp hC₁, eventually_map.mp hC₂] with N h1 h2
          exact add_le_add h1 h2
        have hle1 : limsup (fun N ↦ (((F N).filter fun g ↦ x (h * g) ≠ z (h * g)).card : ℝ) /
            ((F N).card : ℝ)) atTop ≤
            limsup (fun N ↦ (((F N).filter fun u ↦ x u ≠ z u).card : ℝ) / ((F N).card : ℝ) +
              ((symmDiff (h • F N) (F N)).card : ℝ) / ((F N).card : ℝ)) atTop := by
          refine limsup_le_limsup ?_ (filter_card_div_cobounded F _) hb_sum
          filter_upwards with N
          have hcard_pos : (0 : ℝ) < (F N).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hF.1 N))
          have himg_sub : ((F N).filter fun g ↦ x (h * g) ≠ z (h * g)).image (fun g ↦ h * g) ⊆
              ((F N).filter fun u ↦ x u ≠ z u) ∪ symmDiff (h • F N) (F N) := by
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨g, hg, rfl⟩
            obtain ⟨hgF, hg_ne⟩ := Finset.mem_filter.mp hg
            by_cases hmem : h * g ∈ F N
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, hg_ne⟩)
            · refine Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨?_, hmem⟩))
              exact Finset.mem_image.mpr ⟨g, hgF, rfl⟩
          have hcard_img :
              (((F N).filter fun g ↦ x (h * g) ≠ z (h * g)).card : ℝ) ≤
              (((F N).filter fun u ↦ x u ≠ z u).card : ℝ) +
                ((symmDiff (h • F N) (F N)).card : ℝ) := by
            have hinj : (((F N).filter fun g ↦ x (h * g) ≠ z (h * g)).image (fun g ↦ h * g)).card =
                ((F N).filter fun g ↦ x (h * g) ≠ z (h * g)).card :=
              Finset.card_image_of_injective _ (fun _ _ hab ↦ mul_left_cancel hab)
            rw [← hinj]
            exact_mod_cast (Finset.card_le_card himg_sub).trans (Finset.card_union_le _ _)
          rw [← add_div]
          exact div_le_div_of_nonneg_right hcard_img hcard_pos.le
        calc limsup (fun N ↦ (((F N).filter fun g ↦ x (h * g) ≠ z (h * g)).card : ℝ) /
              ((F N).card : ℝ)) atTop
            ≤ limsup (fun N ↦ (((F N).filter fun u ↦ x u ≠ z u).card : ℝ) / ((F N).card : ℝ) +
                ((symmDiff (h • F N) (F N)).card : ℝ) / ((F N).card : ℝ)) atTop := hle1
          _ ≤ limsup (fun N ↦ (((F N).filter fun u ↦ x u ≠ z u).card : ℝ) /
                ((F N).card : ℝ)) atTop +
              limsup (fun N ↦ ((symmDiff (h • F N) (F N)).card : ℝ) /
                ((F N).card : ℝ)) atTop :=
              limsup_add_le
                ⟨0, eventually_map.mpr (Eventually.of_forall (filter_card_div_nonneg F _))⟩
                (filter_card_div_bddAbove F _)
                (isCoboundedUnder_le_of_le
                  (f := fun N ↦ ((symmDiff (h • F N) (F N)).card : ℝ) / ((F N).card : ℝ))
                  atTop fun _ ↦ by positivity)
                hb_symm
          _ = limsup (fun N ↦ (((F N).filter fun u ↦ x u ≠ z u).card : ℝ) /
                ((F N).card : ℝ)) atTop := by
              rw [(hF.2 h).limsup_eq, add_zero]
      calc upperAsympDensityF F
            {g : G | ε / (2 * C) ≤ dM ((shiftMulAction G A).smul g x)
              ((shiftMulAction G A).smul g z)}
          ≤ upperAsympDensityF F (⋃ h ∈ K, {g : G | x (h * g) ≠ z (h * g)}) :=
            upperAsympDensityF_mono F hsub_bad
        _ ≤ ∑ h ∈ K, upperAsympDensityF F {g : G | x (h * g) ≠ z (h * g)} :=
            upperAsympDensityF_biUnion_le F K _
        _ ≤ ∑ _h ∈ K, dbarSeqDist F x z := Finset.sum_le_sum fun h _ ↦ hshift_dens h
        _ = (K.card : ℝ) * dbarSeqDist F x z := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ kCard * dbarSeqDist F x z :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (upperAsympDensityF_nonneg _ _)
        _ < kCard * δ := mul_lt_mul_of_pos_left hlt hkCard_pos
        _ = ε / (2 * C) := by dsimp [δ]; field_simp [hkCard_pos.ne', hC_pos.ne']
    have hbdd_below : BddBelow {r : ℝ | 0 < r ∧
        upperAsympDensityF F {g : G | r ≤ dM ((shiftMulAction G A).smul g x)
          ((shiftMulAction G A).smul g z)} < r} :=
      ⟨0, fun _ hr ↦ hr.1.le⟩
    have hdens_le :
        @besicovitchDensityDist G (G → A) m.toPseudoMetricSpace F
          (fun g ↦ (shiftMulAction G A).smul g x) (fun g ↦ (shiftMulAction G A).smul g z) ≤
        ε / (2 * C) :=
      csInf_le hbdd_below ⟨by positivity, hdens_lt⟩
    have hdens_lt' :
        @besicovitchDensityDist G (G → A) m.toPseudoMetricSpace F
          (fun g ↦ (shiftMulAction G A).smul g x) (fun g ↦ (shiftMulAction G A).smul g z) <
        2 * ε / (3 * C) :=
      hdens_le.trans_lt (by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith)
    have hseq_bound := besicovitchSeqDist_le_of_besicovitchDensityDist_lt_of_diam
      (X := G → A) hM0 hM_le hF.1 hdens_lt'
    calc @besicovitchDist G (G → A) m.toPseudoMetricSpace (shiftMulAction G A).toSMul F x z
        ≤ (2 * ε / (3 * C)) * C := hseq_bound
      _ = 2 * ε / 3 := by dsimp [C]; field_simp [hC_pos.ne']; exact div_self hC_pos.ne'
      _ < ε := by linarith

end SymbolicShiftEquiv

end Papers.arxiv_2510_26572
