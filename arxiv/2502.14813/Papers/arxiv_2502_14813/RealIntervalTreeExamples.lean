module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Tent, "On universal-homogeneous
   hyperbolic graphs and spaces and their isometry groups", arXiv:2502.14813,
   https://arxiv.org/abs/2502.14813, DOI: https://doi.org/10.1112/blms.70307. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14813.HyperbolicRealTreeExamples
import Mathlib.NumberTheory.Real.Irrational

/-!
# Example 3.17(iii): Universal-Homogeneous Real-Interval $\mathbb{R}$-Tree

Formalizes Example 3.17(iii) (`\label{ex: dense set}` (iii), `hyperbolicUrysohn.tex:510-511`) of
Katrin Tent, *On universal-homogeneous hyperbolic graphs and spaces and their isometry groups*
(`arXiv:2502.14813`):

1. **Construction (`realIntervalHyperbolicLimit`)**: the marked Fraïssé limit of
   `{realRationalIntervalMarkedSpace}` (the real line equipped with `Set.univ` and closed intervals
   with rational endpoints).
2. **Metric $\mathbb{R}$-tree (`isRealTree_realIntervalHyperbolicLimit`)**: proves directly (without
   completion) that `realIntervalHyperbolicLimit hδ` is a geodesic, Gromov $0$-hyperbolic space
   (`Metric.IsRealTree`).
3. **Countably infinite branching vs. linear interior points
   (`IsMetricTripodCenter`, `isMetricTripodCenter_realIntervalHyperbolicLimit_iff`,
   `realIntervalHyperbolicLimit_branching_summary`)**:
   - The distinguished singletons of `realIntervalHyperbolicLimit hδ` form a countably infinite
     dense subset `D` (corresponding to $\mathbb{Q}$ in each embedded copy of $\mathbb{R}$).
   - At every distinguished singleton `{c}`, there are countably infinitely many marked embeddings
     of `realRationalIntervalMarkedSpace` glued orthogonally at `c`, making `c` a metric tripod
     center (`IsMetricTripodCenter`).
   - Conversely, inside every stage of
     `markedDeltaClosureClass δ {realRationalIntervalMarkedSpace}`, distinguished sets have gates
     at distinguished singletons for any outside point, and every metric tripod center is a
     distinguished singleton. Passing to the limit along its cofinal chain yields
     `IsMetricTripodCenter c ↔ ({c} : Set H) ∈ H.distinguished`.
   - Combining these yields `realIntervalHyperbolicLimit_branching_summary`:
     `realIntervalHyperbolicLimit hδ` is an uncountable $\mathbb{R}$-tree whose branching points are
     precisely the countably infinite dense set of distinguished singletons, each of which has
     countably infinitely many orthogonal real-line spokes emanating from it, while irrational
     points along embedded real lines are non-branching interior points.

## Main declarations

- `realIntervalHyperbolicLimit`, `realIntervalHyperbolicLimit_basic_properties`,
  `isGeodesicSpace_realIntervalHyperbolicLimit`, `isRealTree_realIntervalHyperbolicLimit`
- `IsMetricTripodCenter`, `isMetricTripodCenter_def`, `isMetricTripodCenter_iff`,
  `isMetricTripodCenter_realIntervalHyperbolicLimit_iff`,
  `isMetricTripodCenter_realRationalIntervalEmb_iff`,
  `exists_not_isMetricTripodCenter_realIntervalHyperbolicLimit`,
  `realIntervalHyperbolicLimit_branching_summary`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{ex: dense set}` (iii) (`L510-511`).

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2502_14813

/-! ### Construction, Geodesicity, and $\mathbb{R}$-Tree Property -/

section RealIntervalTree

/-- Canonical marked Fraïssé limit $\mathbb{H}_{\mathcal{C}}$ of
`{realRationalIntervalMarkedSpace}` (`\label{ex: dense set}` (iii)). -/
@[expose] noncomputable def realIntervalHyperbolicLimit {δ : ℝ} (hδ : 0 ≤
  δ) : MarkedMetricSpace.{0} :=
  markedHyperbolicLimit (isMarkedDeltaClass_realRationalInterval hδ)

private lemma isGeodesicSpace_subtype_of_isMetricConvex {X : Type*} [PseudoMetricSpace X]
    (hX : TauCeti.IsGeodesicSpace X) {S : Set X} (hS : IsMetricConvex S) :
    TauCeti.IsGeodesicSpace S := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hX.exists_isGeodesicSegment x.1 y.1
  have hmem : ∀ t : ℝ, (t ∈ Set.Icc (0 : ℝ) 1 → γ t ∈ S) := fun t ht ↦ by
    refine (isMetricConvex_iff.mp hS) x.2 y.2 ?_
    rw [isGeodeticTriple_iff, hγ.dist_source_apply ht, hγ.dist_apply_target ht]
    ring
  let γ' : ℝ → S := fun t ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then ⟨γ t, hmem t ht⟩ else x
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨γ', TauCeti.isGeodesicSegment_of_dist_le
    (Subtype.ext (by dsimp only [γ']; rw [dite_eq_left h0_mem]; exact hγ.source))
    (Subtype.ext (by dsimp only [γ']; rw [dite_eq_left h1_mem]; exact hγ.target))
    fun s hs t ht hst ↦ ?_⟩
  dsimp only [γ']
  rw [dite_eq_left hs, dite_eq_left ht]
  change dist (γ s) (γ t) ≤ (t - s) * dist x.1 y.1
  rw [hγ.dist_eq s hs t ht, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]

private lemma isGeodesicSpace_canonicalAmalgam {B₁ B₂ : Type*} [MetricSpace B₁] [MetricSpace B₂]
    {A₁ : Set B₁} {A₂ : Set B₂} (hA₁ : IsGated A₁) (hA₂ : IsGated A₂) (e : A₁ ≃ᵢ A₂)
    (hB₁ : TauCeti.IsGeodesicSpace B₁) (hB₂ : TauCeti.IsGeodesicSpace B₂) :
    TauCeti.IsGeodesicSpace (CanonicalAmalgam hA₁ hA₂ e) := by
  have hcross : ∀ (x : B₁) (y : B₂),
      ∃ γ : ℝ → CanonicalAmalgam hA₁ hA₂ e,
        TauCeti.IsGeodesicSegment γ (CanonicalAmalgam.inl x)
          (CanonicalAmalgam.inr hA₁ hA₂ e y) := by
    intro x y
    let g₁ := gate A₁ hA₁ x
    let g₂ := (e ⟨g₁, gate_mem A₁ hA₁ x⟩).1
    obtain ⟨γ₁, hγ₁⟩ := hB₁.exists_isGeodesicSegment x g₁
    obtain ⟨γ₂, hγ₂⟩ := hB₂.exists_isGeodesicSegment g₂ y
    let d₁ := dist x g₁
    let d₂ := dist g₂ y
    let D := d₁ + d₂
    have hd₁_nn : 0 ≤ d₁ := dist_nonneg
    have hd₂_nn : 0 ≤ d₂ := dist_nonneg
    have hinl_eq_inr : (CanonicalAmalgam.inl g₁ : CanonicalAmalgam hA₁ hA₂ e) =
        CanonicalAmalgam.inr hA₁ hA₂ e g₂ :=
      CanonicalAmalgam.inl_eq_inr hA₁ hA₂ e ⟨g₁, gate_mem A₁ hA₁ x⟩
    have hD_eq : dist (CanonicalAmalgam.inl x : CanonicalAmalgam hA₁ hA₂ e)
        (CanonicalAmalgam.inr hA₁ hA₂ e y) = D :=
      (CanonicalAmalgam.dist_inl_inr hA₁ hA₂ e x y).trans
        (CanonicalAmalgam.crossDist_eq_dist_add_right hA₁ hA₂ e x y)
    rcases eq_or_lt_of_le (add_nonneg hd₁_nn hd₂_nn) with hD0 | hDpos
    · have hd1z : d₁ = 0 := by linarith
      have hd2z : d₂ = 0 := by linarith
      have heq : (CanonicalAmalgam.inl x : CanonicalAmalgam hA₁ hA₂ e) =
          CanonicalAmalgam.inr hA₁ hA₂ e y := by
        rw [eq_of_dist_eq_zero hd1z, hinl_eq_inr, eq_of_dist_eq_zero hd2z]
      rw [heq]
      exact ⟨_, TauCeti.isGeodesicSegment_const _⟩
    · rcases eq_or_lt_of_le hd₁_nn with hd₁0 | hd₁pos
      · rw [eq_of_dist_eq_zero hd₁0.symm, hinl_eq_inr]
        exact ⟨_, hγ₂.comp_isometry (CanonicalAmalgam.isometry_inr hA₁ hA₂ e)⟩
      · rcases eq_or_lt_of_le hd₂_nn with hd₂0 | hd₂pos
        · rw [← eq_of_dist_eq_zero hd₂0.symm, ← hinl_eq_inr]
          exact ⟨_, hγ₁.comp_isometry (CanonicalAmalgam.isometry_inl hA₁ hA₂ e)⟩
        · let α := d₁ / D
          have hα_pos : 0 < α := div_pos hd₁pos hDpos
          have h1α_pos : 0 < 1 - α := by
            rw [sub_pos, div_lt_one hDpos]; linarith
          let γ : ℝ → CanonicalAmalgam hA₁ hA₂ e := fun t ↦
            if t ≤ α then CanonicalAmalgam.inl (γ₁ (t / α))
            else CanonicalAmalgam.inr hA₁ hA₂ e (γ₂ ((t - α) / (1 - α)))
          have h0 : γ 0 = CanonicalAmalgam.inl x := by
            dsimp only [γ]; rw [ite_eq_left hα_pos.le, zero_div, hγ₁.source]
          have h1 : γ 1 = CanonicalAmalgam.inr hA₁ hA₂ e y := by
            dsimp only [γ]
            have hnot : ¬ (1 : ℝ) ≤ α := not_le.mpr (by rw [div_lt_one hDpos]; linarith)
            rw [ite_eq_right hnot, div_self h1α_pos.ne', hγ₂.target]
          refine ⟨γ, TauCeti.isGeodesicSegment_of_dist_le h0 h1 fun s hs t ht hst ↦ ?_⟩
          rw [hD_eq]
          by_cases htα : t ≤ α
          · have hsα : s ≤ α := hst.trans htα
            dsimp only [γ]; rw [ite_eq_left hsα, ite_eq_left htα, CanonicalAmalgam.dist_inl_inl]
            have hs0 : 0 ≤ s / α := div_nonneg hs.1 hα_pos.le
            have hs1 : s / α ≤ 1 := (div_le_one hα_pos).mpr hsα
            have ht0 : 0 ≤ t / α := div_nonneg ht.1 hα_pos.le
            have ht1 : t / α ≤ 1 := (div_le_one hα_pos).mpr htα
            rw [hγ₁.dist_eq (s / α) ⟨hs0, hs1⟩ (t / α) ⟨ht0, ht1⟩, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right hst hα_pos.le))]
            have hmul : (t / α - s / α) * d₁ = (t - s) * D := by
              dsimp only [α]; field_simp [hd₁pos.ne', hDpos.ne']
            exact hmul.le
          · have hαt : α < t := lt_of_not_ge htα
            by_cases hsα : s ≤ α
            · dsimp only [γ]
              rw [ite_eq_left hsα, ite_eq_right htα, CanonicalAmalgam.dist_inl_inr,
                CanonicalAmalgam.crossDist_eq_dist_add_right]
              have hs0 : 0 ≤ s / α := div_nonneg hs.1 hα_pos.le
              have hs1 : s / α ≤ 1 := (div_le_one hα_pos).mpr hsα
              have ht0 : 0 ≤ (t - α) / (1 - α) := div_nonneg (sub_nonneg.mpr hαt.le) h1α_pos.le
              have ht1 : (t - α) / (1 - α) ≤ 1 :=
                (div_le_one h1α_pos).mpr (by linarith [ht.2])
              have hgeo1 : dist x g₁ = dist x (γ₁ (s / α)) + dist (γ₁ (s / α)) g₁ := by
                rw [hγ₁.dist_source_apply ⟨hs0, hs1⟩, hγ₁.dist_apply_target ⟨hs0, hs1⟩]; ring
              have hgate_s : gate A₁ hA₁ (γ₁ (s / α)) = g₁ := by
                refine (isGate_gate A₁ hA₁ _).unique ⟨gate_mem A₁ hA₁ x, fun a ha ↦ ?_⟩
                have hxa := dist_eq_dist_gate_add A₁ hA₁ x ha
                have htri1 := dist_triangle x (γ₁ (s / α)) a
                have htri2 := dist_triangle (γ₁ (s / α)) g₁ a
                linarith
              have hgate_mem_eq : (e ⟨gate A₁ hA₁ (γ₁ (s / α)), gate_mem A₁ hA₁ _⟩).1 = g₂ :=
                congrArg Subtype.val (congrArg e (Subtype.ext hgate_s))
              rw [hgate_mem_eq, hgate_s, hγ₁.dist_apply_target ⟨hs0, hs1⟩,
                hγ₂.dist_source_apply ⟨ht0, ht1⟩]
              have hmul : (1 - s / α) * d₁ + ((t - α) / (1 - α)) * d₂ = (t - s) * D := by
                dsimp only [α, D]; field_simp [hDpos.ne', hd₁pos.ne', hd₂pos.ne', h1α_pos.ne']
                ring
              exact hmul.le
            · have hαs : α < s := lt_of_not_ge hsα
              dsimp only [γ]; rw [ite_eq_right hsα, ite_eq_right htα, CanonicalAmalgam.dist_inr_inr]
              have hs0 : 0 ≤ (s - α) / (1 - α) := div_nonneg (sub_nonneg.mpr hαs.le) h1α_pos.le
              have hs1 : (s - α) / (1 - α) ≤ 1 :=
                (div_le_one h1α_pos).mpr (by linarith [hs.2])
              have ht0 : 0 ≤ (t - α) / (1 - α) := div_nonneg (sub_nonneg.mpr hαt.le) h1α_pos.le
              have ht1 : (t - α) / (1 - α) ≤ 1 :=
                (div_le_one h1α_pos).mpr (by linarith [ht.2])
              have hdiv_le : (s - α) / (1 - α) ≤ (t - α) / (1 - α) :=
                div_le_div_of_nonneg_right (by linarith) h1α_pos.le
              rw [hγ₂.dist_eq ((s - α) / (1 - α)) ⟨hs0, hs1⟩ ((t - α) / (1 - α)) ⟨ht0, ht1⟩,
                abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hdiv_le)]
              have hmul : ((t - α) / (1 - α) - (s - α) / (1 - α)) * d₂ = (t - s) * D := by
                have hden : (1 - α) ≠ 0 := h1α_pos.ne'
                have hd : D ≠ 0 := hDpos.ne'
                calc ((t - α) / (1 - α) - (s - α) / (1 - α)) * d₂
                    = ((t - s) / (1 - α)) * d₂ := by ring
                  _ = (t - s) * (d₂ / (1 - α)) := by ring
                  _ = (t - s) * (d₂ / ((D - d₁) / D)) := by
                      dsimp only [α]; rw [one_sub_div hd]
                  _ = (t - s) * (d₂ / (d₂ / D)) := by dsimp only [D]; ring
                  _ = (t - s) * D := by
                      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hd₂pos.ne']
              exact hmul.le
  refine ⟨fun p₁ p₂ ↦ ?_⟩
  cases p₁ with
  | inl x₁ =>
    cases p₂ with
    | inl x₂ =>
      obtain ⟨γ, hγ⟩ := hB₁.exists_isGeodesicSegment x₁ x₂
      exact ⟨_, hγ.comp_isometry (CanonicalAmalgam.isometry_inl hA₁ hA₂ e)⟩
    | inrRest y₂ =>
      rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₂.2]
      exact hcross x₁ y₂.1
  | inrRest y₁ =>
    rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₁.2]
    cases p₂ with
    | inl x₂ =>
      obtain ⟨γ, hγ⟩ := hcross x₂ y₁.1
      exact ⟨_, hγ.reverse⟩
    | inrRest y₂ =>
      rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₂.2]
      obtain ⟨γ, hγ⟩ := hB₂.exists_isGeodesicSegment y₁.1 y₂.1
      exact ⟨_, hγ.comp_isometry (CanonicalAmalgam.isometry_inr hA₁ hA₂ e)⟩

private lemma realRationalInterval_mem_closure {δ : ℝ} (hδ : 0 ≤ δ) :
    realRationalIntervalMarkedSpace ∈
      markedDeltaClosureClass δ {realRationalIntervalMarkedSpace} :=
  subset_markedDeltaClosureClass (isMarkedDeltaClass_realRationalInterval hδ) rfl

private lemma zero_mem_realRationalInterval_distinguished :
    ({(0 : ℝ)} : Set realRationalIntervalMarkedSpace) ∈
      realRationalIntervalMarkedSpace.distinguished :=
  singleton_mem_realRationalIntervalMarkedSpace_iff.mpr ⟨0, Rat.cast_zero.symm⟩

/-- Fundamental properties of `realIntervalHyperbolicLimit hδ`: it is geodesic and Gromov
$0$-hyperbolic, every distinguished singleton sits at `0` on an embedded copy of
`realRationalIntervalMarkedSpace`, and `realIntervalHyperbolicLimit hδ` is uncountable. -/
theorem realIntervalHyperbolicLimit_basic_properties {δ : ℝ} (hδ : 0 ≤ δ) :
    let H := realIntervalHyperbolicLimit hδ
    TauCeti.IsGeodesicSpace H ∧ IsDeltaHyperbolic H 0 ∧
      (∀ c : H, ({c} : Set H) ∈ H.distinguished →
        ∃ f : MarkedMetricEmb realRationalIntervalMarkedSpace H, f (0 : ℝ) = c) ∧
      ¬ Countable H := by
  let hC₀ := isMarkedDeltaClass_realRationalInterval hδ
  let H := realIntervalHyperbolicLimit hδ
  have hH : IsMarkedFraisseLimit (markedDeltaClosureClass δ {realRationalIntervalMarkedSpace}) H :=
    (exists_markedHyperbolicLimit_of_markedDeltaClass hC₀).1
  obtain ⟨chain, hcm, hmono, hunion, -⟩ := hH.cofinal
  have hgeo_cls : ∀ M ∈ markedDeltaClosureClass δ {realRationalIntervalMarkedSpace},
      TauCeti.IsGeodesicSpace M := fun M hM ↦
    markedDeltaClosureClass_induction (P := fun M ↦ TauCeti.IsGeodesicSpace M) hC₀
      (by rintro _ rfl; exact (inferInstance : TauCeti.IsGeodesicSpace ℝ))
      (fun _ hdc hPM S hS ↦
        isGeodesicSpace_subtype_of_isMetricConvex hPM (hdc S hS).isGated.isMetricConvex)
      (fun _ _ _ _ _ _ _ _ hB₁ hB₂ i₁ i₂ hA₁ hA₂ ↦
        isGeodesicSpace_canonicalAmalgam hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)
          hB₁ hB₂)
      (fun _ _ hPN φ ↦ @TauCeti.IsGeodesicSpace.of_isometryEquiv _ _ _ _ hPN
        φ.symm.toIsometryEquiv)
      hM
  have hhyp0 := (isDeltaHyperbolic_zero_markedHyperbolicLimit hC₀
    (by
      rintro _ rfl
      exact (realRationalIntervalMarkedSpace_isDeltaClosed_and_hyperbolic hδ).1)).2
  refine ⟨⟨fun x y ↦ ?_⟩, hhyp0, fun c hc ↦ ?_, fun hcnt ↦ ?_⟩
  · obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x)
    obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ y)
    let N := max n₁ n₂
    obtain ⟨A, hA, ⟨φ⟩⟩ := hH.age (chain N) (hcm N)
    let x' : H.restrict (chain N) (hcm N) := ⟨x, hmono (le_max_left _ _) hn₁⟩
    let y' : H.restrict (chain N) (hcm N) := ⟨y, hmono (le_max_right _ _) hn₂⟩
    obtain ⟨γ, hγ⟩ := (hgeo_cls A hA).exists_isGeodesicSegment (φ x') (φ y')
    let hincl : H.restrict (chain N) (hcm N) → H := fun z ↦ z.1
    have hinj : Isometry hincl := Isometry.of_dist_eq fun _ _ ↦ rfl
    have hcomp := hγ.comp_isometry (hinj.comp φ.symm.isometry)
    have hx₀ : hincl (φ.symm (φ x')) = x := congrArg hincl (φ.symm_apply_apply x')
    have hy₀ : hincl (φ.symm (φ y')) = y := congrArg hincl (φ.symm_apply_apply y')
    exact ⟨_, { source := hcomp.source.trans hx₀
                target := hcomp.target.trans hy₀
                dist_eq := fun s hs t ht ↦ by
                  have hd := hcomp.dist_eq s hs t ht
                  dsimp only [Function.comp_apply] at hd ⊢
                  rw [hx₀, hy₀] at hd
                  exact hd }⟩
  · obtain ⟨f, hf0, -⟩ := exists_infinite_spokes_markedHyperbolicLimit hC₀
      (realRationalInterval_mem_closure hδ) zero_mem_realRationalInterval_distinguished hc
    exact ⟨f 0, hf0 0⟩
  · obtain ⟨f⟩ := (exists_markedHyperbolicLimit_of_markedDeltaClass hC₀).2.2.2.1
      realRationalIntervalMarkedSpace rfl
    have _ : Countable ℝ := @Function.Injective.countable ℝ H _ f f.injective
    exact Cardinal.not_countable_real (Set.countable_coe_iff.mp inferInstance)

/-- `realIntervalHyperbolicLimit hδ` is a geodesic space. -/
theorem isGeodesicSpace_realIntervalHyperbolicLimit {δ : ℝ} (hδ : 0 ≤ δ) :
    TauCeti.IsGeodesicSpace (realIntervalHyperbolicLimit hδ) :=
  (realIntervalHyperbolicLimit_basic_properties hδ).1

/-- **Example (`\label{ex: dense set}` (iii)), $\mathbb{R}$-tree**:
for every $\delta \ge 0$, `realIntervalHyperbolicLimit hδ` is a canonical metric $\mathbb{R}$-tree
(`Metric.IsRealTree`). -/
theorem isRealTree_realIntervalHyperbolicLimit {δ : ℝ} (hδ : 0 ≤ δ) :
    IsRealTree (realIntervalHyperbolicLimit hδ) := by
  have h := realIntervalHyperbolicLimit_basic_properties hδ
  exact (isRealTree_iff _).mpr ⟨h.1, isGromovHyperbolicWith_iff_isDeltaHyperbolic.mpr h.2.1⟩

end RealIntervalTree

/-! ### Branching Characterization via Metric Tripod Centers -/

section BranchingCharacterization

/-- A point `c` in a metric space `X` is a *metric tripod center* if there exist three points
`x, y, z : X` at positive distance from `c` such that all three pairwise paths pass through `c`
geodetically (`d(u, v) = d(u, c) + d(c, v)`). -/
@[expose] def IsMetricTripodCenter {X : Type*} [PseudoMetricSpace X] (c : X) : Prop :=
  ∃ x y z : X, 0 < dist x c ∧ 0 < dist y c ∧ 0 < dist z c ∧
    dist x y = dist x c + dist c y ∧
    dist y z = dist y c + dist c z ∧
    dist x z = dist x c + dist c z

lemma isMetricTripodCenter_def {X : Type*} [PseudoMetricSpace X] (c : X) :
    IsMetricTripodCenter c =
      (∃ x y z : X, 0 < dist x c ∧ 0 < dist y c ∧ 0 < dist z c ∧
        dist x y = dist x c + dist c y ∧
        dist y z = dist y c + dist c z ∧
        dist x z = dist x c + dist c z) := rfl

@[simp, grind =]
lemma isMetricTripodCenter_iff {X : Type*} [PseudoMetricSpace X] {c : X} :
    IsMetricTripodCenter c ↔
      ∃ x y z : X, 0 < dist x c ∧ 0 < dist y c ∧ 0 < dist z c ∧
        dist x y = dist x c + dist c y ∧
        dist y z = dist y c + dist c z ∧
        dist x z = dist x c + dist c z := Iff.rfl

private lemma isMetricTripodCenter_of_isometry {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) {c : X}
    (hc : IsMetricTripodCenter c) : IsMetricTripodCenter (f c) := by
  obtain ⟨x, y, z, h1, h2, h3, h4, h5, h6⟩ := hc
  refine ⟨f x, f y, f z, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simpa only [hf.dist_eq]

private lemma isMetricTripodCenter_of_isometryEquiv {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (φ : X ≃ᵢ Y) {c : X} :
    IsMetricTripodCenter (φ c) ↔ IsMetricTripodCenter c :=
  ⟨fun h ↦ by
      have h' := isMetricTripodCenter_of_isometry φ.symm.isometry h
      simpa only [φ.symm_apply_apply] using h',
    isMetricTripodCenter_of_isometry φ.isometry⟩

private lemma not_isMetricTripodCenter_real (c : ℝ) : ¬ IsMetricTripodCenter c := by
  rintro ⟨x, y, z, hxc, hyc, hzc, hxy, hyz, hxz⟩
  simp only [Real.dist_eq, abs_pos, sub_ne_zero] at hxc hyc hzc
  have hsame : ∀ u v : ℝ, u < c → v < c → dist u v = dist u c + dist c v → False :=
    fun u v hu hv huv ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_neg (sub_neg.mpr hu), abs_of_pos (sub_pos.mpr hv)] at huv
      rcases le_total u v with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at huv; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at huv; linarith
  have hsame_gt : ∀ u v : ℝ, c < u → c < v → dist u v = dist u c + dist c v → False :=
    fun u v hu hv huv ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_pos (sub_pos.mpr hu), abs_of_neg (sub_neg.mpr hv)] at huv
      rcases le_total u v with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at huv; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at huv; linarith
  rcases lt_or_gt_of_ne hxc with hx | hx <;>
  rcases lt_or_gt_of_ne hyc with hy | hy <;>
  rcases lt_or_gt_of_ne hzc with hz | hz
  · exact hsame x y hx hy hxy
  · exact hsame x y hx hy hxy
  · exact hsame x z hx hz hxz
  · exact hsame_gt y z hy hz hyz
  · exact hsame y z hy hz hyz
  · exact hsame_gt x z hx hz hxz
  · exact hsame_gt x y hx hy hxy
  · exact hsame_gt x y hx hy hxy

private def IntervalBranchInv (M : MarkedMetricSpace.{0}) : Prop :=
  (∀ c : M, IsMetricTripodCenter c → ({c} : Set M) ∈ M.distinguished) ∧
  (∀ S ∈ M.distinguished, ∀ x : M, x ∉ S →
    ∀ g : M, IsGate S x g → ({g} : Set M) ∈ M.distinguished)

private lemma intervalBranchInv_realRationalInterval :
    IntervalBranchInv realRationalIntervalMarkedSpace := by
  refine ⟨fun c hc ↦ False.elim (not_isMetricTripodCenter_real c hc), ?_⟩
  intro S hS x hxS g hg
  let xR : ℝ := x
  rcases (show (S : Set ℝ) = Set.univ ∨ ∃ q r : ℚ, q ≤ r ∧ (S : Set ℝ) = Set.Icc (q : ℝ) (r : ℝ)
      from hS) with hSuniv | ⟨q, r, hqr, hSIcc⟩
  · exact False.elim (hxS (hSuniv.symm ▸ trivial))
  · have hxr : xR < (q : ℝ) ∨ (r : ℝ) < xR := by
      by_contra h; push Not at h; exact hxS (hSIcc.symm ▸ ⟨h.1, h.2⟩)
    rcases hxr with hxq | hrx
    · have hgq : (g : ℝ) = (q : ℝ) := by
        have hq_mem : (q : ℝ) ∈ S := hSIcc.symm ▸ Set.left_mem_Icc.mpr (by exact_mod_cast hqr)
        refine congrArg (fun z : realRationalIntervalMarkedSpace ↦ (z : ℝ))
          (hg.unique ⟨hq_mem, fun a ha ↦ ?_⟩)
        let aR : ℝ := a
        have ha' : (q : ℝ) ≤ aR := (hSIcc ▸ ha).1
        change dist xR aR = dist xR (q : ℝ) + dist (q : ℝ) aR
        rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
          abs_of_neg (sub_neg.mpr (hxq.trans_le ha')),
          abs_of_neg (sub_neg.mpr hxq), abs_of_nonpos (sub_nonpos.mpr ha')]; ring
      change ({(g : ℝ)} : Set realRationalIntervalMarkedSpace) ∈
        realRationalIntervalMarkedSpace.distinguished
      rw [hgq]
      exact singleton_mem_realRationalIntervalMarkedSpace_iff.mpr ⟨q, rfl⟩
    · have hgr : (g : ℝ) = (r : ℝ) := by
        have hr_mem : (r : ℝ) ∈ S := hSIcc.symm ▸ Set.right_mem_Icc.mpr (by exact_mod_cast hqr)
        refine congrArg (fun z : realRationalIntervalMarkedSpace ↦ (z : ℝ))
          (hg.unique ⟨hr_mem, fun a ha ↦ ?_⟩)
        let aR : ℝ := a
        have ha' : aR ≤ (r : ℝ) := (hSIcc ▸ ha).2
        change dist xR aR = dist xR (r : ℝ) + dist (r : ℝ) aR
        rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
          abs_of_pos (sub_pos.mpr (ha'.trans_lt hrx)),
          abs_of_pos (sub_pos.mpr hrx), abs_of_nonneg (sub_nonneg.mpr ha')]; ring
      change ({(g : ℝ)} : Set realRationalIntervalMarkedSpace) ∈
        realRationalIntervalMarkedSpace.distinguished
      rw [hgr]
      exact singleton_mem_realRationalIntervalMarkedSpace_iff.mpr ⟨r, rfl⟩

private lemma intervalBranchInv_restrict {M : MarkedMetricSpace.{0}}
    (hM : IntervalBranchInv M) (S : Set M) (hS : S ∈ M.distinguished) :
    IntervalBranchInv (M.restrict S hS) := by
  have hsing_iff : ∀ c : M.restrict S hS,
      ({c} : Set (M.restrict S hS)) ∈ (M.restrict S hS).distinguished ↔
        ({c.1} : Set M) ∈ M.distinguished := fun c ↦ by
    let cS : S := c
    change ((↑) : S → M) '' ({cS} : Set S) ∈ M.distinguished ↔ ({c.1} : Set M) ∈ M.distinguished
    rw [Set.image_singleton]
  refine ⟨fun c hc ↦ ?_, fun T hT x hxT g hg ↦ ?_⟩
  · rw [hsing_iff]
    let hincl : M.restrict S hS → M := fun z ↦ z.1
    have hIso : Isometry hincl := Isometry.of_dist_eq fun _ _ ↦ rfl
    exact hM.1 c.1 (isMetricTripodCenter_of_isometry hIso hc)
  · rw [hsing_iff]
    have hT' : ((↑) : S → M) '' T ∈ M.distinguished := hT
    have hx' : x.1 ∉ ((↑) : S → M) '' T := fun ⟨y, hyT, hyx⟩ ↦
      hxT (Subtype.ext hyx ▸ hyT)
    have hg' : IsGate (((↑) : S → M) '' T) x.1 g.1 :=
      ⟨⟨g, hg.mem, rfl⟩, by rintro _ ⟨a, ha, rfl⟩; exact hg.dist_eq ha⟩
    exact hM.2 _ hT' x.1 hx' g.1 hg'

private lemma intervalBranchInv_iso {M N : MarkedMetricSpace.{0}}
    (hN : IntervalBranchInv N) (φ : MarkedMetricIso M N) : IntervalBranchInv M := by
  have hsing_iff : ∀ x : M,
      ({x} : Set M) ∈ M.distinguished ↔ ({φ x} : Set N) ∈ N.distinguished := fun x ↦ by
    rw [← φ.image_mem_distinguished_iff {x}, Set.image_singleton]
  refine ⟨fun c hc ↦ ?_, fun S hS x hxS g hg ↦ ?_⟩
  · rw [hsing_iff]
    exact hN.1 (φ c) ((isMetricTripodCenter_of_isometryEquiv φ.toIsometryEquiv).mpr hc)
  · rw [hsing_iff]
    have hS' : φ '' S ∈ N.distinguished := (φ.image_mem_distinguished_iff S).mpr hS
    have hx' : φ x ∉ φ '' S := fun ⟨y, hyS, hy⟩ ↦ hxS (φ.injective hy ▸ hyS)
    have hg' : IsGate (φ '' S) (φ x) (φ g) := hg.map_isometryEquiv φ.toIsometryEquiv
    exact hN.2 _ hS' (φ x) hx' (φ g) hg'

private lemma singleton_mem_canonicalAmalgam_inl_iff
    {A B₁ B₂ : MarkedMetricSpace.{0}} {δ : ℝ}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂)
    (hA₁ : IsDeltaClosed δ (Set.range i₁)) (hA₂ : IsDeltaClosed δ (Set.range i₂))
    (hδ : 0 ≤ δ) (x : B₁) :
    ({(CanonicalAmalgam.inl x : canonicalAmalgamMarked i₁ i₂ hA₁ hA₂)} :
        Set (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂)) ∈
        (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂).distinguished ↔
      ({x} : Set B₁) ∈ B₁.distinguished ∧
        (∀ a : A, i₁ a = x → ({i₂ a} : Set B₂) ∈ B₂.distinguished) := by
  let D := canonicalAmalgamMarked i₁ i₂ hA₁ hA₂
  let e := canonicalAmalgamBridge i₁ i₂
  let inl : B₁ → D := CanonicalAmalgam.inl
  let inr : B₂ → D := CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e
  have hinj₁ : Injective inl := CanonicalAmalgam.inl_injective hA₁.isGated hA₂.isGated e
  have hinj₂ : Injective inr := CanonicalAmalgam.inr_injective hA₁.isGated hA₂.isGated e
  have hinl_eq_inr : ∀ a : A, inl (i₁ a) = inr (i₂ a) := fun a ↦ by
    have h := CanonicalAmalgam.inl_eq_inr hA₁.isGated hA₂.isGated e ⟨i₁ a, ⟨a, rfl⟩⟩
    rwa [congrArg Subtype.val (canonicalAmalgamBridge_apply_mem i₁ i₂ a)] at h
  change (IsDeltaClosed (X := D) δ {inl x} ∧
      ((({inl x} : Set D) ∩ Set.range inl).Nonempty → inl ⁻¹' {inl x} ∈ B₁.distinguished) ∧
      ((({inl x} : Set D) ∩ Set.range inr).Nonempty → inr ⁻¹' {inl x} ∈ B₂.distinguished)) ↔ _
  constructor
  · rintro ⟨_, h1, h2⟩
    refine ⟨?_, fun a ha ↦ ?_⟩
    · have hne : (({inl x} : Set D) ∩ Set.range inl).Nonempty := ⟨inl x, rfl, x, rfl⟩
      have hpre := h1 hne
      have hEq : inl ⁻¹' ({inl x} : Set D) = {x} := by ext z; exact hinj₁.eq_iff
      rwa [hEq] at hpre
    · have hinr_eq : inr (i₂ a) = inl x := by rw [← ha, hinl_eq_inr a]
      have hne : (({inl x} : Set D) ∩ Set.range inr).Nonempty := ⟨inl x, rfl, i₂ a, hinr_eq⟩
      have hpre := h2 hne
      have hEq : inr ⁻¹' ({inl x} : Set D) = {i₂ a} := by
        ext z; exact ⟨fun hz ↦ hinj₂ (hz.symm ▸ hinr_eq).symm, fun hz ↦ by subst hz; exact hinr_eq⟩
      rwa [hEq] at hpre
  · rintro ⟨hx, ha_mem⟩
    refine ⟨isDeltaClosed_singleton hδ (inl x), fun _ ↦ ?_, fun hne ↦ ?_⟩
    · have hEq : inl ⁻¹' ({inl x} : Set D) = {x} := by ext z; exact hinj₁.eq_iff
      rwa [hEq]
    · obtain ⟨w, hw, y, hy⟩ := hne
      have hw' : w = inl x := hw
      have hyx : inr y = inl x := hy.trans hw'
      by_cases hyA : y ∈ Set.range i₂
      · obtain ⟨a, rfl⟩ := hyA
        have ha_eq : i₁ a = x := hinj₁ ((hinl_eq_inr a).trans hyx)
        have hEq : inr ⁻¹' ({inl x} : Set D) = {i₂ a} := by
          ext z; exact ⟨fun hz ↦ hinj₂ (hz.symm ▸ hyx).symm, fun hz ↦ by subst hz; exact hyx⟩
        rw [hEq]; exact ha_mem a ha_eq
      · rw [show inr y = CanonicalAmalgam.inrRest ⟨y, hyA⟩ from
          CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated e hyA] at hyx
        cases hyx

private lemma singleton_mem_canonicalAmalgam_inrRest_iff
    {A B₁ B₂ : MarkedMetricSpace.{0}} {δ : ℝ}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂)
    (hA₁ : IsDeltaClosed δ (Set.range i₁)) (hA₂ : IsDeltaClosed δ (Set.range i₂))
    (hδ : 0 ≤ δ) (y : {y : B₂ // y ∉ Set.range i₂}) :
    ({(CanonicalAmalgam.inrRest y : canonicalAmalgamMarked i₁ i₂ hA₁ hA₂)} :
        Set (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂)) ∈
        (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂).distinguished ↔
      ({y.1} : Set B₂) ∈ B₂.distinguished := by
  let D := canonicalAmalgamMarked i₁ i₂ hA₁ hA₂
  let e := canonicalAmalgamBridge i₁ i₂
  let inl : B₁ → D := CanonicalAmalgam.inl
  let inr : B₂ → D := CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e
  have hinj₂ : Injective inr := CanonicalAmalgam.inr_injective hA₁.isGated hA₂.isGated e
  have hy_eq : (CanonicalAmalgam.inrRest y : D) = inr y.1 :=
    (CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated e y.2).symm
  change (IsDeltaClosed (X := D) δ {CanonicalAmalgam.inrRest y} ∧
      ((({CanonicalAmalgam.inrRest y} : Set D) ∩ Set.range inl).Nonempty →
        inl ⁻¹' {CanonicalAmalgam.inrRest y} ∈ B₁.distinguished) ∧
      ((({CanonicalAmalgam.inrRest y} : Set D) ∩ Set.range inr).Nonempty →
        inr ⁻¹' {CanonicalAmalgam.inrRest y} ∈ B₂.distinguished)) ↔ _
  constructor
  · rintro ⟨_, -, h2⟩
    have hne : (({CanonicalAmalgam.inrRest y} : Set D) ∩ Set.range inr).Nonempty :=
      ⟨CanonicalAmalgam.inrRest y, rfl, y.1, hy_eq.symm⟩
    have hpre := h2 hne
    have hEq : inr ⁻¹' ({CanonicalAmalgam.inrRest y} : Set D) = {y.1} := by
      ext z
      exact ⟨fun hz ↦ Set.mem_singleton_iff.mpr (hinj₂ (hz.trans hy_eq)),
        fun hz ↦ by obtain rfl := Set.mem_singleton_iff.mp hz; exact hy_eq.symm⟩
    rwa [hEq] at hpre
  · intro hy
    refine ⟨isDeltaClosed_singleton hδ _, fun hne ↦ ?_, fun _ ↦ ?_⟩
    · obtain ⟨w, hw, x, hx⟩ := hne
      have hw' : w = CanonicalAmalgam.inrRest y := hw
      have hbad : inl x = CanonicalAmalgam.inrRest y := hx.trans hw'
      cases hbad
    · have hEq : inr ⁻¹' ({CanonicalAmalgam.inrRest y} : Set D) = {y.1} := by
        ext z
        exact ⟨fun hz ↦ Set.mem_singleton_iff.mpr (hinj₂ (hz.trans hy_eq)),
          fun hz ↦ by obtain rfl := Set.mem_singleton_iff.mp hz; exact hy_eq.symm⟩
      rw [hEq]; exact hy

private lemma two_gates_eq_c_or_all_on_A
    {X : Type*} [MetricSpace X]
    {A : Set X} (hA : IsGated A) {c u v : X} (hc : c ∈ A)
    (huv : dist u v = dist u c + dist c v) :
    dist (gate A hA u) (gate A hA v) = dist (gate A hA u) c + dist c (gate A hA v) := by
  have h1 := dist_eq_dist_gate_add A hA u hc
  have h2 := dist_eq_dist_gate_add A hA v hc
  have htri : dist u v ≤ dist u (gate A hA u) + dist (gate A hA u) (gate A hA v) +
      dist (gate A hA v) v := by
    have a := dist_triangle u (gate A hA u) v
    have b := dist_triangle (gate A hA u) (gate A hA v) v
    linarith
  have htriA : dist (gate A hA u) (gate A hA v) ≤ dist (gate A hA u) c + dist c (gate A hA v) :=
    dist_triangle _ _ _
  rw [dist_comm c v, h2, dist_comm v (gate A hA v), dist_comm (gate A hA v) c] at huv
  rw [h1] at huv
  linarith

private lemma exists_dist_gate_eq_c_of_tripod
    {X : Type*} [MetricSpace X]
    {A : Set X} (hA : IsGated A) {c x y z : X} (hc : c ∈ A)
    (hNoTripA : ¬ IsMetricTripodCenter (⟨c, hc⟩ : A))
    (hxy : dist x y = dist x c + dist c y)
    (hyz : dist y z = dist y c + dist c z)
    (hxz : dist x z = dist x c + dist c z) :
    gate A hA x = c ∨ gate A hA y = c ∨ gate A hA z = c := by
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hx, hy, hz⟩
  have h1 := two_gates_eq_c_or_all_on_A hA hc hxy
  have h2 := two_gates_eq_c_or_all_on_A hA hc hyz
  have h3 := two_gates_eq_c_or_all_on_A hA hc hxz
  exact hNoTripA ⟨⟨gate A hA x, gate_mem A hA x⟩, ⟨gate A hA y, gate_mem A hA y⟩,
    ⟨gate A hA z, gate_mem A hA z⟩,
    dist_pos.mpr (fun h ↦ hx (congrArg Subtype.val h)),
    dist_pos.mpr (fun h ↦ hy (congrArg Subtype.val h)),
    dist_pos.mpr (fun h ↦ hz (congrArg Subtype.val h)), h1, h2, h3⟩

private lemma exists_outside_gate_eq_of_tripod_not_interior
    {X : Type*} [MetricSpace X]
    {A : Set X} (hA : IsGated A) {c : X} (hc : c ∈ A)
    (hNoTripA : ¬ IsMetricTripodCenter (⟨c, hc⟩ : A))
    (hTrip : IsMetricTripodCenter c) :
    ∃ w : X, w ∉ A ∧ gate A hA w = c := by
  obtain ⟨x, y, z, hxc, hyc, hzc, hxy, hyz, hxz⟩ := hTrip
  rcases exists_dist_gate_eq_c_of_tripod hA hc hNoTripA hxy hyz hxz with hx | hy | hz
  · refine ⟨x, fun hxA ↦ hxc.ne' ?_, hx⟩
    have := gate_of_mem hA hxA; rw [this] at hx; rw [hx, dist_self]
  · refine ⟨y, fun hyA ↦ hyc.ne' ?_, hy⟩
    have := gate_of_mem hA hyA; rw [this] at hy; rw [hy, dist_self]
  · refine ⟨z, fun hzA ↦ hzc.ne' ?_, hz⟩
    have := gate_of_mem hA hzA; rw [this] at hz; rw [hz, dist_self]

private lemma singleton_mem_of_singleton_mem_base
    {A B₁ B₂ : MarkedMetricSpace.{0}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) (a : A) :
    ({i₁ a} : Set B₁) ∈ B₁.distinguished ↔ ({i₂ a} : Set B₂) ∈ B₂.distinguished := by
  rw [show ({i₁ a} : Set B₁) = i₁ '' ({a} : Set A) from Set.image_singleton.symm,
    show ({i₂ a} : Set B₂) = i₂ '' ({a} : Set A) from Set.image_singleton.symm,
    i₁.image_mem_distinguished_iff, i₂.image_mem_distinguished_iff]

private noncomputable def intervalBranchInv_canonicalAmalgam_swap_iso {δ : ℝ}
    {A B₁ B₂ : MarkedMetricSpace.{0}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂)
    (hA₁ : IsDeltaClosed δ (Set.range i₁)) (hA₂ : IsDeltaClosed δ (Set.range i₂)) :
    MarkedMetricIso (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂)
      (canonicalAmalgamMarked i₂ i₁ hA₂ hA₁) := by
  let D := canonicalAmalgamMarked i₁ i₂ hA₁ hA₂
  let D' := canonicalAmalgamMarked i₂ i₁ hA₂ hA₁
  let e := canonicalAmalgamBridge i₁ i₂
  let φ : D ≃ᵢ D' := CanonicalAmalgam.swap hA₁.isGated hA₂.isGated e
  have hφ_inl : ∀ x : B₁,
      φ (CanonicalAmalgam.inl x) = CanonicalAmalgam.inr hA₂.isGated hA₁.isGated
        (canonicalAmalgamBridge i₂ i₁) x := fun x ↦ by
    change CanonicalAmalgam.inr hA₂.isGated hA₁.isGated e.symm x = _
    congr 1
  have hφ_inr : ∀ y : B₂,
      φ (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e y) = CanonicalAmalgam.inl y := fun y ↦
    CanonicalAmalgam.swap_inr hA₁.isGated hA₂.isGated e y
  refine ⟨φ, fun S ↦ ?_⟩
  let inl₁ : B₁ → D := CanonicalAmalgam.inl
  let inr₁ : B₂ → D := CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e
  let inl₂ : B₂ → D' := CanonicalAmalgam.inl
  let inr₂ : B₁ → D' := CanonicalAmalgam.inr hA₂.isGated hA₁.isGated (canonicalAmalgamBridge i₂ i₁)
  have hrange₁ : φ '' Set.range inl₁ = Set.range inr₂ := by
    ext z; simp only [Set.mem_image, Set.mem_range]; constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, (hφ_inl x).symm⟩
    · rintro ⟨x, rfl⟩; exact ⟨inl₁ x, ⟨x, rfl⟩, hφ_inl x⟩
  have hrange₂ : φ '' Set.range inr₁ = Set.range inl₂ := by
    ext z; simp only [Set.mem_image, Set.mem_range]; constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨y, (hφ_inr y).symm⟩
    · rintro ⟨y, rfl⟩; exact ⟨inr₁ y, ⟨y, rfl⟩, hφ_inr y⟩
  have hpre₁ : inr₂ ⁻¹' (φ '' S) = inl₁ ⁻¹' S := by
    ext x; simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨z, hz, hzx⟩
      have hzx' : φ z = CanonicalAmalgam.inr hA₂.isGated hA₁.isGated
          (canonicalAmalgamBridge i₂ i₁) x := hzx
      rw [← hφ_inl x] at hzx'
      change inl₁ x ∈ S
      change CanonicalAmalgam.inl x ∈ S
      rw [← φ.injective hzx']; exact hz
    · intro hx; exact ⟨inl₁ x, hx, hφ_inl x⟩
  have hpre₂ : inl₂ ⁻¹' (φ '' S) = inr₁ ⁻¹' S := by
    ext y; simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨z, hz, hzy⟩
      have hzy' : φ z = CanonicalAmalgam.inl y := hzy
      rw [← hφ_inr y] at hzy'
      change inr₁ y ∈ S
      change CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e y ∈ S
      rw [← φ.injective hzy']; exact hz
    · intro hy; exact ⟨inr₁ y, hy, hφ_inr y⟩
  have hne₁ : ((φ '' S) ∩ Set.range inr₂).Nonempty ↔ (S ∩ Set.range inl₁).Nonempty := by
    rw [← hrange₁, ← Set.image_inter φ.injective, Set.image_nonempty]
  have hne₂ : ((φ '' S) ∩ Set.range inl₂).Nonempty ↔ (S ∩ Set.range inr₁).Nonempty := by
    rw [← hrange₂, ← Set.image_inter φ.injective, Set.image_nonempty]
  change (IsDeltaClosed (X := D') δ (φ '' S) ∧
      (((φ '' S) ∩ Set.range inl₂).Nonempty → inl₂ ⁻¹' (φ '' S) ∈ B₂.distinguished) ∧
      (((φ '' S) ∩ Set.range inr₂).Nonempty → inr₂ ⁻¹' (φ '' S) ∈ B₁.distinguished)) ↔
    (IsDeltaClosed (X := D) δ S ∧
      ((S ∩ Set.range inl₁).Nonempty → inl₁ ⁻¹' S ∈ B₁.distinguished) ∧
      ((S ∩ Set.range inr₁).Nonempty → inr₁ ⁻¹' S ∈ B₂.distinguished))
  rw [isDeltaClosed_image_isometryEquiv_iff φ, hne₁, hne₂, hpre₁, hpre₂]
  tauto

private lemma intervalBranchInv_canonicalAmalgam_gate_left {δ : ℝ} (hδ : 0 ≤ δ)
    {A B₁ B₂ : MarkedMetricSpace.{0}}
    (hP_A : IntervalBranchInv A) (hP₁ : IntervalBranchInv B₁) (hP₂ : IntervalBranchInv B₂)
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂)
    (hA₁ : IsDeltaClosed δ (Set.range i₁)) (hA₂ : IsDeltaClosed δ (Set.range i₂))
    {S : Set (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂)}
    (hS : S ∈ (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂).distinguished)
    {x : B₁} (hxS : (CanonicalAmalgam.inl x : canonicalAmalgamMarked i₁ i₂ hA₁ hA₂) ∉ S)
    {g : canonicalAmalgamMarked i₁ i₂ hA₁ hA₂} (hg : IsGate S (CanonicalAmalgam.inl x) g) :
    ({g} : Set (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂)) ∈
      (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂).distinguished := by
  let D := canonicalAmalgamMarked i₁ i₂ hA₁ hA₂
  let e := canonicalAmalgamBridge i₁ i₂
  let inl : B₁ → D := CanonicalAmalgam.inl
  let inr : B₂ → D := CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e
  have hinl_eq_inr : ∀ a : A, inl (i₁ a) = inr (i₂ a) := fun a ↦ by
    have h := CanonicalAmalgam.inl_eq_inr hA₁.isGated hA₂.isGated e ⟨i₁ a, ⟨a, rfl⟩⟩
    rwa [congrArg Subtype.val (canonicalAmalgamBridge_apply_mem i₁ i₂ a)] at h
  have hgate_inl_to_inr : ∀ z : B₁,
      IsGate (Set.range inr) (inl z) (inl (gate (Set.range i₁) hA₁.isGated z)) := fun z ↦ by
    let g₁ := gate (Set.range i₁) hA₁.isGated z
    obtain ⟨a, ha⟩ := gate_mem (Set.range i₁) hA₁.isGated z
    refine ⟨⟨i₂ a, by rw [← hinl_eq_inr a, ha]⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    change dist (CanonicalAmalgam.inl z) (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e y) =
      dist (CanonicalAmalgam.inl z) (CanonicalAmalgam.inl g₁) +
        dist (CanonicalAmalgam.inl g₁) (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e y)
    rw [CanonicalAmalgam.dist_inl_inr, CanonicalAmalgam.dist_inl_inl,
      CanonicalAmalgam.dist_inl_inr, CanonicalAmalgam.crossDist_eq_dist_add_right,
      CanonicalAmalgam.crossDist_eq_dist_add_right]
    simp only [g₁, gate_idempotent, dist_self, zero_add]
  have hgate_out_B₁ : ∀ z : B₁, z ∉ Set.range i₁ →
      ∀ a : A, i₁ a = gate (Set.range i₁) hA₁.isGated z →
        ({i₁ a} : Set B₁) ∈ B₁.distinguished ∧ ({i₂ a} : Set B₂) ∈ B₂.distinguished :=
    fun z hz a ha ↦ by
      have h1 : ({i₁ a} : Set B₁) ∈ B₁.distinguished := by
        rw [ha]
        exact hP₁.2 (Set.range i₁) i₁.range_mem_distinguished z hz _ (isGate_gate _ _ _)
      exact ⟨h1, (singleton_mem_of_singleton_mem_base i₁ i₂ a).mp h1⟩
  have hS_dc : IsDeltaClosed (X := D) δ S := hS.1
  have hS_inl : (S ∩ Set.range inl).Nonempty → inl ⁻¹' S ∈ B₁.distinguished := hS.2.1
  have hS_inr : (S ∩ Set.range inr).Nonempty → inr ⁻¹' S ∈ B₂.distinguished := hS.2.2
  have hrange_inl_gated : IsGated (Set.range inl) := CanonicalAmalgam.isGated_range_inl _ _ _
  by_cases hneL : (S ∩ Set.range inl).Nonempty
  · have hg_memL : g ∈ S ∩ Set.range inl :=
      (gate_eq_of_isGate hS_dc.isGated hg).symm ▸
        hS_dc.isGated.gate_mem_inter hrange_inl_gated hneL ⟨x, rfl⟩
    obtain ⟨g₁, hg₁_eq⟩ := hg_memL.2
    have hg₁_eq' : g = inl g₁ := hg₁_eq.symm
    subst hg₁_eq'
    have hS₁ : inl ⁻¹' S ∈ B₁.distinguished := hS_inl hneL
    have hxS₁ : x ∉ inl ⁻¹' S := fun hx' ↦ hxS hx'
    have hg₁_gate : IsGate (inl ⁻¹' S) x g₁ :=
      ⟨hg.mem, fun a ha ↦ by
        have h := hg.dist_eq ha
        change dist (CanonicalAmalgam.inl x : D) (CanonicalAmalgam.inl a) =
          dist (CanonicalAmalgam.inl x : D) (CanonicalAmalgam.inl g₁) +
            dist (CanonicalAmalgam.inl g₁ : D) (CanonicalAmalgam.inl a) at h
        rwa [CanonicalAmalgam.dist_inl_inl, CanonicalAmalgam.dist_inl_inl,
          CanonicalAmalgam.dist_inl_inl] at h⟩
    have hg₁_sing : ({g₁} : Set B₁) ∈ B₁.distinguished := hP₁.2 _ hS₁ x hxS₁ g₁ hg₁_gate
    rw [show ({inl g₁} : Set D) = {CanonicalAmalgam.inl g₁} from rfl,
      singleton_mem_canonicalAmalgam_inl_iff i₁ i₂ hA₁ hA₂ hδ]
    refine ⟨hg₁_sing, fun a ha ↦ ?_⟩
    by_cases hxA : x ∈ Set.range i₁
    · obtain ⟨b, rfl⟩ := hxA
      have hb_not : b ∉ i₁ ⁻¹' (inl ⁻¹' S) := fun hb ↦ hxS₁ hb
      have hb_gate : IsGate (i₁ ⁻¹' (inl ⁻¹' S)) b a := by
        have hg_memA : a ∈ i₁ ⁻¹' (inl ⁻¹' S) := by
          change i₁ a ∈ inl ⁻¹' S; rw [ha]; exact hg.mem
        refine ⟨hg_memA, fun c hc ↦ ?_⟩
        have hgc := hg₁_gate.dist_eq hc
        rw [← ha, i₁.dist_eq, i₁.dist_eq, i₁.dist_eq] at hgc
        exact hgc
      have hA_sing : ({a} : Set A) ∈ A.distinguished := by
        refine hP_A.2 (i₁ ⁻¹' (inl ⁻¹' S)) ?_ b hb_not a hb_gate
        have hInter := B₁.inter_mem hS₁ i₁.range_mem_distinguished ⟨g₁, hg.mem, a, ha⟩
        have himg : i₁ '' (i₁ ⁻¹' (inl ⁻¹' S)) = (inl ⁻¹' S) ∩ Set.range i₁ := by
          rw [Set.image_preimage_eq_range_inter, Set.inter_comm]
        exact (i₁.image_mem_distinguished_iff _).mp (himg.symm ▸ hInter)
      have h2 := (i₂.image_mem_distinguished_iff {a}).mpr hA_sing
      rwa [Set.image_singleton] at h2
    · let g_A := gate (Set.range i₁) hA₁.isGated x
      obtain ⟨a', ha'⟩ := gate_mem (Set.range i₁) hA₁.isGated x
      by_cases hgA_mem : g_A ∈ inl ⁻¹' S
      · have hg_eq_a' : g₁ = g_A := by
          have h1 := hg₁_gate.dist_eq hgA_mem
          have h2 := dist_eq_dist_gate_add (Set.range i₁) hA₁.isGated x (a := g₁) ⟨a, ha⟩
          change dist x g₁ = dist x g_A + dist g_A g₁ at h2
          rw [dist_comm g_A g₁] at h2
          exact eq_of_dist_eq_zero (by linarith [dist_nonneg (x := g₁) (y := g_A)])
        have ha_eq_a' : a = a' := i₁.injective (ha.trans (hg_eq_a'.trans ha'.symm))
        rw [ha_eq_a']
        exact (hgate_out_B₁ x hxA a' ha').2
      · have ha'_not : a' ∉ i₁ ⁻¹' (inl ⁻¹' S) := fun h ↦ by
          change i₁ a' ∈ inl ⁻¹' S at h
          rw [ha'] at h
          exact hgA_mem h
        have ha'_gate : IsGate (i₁ ⁻¹' (inl ⁻¹' S)) a' a := by
          have hga_mem : a ∈ i₁ ⁻¹' (inl ⁻¹' S) := by
            change i₁ a ∈ inl ⁻¹' S; rw [ha]; exact hg.mem
          refine ⟨hga_mem, fun c hc ↦ ?_⟩
          have hxc := hg₁_gate.dist_eq hc
          have hxa := dist_eq_dist_gate_add (Set.range i₁) hA₁.isGated x (a := g₁) ⟨a, ha⟩
          have hxc_A := dist_eq_dist_gate_add (Set.range i₁) hA₁.isGated x (a := i₁ c) ⟨c, rfl⟩
          change dist x g₁ = dist x g_A + dist g_A g₁ at hxa
          change dist x (i₁ c) = dist x g_A + dist g_A (i₁ c) at hxc_A
          have hd_a'c : dist g_A (i₁ c) ≤ dist g_A g₁ + dist g₁ (i₁ c) :=
            dist_triangle _ _ _
          have hle : dist g_A g₁ + dist g₁ (i₁ c) ≤ dist g_A (i₁ c) := by linarith
          have heq : dist g_A (i₁ c) = dist g_A g₁ + dist g₁ (i₁ c) :=
            le_antisymm hd_a'c hle
          change dist (gate (Set.range i₁) hA₁.isGated x) (i₁ c) =
            dist (gate (Set.range i₁) hA₁.isGated x) g₁ + dist g₁ (i₁ c) at heq
          rw [← ha', ← ha, i₁.dist_eq, i₁.dist_eq, i₁.dist_eq] at heq
          exact heq
        have hInter := B₁.inter_mem hS₁ i₁.range_mem_distinguished ⟨g₁, hg.mem, a, ha⟩
        have himg : i₁ '' (i₁ ⁻¹' (inl ⁻¹' S)) = (inl ⁻¹' S) ∩ Set.range i₁ := by
          rw [Set.image_preimage_eq_range_inter, Set.inter_comm]
        have hpre_mem : i₁ ⁻¹' (inl ⁻¹' S) ∈ A.distinguished :=
          (i₁.image_mem_distinguished_iff _).mp (himg.symm ▸ hInter)
        have hA_sing := hP_A.2 _ hpre_mem a' ha'_not a ha'_gate
        have h2 := (i₂.image_mem_distinguished_iff {a}).mpr hA_sing
        rwa [Set.image_singleton] at h2
  · have hS_sub_inr : S ⊆ Set.range inr := fun z hz ↦ by
      rcases CanonicalAmalgam.range_inl_union_range_inr hA₁.isGated hA₂.isGated e ▸
          Set.mem_univ z with hL | hR
      · exact False.elim (hneL ⟨z, hz, hL⟩)
      · exact hR
    have hneR : (S ∩ Set.range inr).Nonempty :=
      hS_dc.nonempty.mono (Set.subset_inter Subset.rfl hS_sub_inr)
    have hS₂ : inr ⁻¹' S ∈ B₂.distinguished := hS_inr hneR
    obtain ⟨g₂, hg₂_eq⟩ := hS_sub_inr hg.mem
    have hg_eq : g = inr g₂ := hg₂_eq.symm
    subst hg_eq
    have hg₂_not_A : g₂ ∉ Set.range i₂ := fun ⟨a, ha⟩ ↦
      hneL ⟨inr g₂, hg.mem, i₁ a, by rw [← ha, hinl_eq_inr a]⟩
    have hg_inrRest : inr g₂ = CanonicalAmalgam.inrRest ⟨g₂, hg₂_not_A⟩ :=
      CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated e hg₂_not_A
    have hg₂_sing : ({g₂} : Set B₂) ∈ B₂.distinguished := by
      by_cases hxA : x ∈ Set.range i₁
      · obtain ⟨b, rfl⟩ := hxA
        have hx_eq : inl (i₁ b) = inr (i₂ b) := hinl_eq_inr b
        have hb_not : i₂ b ∉ inr ⁻¹' S := fun hb ↦ by
          change inr (i₂ b) ∈ S at hb
          rw [← hx_eq] at hb
          exact hxS hb
        have hb_gate : IsGate (inr ⁻¹' S) (i₂ b) g₂ := by
          refine ⟨hg.mem, fun c hc ↦ ?_⟩
          have h := hg.dist_eq hc
          change dist (inl (i₁ b)) (inr c) =
            dist (inl (i₁ b)) (inr g₂) + dist (inr g₂) (inr c) at h
          rw [hx_eq] at h
          change dist (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e (i₂ b))
              (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e c) =
            dist (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e (i₂ b))
              (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e g₂) +
            dist (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e g₂)
              (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e c) at h
          rwa [CanonicalAmalgam.dist_inr_inr, CanonicalAmalgam.dist_inr_inr,
            CanonicalAmalgam.dist_inr_inr] at h
        exact hP₂.2 _ hS₂ (i₂ b) hb_not g₂ hb_gate
      · obtain ⟨a, ha⟩ := gate_mem (Set.range i₁) hA₁.isGated x
        have ha_not : i₂ a ∉ inr ⁻¹' S := fun haS ↦
          hneL ⟨inr (i₂ a), haS, i₁ a, hinl_eq_inr a⟩
        have hgate_r : IsGate (Set.range inr) (inl x) (inr (i₂ a)) := by
          have h := hgate_inl_to_inr x
          rwa [← ha, hinl_eq_inr a] at h
        have ha_gate : IsGate (inr ⁻¹' S) (i₂ a) g₂ := by
          refine ⟨hg.mem, fun c hc ↦ ?_⟩
          have h1 := hg.dist_eq hc
          have h2 := hgate_r.dist_eq (hS_sub_inr hc)
          have h3 := hgate_r.dist_eq (hS_sub_inr hg.mem)
          have htri := dist_triangle (inr (i₂ a)) (inr g₂) (inr c)
          have hle : dist (inr (i₂ a)) (inr g₂) + dist (inr g₂) (inr c) ≤
              dist (inr (i₂ a)) (inr c) := by linarith
          have heq : dist (inr (i₂ a)) (inr c) =
              dist (inr (i₂ a)) (inr g₂) + dist (inr g₂) (inr c) :=
            le_antisymm (dist_triangle _ _ _) hle
          change dist (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e (i₂ a))
              (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e c) =
            dist (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e (i₂ a))
              (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e g₂) +
            dist (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e g₂)
              (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e c) at heq
          rwa [CanonicalAmalgam.dist_inr_inr, CanonicalAmalgam.dist_inr_inr,
            CanonicalAmalgam.dist_inr_inr] at heq
        exact hP₂.2 _ hS₂ (i₂ a) ha_not g₂ ha_gate
    rw [show ({inr g₂} : Set D) = {CanonicalAmalgam.inrRest ⟨g₂, hg₂_not_A⟩} from
        congrArg (fun z : D ↦ ({z} : Set D)) hg_inrRest,
      singleton_mem_canonicalAmalgam_inrRest_iff i₁ i₂ hA₁ hA₂ hδ]
    exact hg₂_sing

private lemma intervalBranchInv_canonicalAmalgam {δ : ℝ} (hδ : 0 ≤ δ)
    {A B₁ B₂ : MarkedMetricSpace.{0}}
    (hP_A : IntervalBranchInv A) (hP₁ : IntervalBranchInv B₁) (hP₂ : IntervalBranchInv B₂)
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂)
    (hA₁ : IsDeltaClosed δ (Set.range i₁)) (hA₂ : IsDeltaClosed δ (Set.range i₂)) :
    IntervalBranchInv (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂) := by
  let D := canonicalAmalgamMarked i₁ i₂ hA₁ hA₂
  let e := canonicalAmalgamBridge i₁ i₂
  let inl : B₁ → D := CanonicalAmalgam.inl
  let inr : B₂ → D := CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e
  have hrange_inl_dc : IsDeltaClosed δ (Set.range inl) :=
    CanonicalAmalgam.isDeltaClosed_range_inl hA₁.isGated hA₂.isGated e hA₂
  have hrange_inr_dc : IsDeltaClosed δ (Set.range inr) :=
    CanonicalAmalgam.isDeltaClosed_range_inr hA₁.isGated hA₂.isGated e hA₁
  have hinl_eq_inr : ∀ a : A, inl (i₁ a) = inr (i₂ a) := fun a ↦ by
    have h := CanonicalAmalgam.inl_eq_inr hA₁.isGated hA₂.isGated e ⟨i₁ a, ⟨a, rfl⟩⟩
    rwa [congrArg Subtype.val (canonicalAmalgamBridge_apply_mem i₁ i₂ a)] at h
  have hgate_inl_to_inr : ∀ x : B₁,
      IsGate (Set.range inr) (inl x) (inl (gate (Set.range i₁) hA₁.isGated x)) := fun x ↦ by
    let g₁ := gate (Set.range i₁) hA₁.isGated x
    obtain ⟨a, ha⟩ := gate_mem (Set.range i₁) hA₁.isGated x
    refine ⟨⟨i₂ a, by rw [← hinl_eq_inr a, ha]⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    change dist (CanonicalAmalgam.inl x) (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e y) =
      dist (CanonicalAmalgam.inl x) (CanonicalAmalgam.inl g₁) +
        dist (CanonicalAmalgam.inl g₁) (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e y)
    rw [CanonicalAmalgam.dist_inl_inr, CanonicalAmalgam.dist_inl_inl,
      CanonicalAmalgam.dist_inl_inr, CanonicalAmalgam.crossDist_eq_dist_add_right,
      CanonicalAmalgam.crossDist_eq_dist_add_right]
    simp only [g₁, gate_idempotent, dist_self, zero_add]
  have hgate_inr_to_inl : ∀ y : B₂,
      IsGate (Set.range inl) (inr y) (inr (gate (Set.range i₂) hA₂.isGated y)) := fun y ↦ by
    let g₂ := gate (Set.range i₂) hA₂.isGated y
    obtain ⟨a, ha⟩ := gate_mem (Set.range i₂) hA₂.isGated y
    refine ⟨⟨i₁ a, by rw [hinl_eq_inr a, ha]⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    change dist (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e y) (CanonicalAmalgam.inl x) =
      dist (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e y)
          (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e g₂) +
        dist (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e g₂) (CanonicalAmalgam.inl x)
    rw [CanonicalAmalgam.dist_inr_inl, CanonicalAmalgam.dist_inr_inr,
      CanonicalAmalgam.dist_inr_inl, CanonicalAmalgam.crossDist_eq_dist_add_left,
      CanonicalAmalgam.crossDist_eq_dist_add_left]
    simp only [g₂, gate_idempotent, dist_self, add_zero]
    rw [dist_comm y g₂]; ring
  have hsub_tripod : ∀ {X : Type} [MetricSpace X] {f : B₁ → X} (hf : Isometry f) {b : B₁},
      ¬ IsMetricTripodCenter b → ¬ IsMetricTripodCenter (⟨f b, ⟨b, rfl⟩⟩ : Set.range f) := by
    intro X _ f hf b hb ⟨u, v, w, h1, h2, h3, h4, h5, h6⟩
    exact hb ⟨u.2.choose, v.2.choose, w.2.choose,
      by rw [← hf.dist_eq, u.2.choose_spec]; exact h1,
      by rw [← hf.dist_eq, v.2.choose_spec]; exact h2,
      by rw [← hf.dist_eq, w.2.choose_spec]; exact h3,
      by rw [← hf.dist_eq, ← hf.dist_eq, ← hf.dist_eq,
        u.2.choose_spec, v.2.choose_spec]; exact h4,
      by rw [← hf.dist_eq, ← hf.dist_eq, ← hf.dist_eq,
        v.2.choose_spec, w.2.choose_spec]; exact h5,
      by rw [← hf.dist_eq, ← hf.dist_eq, ← hf.dist_eq,
        u.2.choose_spec, w.2.choose_spec]; exact h6⟩
  have hsub_tripod₂ : ∀ {X : Type} [MetricSpace X] {f : B₂ → X} (hf : Isometry f) {b : B₂},
      ¬ IsMetricTripodCenter b → ¬ IsMetricTripodCenter (⟨f b, ⟨b, rfl⟩⟩ : Set.range f) := by
    intro X _ f hf b hb ⟨u, v, w, h1, h2, h3, h4, h5, h6⟩
    exact hb ⟨u.2.choose, v.2.choose, w.2.choose,
      by rw [← hf.dist_eq, u.2.choose_spec]; exact h1,
      by rw [← hf.dist_eq, v.2.choose_spec]; exact h2,
      by rw [← hf.dist_eq, w.2.choose_spec]; exact h3,
      by rw [← hf.dist_eq, ← hf.dist_eq, ← hf.dist_eq,
        u.2.choose_spec, v.2.choose_spec]; exact h4,
      by rw [← hf.dist_eq, ← hf.dist_eq, ← hf.dist_eq,
        v.2.choose_spec, w.2.choose_spec]; exact h5,
      by rw [← hf.dist_eq, ← hf.dist_eq, ← hf.dist_eq,
        u.2.choose_spec, w.2.choose_spec]; exact h6⟩
  refine ⟨fun c hc ↦ ?_, fun S hS w hwS g hg ↦ ?_⟩
  · cases c with
    | inl x =>
      change ({(CanonicalAmalgam.inl x : D)} : Set D) ∈ D.distinguished
      rw [show ({(CanonicalAmalgam.inl x : D)} : Set D) = {CanonicalAmalgam.inl x} from rfl,
        singleton_mem_canonicalAmalgam_inl_iff i₁ i₂ hA₁ hA₂ hδ]
      have hx₁_sing : ({x} : Set B₁) ∈ B₁.distinguished := by
        by_contra hx_not
        have hNoTrip₁ : ¬ IsMetricTripodCenter x := fun ht ↦ hx_not (hP₁.1 x ht)
        have hNoTripL : ¬ IsMetricTripodCenter (⟨inl x, ⟨x, rfl⟩⟩ : Set.range inl) :=
          hsub_tripod (CanonicalAmalgam.isometry_inl hA₁.isGated hA₂.isGated e) hNoTrip₁
        obtain ⟨w, hw_not, hw_gate⟩ := exists_outside_gate_eq_of_tripod_not_interior
          hrange_inl_dc.isGated ⟨x, rfl⟩ hNoTripL hc
        rcases CanonicalAmalgam.range_inl_union_range_inr hA₁.isGated hA₂.isGated e ▸
            Set.mem_univ w with ⟨x', rfl⟩ | ⟨y', rfl⟩
        · exact hw_not ⟨x', rfl⟩
        · have hg_eq := (hgate_inr_to_inl y').unique
            (hw_gate ▸ isGate_gate (Set.range inl) hrange_inl_dc.isGated (inr y'))
          obtain ⟨a, ha⟩ := gate_mem (Set.range i₂) hA₂.isGated y'
          have hia_x : inl (i₁ a) = inl x := by rw [hinl_eq_inr a, ha]; exact hg_eq
          have hxa : x = i₁ a := (CanonicalAmalgam.inl_injective _ _ _ hia_x).symm
          have hy'_not_mem : y' ∉ Set.range i₂ := fun ⟨b, hb⟩ ↦ by
            apply hw_not
            refine ⟨i₁ b, ?_⟩
            rw [← hb, hinl_eq_inr b]
          have h2_sing : ({i₂ a} : Set B₂) ∈ B₂.distinguished := by
            rw [ha]
            exact hP₂.2 (Set.range i₂) i₂.range_mem_distinguished y' hy'_not_mem _
              (isGate_gate _ _ _)
          have h1_sing : ({i₁ a} : Set B₁) ∈ B₁.distinguished :=
            (singleton_mem_of_singleton_mem_base i₁ i₂ a).mpr h2_sing
          exact hx_not (hxa ▸ h1_sing)
      refine ⟨hx₁_sing, fun a ha ↦ ?_⟩
      exact (singleton_mem_of_singleton_mem_base i₁ i₂ a).mp (ha.symm ▸ hx₁_sing)
    | inrRest y =>
      change ({(CanonicalAmalgam.inrRest y : D)} : Set D) ∈ D.distinguished
      rw [show ({(CanonicalAmalgam.inrRest y : D)} : Set D) =
          {CanonicalAmalgam.inrRest y} from rfl,
        singleton_mem_canonicalAmalgam_inrRest_iff i₁ i₂ hA₁ hA₂ hδ]
      by_contra hy_not
      have hNoTrip₂ : ¬ IsMetricTripodCenter y.1 := fun ht ↦ hy_not (hP₂.1 y.1 ht)
      have hNoTripR : ¬ IsMetricTripodCenter (⟨inr y.1, ⟨y.1, rfl⟩⟩ : Set.range inr) :=
        hsub_tripod₂ (CanonicalAmalgam.isometry_inr hA₁.isGated hA₂.isGated e) hNoTrip₂
      have hy_eq : (CanonicalAmalgam.inrRest y : D) = inr y.1 :=
        (CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated e y.2).symm
      have hc_mem : (CanonicalAmalgam.inrRest y : D) ∈ Set.range inr := ⟨y.1, hy_eq.symm⟩
      have hNoTripR' :
          ¬ IsMetricTripodCenter (⟨CanonicalAmalgam.inrRest y, hc_mem⟩ : Set.range inr) := by
        intro htr
        have hsub : (⟨CanonicalAmalgam.inrRest y, hc_mem⟩ : Set.range inr) =
            (⟨inr y.1, ⟨y.1, rfl⟩⟩ : Set.range inr) := Subtype.ext hy_eq
        exact hNoTripR (hsub ▸ htr)
      obtain ⟨w, hw_not, hw_gate⟩ := exists_outside_gate_eq_of_tripod_not_interior
        hrange_inr_dc.isGated hc_mem hNoTripR' hc
      rcases CanonicalAmalgam.range_inl_union_range_inr hA₁.isGated hA₂.isGated e ▸
          Set.mem_univ w with ⟨x', rfl⟩ | ⟨y', rfl⟩
      · have hg_eq := (hgate_inl_to_inr x').unique
          (hw_gate ▸ isGate_gate (Set.range inr) hrange_inr_dc.isGated (inl x'))
        obtain ⟨a, ha⟩ := gate_mem (Set.range i₁) hA₁.isGated x'
        have himg_eq : CanonicalAmalgam.inrRest y = inr (i₂ a) := by
          rw [← hinl_eq_inr a, ha, hg_eq]
        rw [hy_eq] at himg_eq
        exact y.2 ⟨a, (CanonicalAmalgam.inr_injective _ _ _ himg_eq).symm⟩
      · exact hw_not ⟨y', rfl⟩
  · cases w with
    | inl x =>
      exact intervalBranchInv_canonicalAmalgam_gate_left hδ hP_A hP₁ hP₂ i₁ i₂ hA₁ hA₂
        hS hwS hg
    | inrRest y =>
      let φ := intervalBranchInv_canonicalAmalgam_swap_iso i₁ i₂ hA₁ hA₂
      let D' := canonicalAmalgamMarked i₂ i₁ hA₂ hA₁
      have hφ_y : φ (CanonicalAmalgam.inrRest y) = (CanonicalAmalgam.inl y.1 : D') := by
        change (CanonicalAmalgam.swap hA₁.isGated hA₂.isGated e) (CanonicalAmalgam.inrRest y) = _
        rfl
      have hS' : φ '' S ∈ D'.distinguished := (φ.image_mem_distinguished_iff S).mpr hS
      have hy_not' : (CanonicalAmalgam.inl y.1 : D') ∉ φ '' S := by
        rw [← hφ_y]; intro ⟨z, hz, hzEq⟩; exact hwS (φ.injective hzEq ▸ hz)
      have hg' : IsGate (φ '' S) (CanonicalAmalgam.inl y.1 : D') (φ g) := by
        rw [← hφ_y]; exact hg.map_isometryEquiv φ.toIsometryEquiv
      have hsing' := intervalBranchInv_canonicalAmalgam_gate_left hδ hP_A hP₂ hP₁ i₂ i₁ hA₂ hA₁
        hS' hy_not' hg'
      rw [← Set.image_singleton, φ.image_mem_distinguished_iff] at hsing'
      exact hsing'

private def IntervalDenseInv (M : MarkedMetricSpace.{0}) : Prop :=
  ∀ y : M, ∀ ε > 0, ∃ d : M, ({d} : Set M) ∈ M.distinguished ∧ dist y d < ε

private lemma intervalDenseInv_restrict {M : MarkedMetricSpace.{0}} {δ : ℝ}
    (hdc : ∀ T ∈ M.distinguished, IsDeltaClosed (X := M) δ T)
    (hInv : IntervalBranchInv M) (hDense : IntervalDenseInv M)
    (S : Set M) (hS : S ∈ M.distinguished) : IntervalDenseInv (M.restrict S hS) := by
  intro y ε hε
  by_cases hy_sing : ({y.1} : Set M) ∈ M.distinguished
  · exact ⟨y, by
      let yS : S := y
      change ((↑) : S → M) '' ({yS} : Set S) ∈ M.distinguished
      rw [Set.image_singleton]; exact hy_sing, by simpa only [dist_self] using hε⟩
  · obtain ⟨d, hd_sing, hd_lt⟩ := hDense y.1 ε hε
    by_cases hdS : d ∈ S
    · exact ⟨⟨d, hdS⟩, by
        let dS : S := ⟨d, hdS⟩
        change ((↑) : S → M) '' ({dS} : Set S) ∈ M.distinguished
        rw [Set.image_singleton]; exact hd_sing, hd_lt⟩
    · let g := gate S (hdc S hS).isGated d
      have hgS : g ∈ S := gate_mem S (hdc S hS).isGated d
      have hg_sing : ({g} : Set M) ∈ M.distinguished :=
        hInv.2 S hS d hdS g (isGate_gate S (hdc S hS).isGated d)
      have hg_le : dist y.1 g ≤ dist y.1 d := by
        rw [dist_comm y.1 d, dist_eq_dist_gate_add S (hdc S hS).isGated d y.2, dist_comm y.1 g]
        linarith [dist_nonneg (x := d) (y := g)]
      exact ⟨⟨g, hgS⟩, by
        let gS : S := ⟨g, hgS⟩
        change ((↑) : S → M) '' ({gS} : Set S) ∈ M.distinguished
        rw [Set.image_singleton]; exact hg_sing, hg_le.trans_lt hd_lt⟩

private lemma intervalDenseInv_iso {M N : MarkedMetricSpace.{0}}
    (hDense : IntervalDenseInv N) (φ : MarkedMetricIso M N) : IntervalDenseInv M := by
  intro y ε hε
  obtain ⟨d, hd_sing, hd_lt⟩ := hDense (φ y) ε hε
  refine ⟨φ.symm d, ?_, ?_⟩
  · rw [← φ.image_mem_distinguished_iff, Set.image_singleton, φ.apply_symm_apply]
    exact hd_sing
  · rw [← φ.dist_eq, φ.apply_symm_apply]
    exact hd_lt

private lemma intervalDenseInv_canonicalAmalgam {δ : ℝ} (hδ : 0 ≤ δ)
    {A B₁ B₂ : MarkedMetricSpace.{0}}
    (hD₁ : IntervalDenseInv B₁) (hD₂ : IntervalDenseInv B₂)
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂)
    (hA₁ : IsDeltaClosed δ (Set.range i₁)) (hA₂ : IsDeltaClosed δ (Set.range i₂)) :
    IntervalDenseInv (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂) := by
  let D := canonicalAmalgamMarked i₁ i₂ hA₁ hA₂
  let e := canonicalAmalgamBridge i₁ i₂
  let inl : B₁ → D := CanonicalAmalgam.inl
  let inr : B₂ → D := CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e
  intro z ε hε
  cases z with
  | inl x =>
    by_cases hxA : x ∈ Set.range i₁
    · obtain ⟨a₀, rfl⟩ := hxA
      by_cases ha₀_sing : ({a₀} : Set A) ∈ A.distinguished
      · refine ⟨CanonicalAmalgam.inl (i₁ a₀), ?_, by
          change dist (CanonicalAmalgam.inl (i₁ a₀) : D) (CanonicalAmalgam.inl (i₁ a₀)) < ε
          rwa [dist_self]⟩
        change ({(CanonicalAmalgam.inl (i₁ a₀) : D)} : Set D) ∈ D.distinguished
        rw [show ({(CanonicalAmalgam.inl (i₁ a₀) : D)} : Set D) =
            {CanonicalAmalgam.inl (i₁ a₀)} from rfl,
          singleton_mem_canonicalAmalgam_inl_iff i₁ i₂ hA₁ hA₂ hδ]
        have hi₁_sing : ({i₁ a₀} : Set B₁) ∈ B₁.distinguished := by
          have h := (i₁.image_mem_distinguished_iff {a₀}).mpr ha₀_sing
          rwa [Set.image_singleton] at h
        refine ⟨hi₁_sing, fun a ha ↦ ?_⟩
        obtain rfl : a = a₀ := i₁.injective ha
        exact (singleton_mem_of_singleton_mem_base i₁ i₂ a).mp hi₁_sing
      · obtain ⟨d, hd_sing, hd_lt⟩ := hD₁ (i₁ a₀) ε hε
        by_cases hdA : d ∈ Set.range i₁
        · obtain ⟨a₁, rfl⟩ := hdA
          have h12 : ({a₁} : Set A) ∈ A.distinguished := by
            have h := (i₁.image_mem_distinguished_iff {a₁}).mp
              (by rwa [Set.image_singleton])
            exact h
          have h2 : ({i₂ a₁} : Set B₂) ∈ B₂.distinguished := by
            have h := (i₂.image_mem_distinguished_iff {a₁}).mpr h12
            rwa [Set.image_singleton] at h
          refine ⟨CanonicalAmalgam.inl (i₁ a₁), ?_, hd_lt⟩
          change ({(CanonicalAmalgam.inl (i₁ a₁) : D)} : Set D) ∈ D.distinguished
          rw [show ({(CanonicalAmalgam.inl (i₁ a₁) : D)} : Set D) =
              {CanonicalAmalgam.inl (i₁ a₁)} from rfl,
            singleton_mem_canonicalAmalgam_inl_iff i₁ i₂ hA₁ hA₂ hδ]
          exact ⟨hd_sing, fun a ha ↦ by obtain rfl : a = a₁ := i₁.injective ha; exact h2⟩
        · refine ⟨CanonicalAmalgam.inl d, ?_, hd_lt⟩
          change ({(CanonicalAmalgam.inl d : D)} : Set D) ∈ D.distinguished
          rw [show ({(CanonicalAmalgam.inl d : D)} : Set D) =
              {CanonicalAmalgam.inl d} from rfl,
            singleton_mem_canonicalAmalgam_inl_iff i₁ i₂ hA₁ hA₂ hδ]
          exact ⟨hd_sing, fun a ha ↦ False.elim (hdA ⟨a, ha⟩)⟩
    · let gx := gate (Set.range i₁) hA₁.isGated x
      have hgx_pos : 0 < dist x gx :=
        dist_pos.mpr fun h ↦ hxA (h ▸ gate_mem (Set.range i₁) hA₁.isGated x)
      obtain ⟨d, hd_sing, hd_lt⟩ := hD₁ x (min ε (dist x gx)) (lt_min hε hgx_pos)
      have hd_not_A : d ∉ Set.range i₁ := fun ⟨a, ha⟩ ↦ by
        have hle := dist_gate_le (Set.range i₁) hA₁.isGated x ⟨a, ha⟩
        linarith [hd_lt, min_le_right ε (dist x gx)]
      refine ⟨CanonicalAmalgam.inl d, ?_, hd_lt.trans_le (min_le_left _ _)⟩
      change ({(CanonicalAmalgam.inl d : D)} : Set D) ∈ D.distinguished
      rw [show ({(CanonicalAmalgam.inl d : D)} : Set D) =
          {CanonicalAmalgam.inl d} from rfl,
        singleton_mem_canonicalAmalgam_inl_iff i₁ i₂ hA₁ hA₂ hδ]
      exact ⟨hd_sing, fun a ha ↦ False.elim (hd_not_A ⟨a, ha⟩)⟩
  | inrRest y =>
    let gy := gate (Set.range i₂) hA₂.isGated y.1
    have hgy_pos : 0 < dist y.1 gy :=
      dist_pos.mpr fun h ↦ y.2 (h ▸ gate_mem (Set.range i₂) hA₂.isGated y.1)
    obtain ⟨d, hd_sing, hd_lt⟩ := hD₂ y.1 (min ε (dist y.1 gy)) (lt_min hε hgy_pos)
    have hd_not_A : d ∉ Set.range i₂ := fun ⟨a, ha⟩ ↦ by
      have hle := dist_gate_le (Set.range i₂) hA₂.isGated y.1 ⟨a, ha⟩
      linarith [hd_lt, min_le_right ε (dist y.1 gy)]
    refine ⟨CanonicalAmalgam.inrRest ⟨d, hd_not_A⟩, ?_, ?_⟩
    · change ({(CanonicalAmalgam.inrRest ⟨d, hd_not_A⟩ : D)} : Set D) ∈ D.distinguished
      rw [show ({(CanonicalAmalgam.inrRest ⟨d, hd_not_A⟩ : D)} : Set D) =
          {CanonicalAmalgam.inrRest ⟨d, hd_not_A⟩} from rfl,
        singleton_mem_canonicalAmalgam_inrRest_iff i₁ i₂ hA₁ hA₂ hδ]
      exact hd_sing
    · change dist (CanonicalAmalgam.inrRest y : D) (CanonicalAmalgam.inrRest ⟨d, hd_not_A⟩) < ε
      rw [← CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated e y.2,
        ← CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated e hd_not_A,
        CanonicalAmalgam.dist_inr_inr]
      exact hd_lt.trans_le (min_le_left _ _)

private lemma intervalBranchAndDense_markedDeltaClosureClass {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ M ∈ markedDeltaClosureClass δ {realRationalIntervalMarkedSpace},
      IntervalBranchInv M ∧ IntervalDenseInv M := by
  let hC₀ := isMarkedDeltaClass_realRationalInterval hδ
  intro M hM
  refine markedDeltaClosureClass_induction
    (P := fun M ↦ IntervalBranchInv M ∧ IntervalDenseInv M) hC₀
    (by
      rintro _ rfl
      refine ⟨intervalBranchInv_realRationalInterval, fun y ε hε ↦ ?_⟩
      let yR : ℝ := y
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show yR - ε < yR by linarith)
      refine ⟨(q : ℝ), singleton_mem_realRationalIntervalMarkedSpace_iff.mpr ⟨q, rfl⟩, ?_⟩
      change dist yR (q : ℝ) < ε
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq2)]
      linarith)
    (fun {M} hdc hPM S hS ↦
      ⟨intervalBranchInv_restrict hPM.1 S hS,
        intervalDenseInv_restrict hdc hPM.1 hPM.2 S hS⟩)
    (fun {A B₁ B₂} _ _ _ _ hPA hPB₁ hPB₂ i₁ i₂ hA₁ hA₂ ↦
      ⟨intervalBranchInv_canonicalAmalgam hδ hPA.1 hPB₁.1 hPB₂.1 i₁ i₂ hA₁ hA₂,
        intervalDenseInv_canonicalAmalgam hδ hPB₁.2 hPB₂.2 i₁ i₂ hA₁ hA₂⟩)
    (fun {M N} hPN φ ↦ ⟨intervalBranchInv_iso hPN.1 φ, intervalDenseInv_iso hPN.2 φ⟩)
    hM

/-- **Exact branching characterization of `realIntervalHyperbolicLimit hδ`
(`\label{ex: dense set}` (iii))**: a point `c` is a metric tripod center (`IsMetricTripodCenter c`)
if and only if `{c}` is distinguished in `realIntervalHyperbolicLimit hδ`. -/
theorem isMetricTripodCenter_realIntervalHyperbolicLimit_iff {δ : ℝ} (hδ : 0 ≤ δ)
    (c : realIntervalHyperbolicLimit hδ) :
    IsMetricTripodCenter c ↔
      ({c} : Set (realIntervalHyperbolicLimit hδ)) ∈
        (realIntervalHyperbolicLimit hδ).distinguished := by
  let hC₀ := isMarkedDeltaClass_realRationalInterval hδ
  let H := realIntervalHyperbolicLimit hδ
  have hH : IsMarkedFraisseLimit (markedDeltaClosureClass δ {realRationalIntervalMarkedSpace}) H :=
    (exists_markedHyperbolicLimit_of_markedDeltaClass hC₀).1
  constructor
  · rintro ⟨x, y, z, hxc, hyc, hzc, hxy, hyz, hxz⟩
    obtain ⟨chain, hcm, hmono, hunion, -⟩ := hH.cofinal
    obtain ⟨nx, hnx⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x)
    obtain ⟨ny, hny⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ y)
    obtain ⟨nz, hnz⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ z)
    obtain ⟨nc, hnc⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ c)
    let N := max (max nx ny) (max nz nc)
    have hxcN : x ∈ chain N := hmono ((le_max_left nx ny).trans (le_max_left _ _)) hnx
    have hycN : y ∈ chain N := hmono ((le_max_right nx ny).trans (le_max_left _ _)) hny
    have hzcN : z ∈ chain N := hmono ((le_max_left nz nc).trans (le_max_right _ _)) hnz
    have hccN : c ∈ chain N := hmono ((le_max_right nz nc).trans (le_max_right _ _)) hnc
    obtain ⟨A, hA, ⟨φ⟩⟩ := hH.age (chain N) (hcm N)
    have hInv := (intervalBranchAndDense_markedDeltaClosureClass hδ A hA).1
    have hInvR := intervalBranchInv_iso hInv φ
    have hc_trip : IsMetricTripodCenter (⟨c, hccN⟩ : H.restrict (chain N) (hcm N)) :=
      ⟨⟨x, hxcN⟩, ⟨y, hycN⟩, ⟨z, hzcN⟩, hxc, hyc, hzc, hxy, hyz, hxz⟩
    let cS : chain N := ⟨c, hccN⟩
    have hcR := hInvR.1 ⟨c, hccN⟩ hc_trip
    change ((↑) : chain N → H) '' ({cS} : Set (chain N)) ∈ H.distinguished at hcR
    rwa [Set.image_singleton] at hcR
  · intro hc
    obtain ⟨f, hf0, hfsep⟩ := exists_infinite_spokes_markedHyperbolicLimit hC₀
      (realRationalInterval_mem_closure hδ) zero_mem_realRationalInterval_distinguished hc
    let z₀ : realRationalIntervalMarkedSpace := (0 : ℝ)
    let o₁ : realRationalIntervalMarkedSpace := (1 : ℝ)
    have h01 : (0 : ℝ) < dist o₁ z₀ := by
      change 0 < dist (1 : ℝ) 0; norm_num [Real.dist_eq]
    have hsep' : ∀ m n, m ≠ n →
        dist (f m o₁) (f n o₁) = dist (f m o₁) c + dist c (f n o₁) := fun m n hmn ↦ by
      have hs := hfsep m n hmn o₁ o₁
      have hm : dist (f m o₁) c = dist o₁ z₀ := by
        rw [← hf0 m]
        exact (f m).dist_eq o₁ z₀
      have hn : dist c (f n o₁) = dist z₀ o₁ := by
        rw [← hf0 n]
        exact (f n).dist_eq z₀ o₁
      rw [hm, hn]; exact hs
    refine ⟨f 0 o₁, f 1 o₁, f 2 o₁, ?_, ?_, ?_,
        hsep' 0 1 (by decide), hsep' 1 2 (by decide), hsep' 0 2 (by decide)⟩
    · change 0 < dist (f 0 o₁) c; rw [← hf0 0, (f 0).dist_eq o₁ z₀]; exact h01
    · change 0 < dist (f 1 o₁) c; rw [← hf0 1, (f 1).dist_eq o₁ z₀]; exact h01
    · change 0 < dist (f 2 o₁) c; rw [← hf0 2, (f 2).dist_eq o₁ z₀]; exact h01

/-- Along any marked embedding `f : realRationalIntervalMarkedSpace → H`, a point `f x` is a
metric tripod center iff `x` is rational. -/
theorem isMetricTripodCenter_realRationalIntervalEmb_iff {δ : ℝ} (hδ : 0 ≤ δ)
    (f : MarkedMetricEmb realRationalIntervalMarkedSpace (realIntervalHyperbolicLimit hδ))
    (x : ℝ) :
    IsMetricTripodCenter (f x) ↔ ∃ q : ℚ, x = (q : ℝ) := by
  let xM : realRationalIntervalMarkedSpace := x
  have hEq : ({f x} : Set (realIntervalHyperbolicLimit hδ)) = f '' ({xM} : Set _) :=
    Set.image_singleton.symm
  rw [isMetricTripodCenter_realIntervalHyperbolicLimit_iff hδ (f x), hEq,
    f.image_mem_distinguished_iff]
  exact singleton_mem_realRationalIntervalMarkedSpace_iff

/-- Every embedded real line in `realIntervalHyperbolicLimit hδ` contains uncountably many
non-branching points (for instance, `f √2`). -/
theorem exists_not_isMetricTripodCenter_realIntervalHyperbolicLimit {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ x : realIntervalHyperbolicLimit hδ, ¬ IsMetricTripodCenter x := by
  let hC₀ := isMarkedDeltaClass_realRationalInterval hδ
  obtain ⟨f⟩ := (exists_markedHyperbolicLimit_of_markedDeltaClass hC₀).2.2.2.1
    realRationalIntervalMarkedSpace rfl
  refine ⟨f (Real.sqrt 2), fun h ↦ ?_⟩
  obtain ⟨q, hq⟩ := (isMetricTripodCenter_realRationalIntervalEmb_iff hδ f (Real.sqrt 2)).mp h
  exact irrational_sqrt_two ⟨q, hq.symm⟩

/-- **Example (`\label{ex: dense set}` (iii)), full structural summary**:
for every $\delta \ge 0$, `H := realIntervalHyperbolicLimit hδ` is an uncountable metric
$\mathbb{R}$-tree (`IsRealTree H`) whose branching points `D := {c : H | {c} ∈ H.distinguished}`
form a countably infinite dense subset of `H`, with `IsMetricTripodCenter c ↔ c ∈ D`, and such
that at every `c ∈ D` there exist countably infinitely many marked embeddings of
`realRationalIntervalMarkedSpace` glued orthogonally at `c`. -/
theorem realIntervalHyperbolicLimit_branching_summary {δ : ℝ} (hδ : 0 ≤ δ) :
    let H := realIntervalHyperbolicLimit hδ
    let D : Set H := {c : H | ({c} : Set H) ∈ H.distinguished}
    IsRealTree H ∧ ¬ Countable H ∧ Countable D ∧ Infinite D ∧ Dense D ∧
      (∀ c : H, IsMetricTripodCenter c ↔ c ∈ D) ∧
      (∀ c ∈ D, ∃ f : ℕ → MarkedMetricEmb realRationalIntervalMarkedSpace H,
        (∀ n, f n (0 : ℝ) = c) ∧
        ∀ m n, m ≠ n → ∀ u v : ℝ, dist (f m u) (f n v) = |u| + |v|) := by
  let hC₀ := isMarkedDeltaClass_realRationalInterval hδ
  let H := realIntervalHyperbolicLimit hδ
  let D : Set H := {c : H | ({c} : Set H) ∈ H.distinguished}
  have hH : IsMarkedFraisseLimit (markedDeltaClosureClass δ {realRationalIntervalMarkedSpace}) H :=
    (exists_markedHyperbolicLimit_of_markedDeltaClass hC₀).1
  have hcntD : Countable D := by
    have hinj : Injective (fun c : D ↦ (⟨{c.1}, c.2⟩ : H.distinguished)) :=
      fun c₁ c₂ h ↦ Subtype.ext (Set.singleton_injective (congrArg Subtype.val h))
    have _ : Countable H.distinguished := Set.countable_coe_iff.mpr H.countable_distinguished
    exact hinj.countable
  have hbasic := realIntervalHyperbolicLimit_basic_properties hδ
  obtain ⟨chain, hcm, hmono, hunion, -⟩ := hH.cofinal
  have hD_inf : Infinite D := by
    obtain ⟨f₀⟩ := (exists_markedHyperbolicLimit_of_markedDeltaClass hC₀).2.2.2.1
      realRationalIntervalMarkedSpace rfl
    have hinj : Injective (fun q : ℚ ↦ (⟨f₀ (q : ℝ), by
        let qM : realRationalIntervalMarkedSpace := (q : ℝ)
        have hEq : ({f₀ qM} : Set H) = f₀ '' ({qM} : Set _) := Set.image_singleton.symm
        change ({f₀ qM} : Set H) ∈ H.distinguished
        have himg : f₀ '' ({qM} : Set realRationalIntervalMarkedSpace) ∈ H.distinguished :=
          (f₀.image_mem_distinguished_iff {qM}).mpr
            (singleton_mem_realRationalIntervalMarkedSpace_iff.mpr ⟨q, rfl⟩)
        exact hEq ▸ himg⟩ : D)) := by
      intro q₁ q₂ h
      let qM₁ : realRationalIntervalMarkedSpace := (q₁ : ℝ)
      let qM₂ : realRationalIntervalMarkedSpace := (q₂ : ℝ)
      have h1 : f₀ qM₁ = f₀ qM₂ := congrArg Subtype.val h
      have h2 : (q₁ : ℝ) = (q₂ : ℝ) := f₀.injective h1
      exact Rat.cast_injective h2
    exact Infinite.of_injective _ hinj
  have hD_dense : Dense D := by
    rw [Metric.dense_iff]
    intro x r hr
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x)
    obtain ⟨A, hA, ⟨φ⟩⟩ := hH.age (chain n) (hcm n)
    obtain ⟨d, hd_sing, hd_lt⟩ :=
      (intervalBranchAndDense_markedDeltaClosureClass hδ A hA).2 (φ ⟨x, hn⟩) r hr
    let c : H := (φ.symm d).1
    have hc_dist : c ∈ D := by
      have hc' : ({φ.symm d} : Set (H.restrict (chain n) (hcm n))) ∈
          (H.restrict (chain n) (hcm n)).distinguished := by
        rw [← φ.image_mem_distinguished_iff, Set.image_singleton, φ.apply_symm_apply]
        exact hd_sing
      have hEq : ((↑) : chain n → H) '' ({(φ.symm d : chain n)} : Set (chain n)) = {c} :=
        Set.image_singleton
      change ({c} : Set H) ∈ H.distinguished
      rw [← hEq]; exact hc'
    refine ⟨c, ?_, hc_dist⟩
    rw [Metric.mem_ball, dist_comm]
    let xR : H.restrict (chain n) (hcm n) := ⟨x, hn⟩
    change dist xR (φ.symm d) < r
    rw [← φ.dist_eq xR (φ.symm d), φ.apply_symm_apply]
    exact hd_lt
  refine ⟨isRealTree_realIntervalHyperbolicLimit hδ, hbasic.2.2.2, hcntD, hD_inf, hD_dense,
    fun c ↦ isMetricTripodCenter_realIntervalHyperbolicLimit_iff hδ c, fun c hc ↦ ?_⟩
  obtain ⟨f, hf0, hfsep⟩ := exists_infinite_spokes_markedHyperbolicLimit hC₀
    (realRationalInterval_mem_closure hδ) zero_mem_realRationalInterval_distinguished hc
  refine ⟨f, hf0, fun m n hmn u v ↦ ?_⟩
  have hs := hfsep m n hmn u v
  change dist ((f m) u) ((f n) v) = dist (u : ℝ) 0 + dist (0 : ℝ) v at hs
  rw [Real.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_neg] at hs
  exact hs

end BranchingCharacterization

end Papers.arxiv_2502_14813
