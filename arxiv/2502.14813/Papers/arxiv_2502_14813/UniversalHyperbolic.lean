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

public import Papers.arxiv_2502_14813.MarkedDeltaClass
public import Papers.arxiv_2502_14813.MetricAmalgamation

/-!
# The Universal Rational-Distance $\delta$-Hyperbolic Space $\mathbb{H}_\delta$

Formalizes Corollary 3.15 of Katrin Tent, *On
universal-homogeneous hyperbolic graphs and spaces and their isometry groups* (`arXiv:2502.14813`),
constructing $\mathbb{H}_\delta$ (`universalHyperbolicSpace δ hδ`) as the marked Fraïssé limit of
finite rational-distance Gromov $\delta$-hyperbolic metric spaces with all $\delta$-closed
subsets distinguished, and establishing its countability, rational distances,
$\delta$-hyperbolicity, universality, homogeneity for finite $\delta$-closed subspaces, strong
one-step extension, and uniqueness up to isometry.

## Main declarations

- `mkFiniteDeltaClosedMarkedSpace`, `finiteRatDistDeltaHyperbolicMarkedClass`,
  `isMarkedFraisse_finiteRatDistDeltaHyperbolicMarkedClass`
- `universalHyperbolicSpace`, `isMarkedFraisseLimit_universalHyperbolicSpace`,
  `isDeltaHyperbolic_universalHyperbolicSpace`, `countable_universalHyperbolicSpace`,
  `nonempty_universalHyperbolicSpace`, `hasRatDist_universalHyperbolicSpace`
- `mem_distinguished_universalHyperbolicSpace_iff`,
  `isometryEquiv_extends_universalHyperbolicSpace`, `universal_universalHyperbolicSpace`,
  `exists_strong_extension_universalHyperbolicSpace`, `exists_deltaClosed_pair_of_rat`,
  `unique_universalHyperbolicSpace`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{cor: finite hyperbolic class}`.

## Formalization Notes

The passing remark at `hyperbolicUrysohn.tex:501` that $\mathbb{H}_\delta$ is discrete does not
hold because every positive rational distance is realized at every point
(`exists_deltaClosed_pair_of_rat`); this is proved in `IsometryForest.lean` and logged in
`README.md#formalization-notes`.
-/

public section

open Function Metric Set

namespace Papers.arxiv_2502_14813

universe u

section UniversalHyperbolicSpace

/-- Equip a finite metric space `X` in universe `u` with all $\delta$-closed subsets as
distinguished subsets. -/
@[expose] noncomputable def mkFiniteDeltaClosedMarkedSpace (X : Type u) [MetricSpace X] [Finite X]
    (δ : ℝ) : MarkedMetricSpace.{u} where
  carrier := X
  metricSpace := inferInstance
  distinguished := {S : Set X | IsDeltaClosed δ S}
  countable_distinguished := Set.to_countable _
  inter_mem _ _ h1 h2 hne := h1.inter h2 hne

@[simp, grind =]
lemma mem_mkFiniteDeltaClosedMarkedSpace_distinguished {X : Type u} [MetricSpace X] [Finite X]
    {δ : ℝ} {S : Set X} :
    S ∈ (mkFiniteDeltaClosedMarkedSpace.{u} X δ).distinguished ↔ IsDeltaClosed δ S := Iff.rfl

/-- The marked class $\mathcal{C}_\delta$ of finite nonempty Gromov $\delta$-hyperbolic metric
spaces in universe `u` with rational distances, equipped with all $\delta$-closed subsets as
distinguished subspaces. -/
@[expose] def finiteRatDistDeltaHyperbolicMarkedClass (δ : ℝ) : Set MarkedMetricSpace.{u} :=
  {M : MarkedMetricSpace.{u} |
    Finite M ∧ Nonempty M ∧ Metric.IsDeltaHyperbolic M δ ∧ HasRatDist M ∧
      M.distinguished = {S : Set M | IsDeltaClosed δ S}}

lemma finiteRatDistDeltaHyperbolicMarkedClass_def (δ : ℝ) :
    finiteRatDistDeltaHyperbolicMarkedClass.{u} δ =
      {M : MarkedMetricSpace.{u} |
        Finite M ∧ Nonempty M ∧ Metric.IsDeltaHyperbolic M δ ∧ HasRatDist M ∧
          M.distinguished = {S : Set M | IsDeltaClosed δ S}} := rfl

@[simp, grind =]
lemma mem_finiteRatDistDeltaHyperbolicMarkedClass_iff {δ : ℝ}
    {M : MarkedMetricSpace.{u}} :
    M ∈ finiteRatDistDeltaHyperbolicMarkedClass.{u} δ ↔
      Finite M ∧ Nonempty M ∧ Metric.IsDeltaHyperbolic M δ ∧ HasRatDist M ∧
        M.distinguished = {S : Set M | IsDeltaClosed δ S} := Iff.rfl

private def deltaClosedIso0 {M N : MarkedMetricSpace.{u}} {δ : ℝ}
    (hM : M.distinguished = {S : Set M | IsDeltaClosed δ S})
    (hN : N.distinguished = {T : Set N | IsDeltaClosed δ T})
    (e : M ≃ᵢ N) : MarkedMetricIso M N where
  toIsometryEquiv := e
  map_distinguished_iff S := by
    rw [hM, hN, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    exact isDeltaClosed_image_isometryEquiv_iff e

private def deltaClosedEmb0 {M N : MarkedMetricSpace.{u}} {δ : ℝ}
    (hM : M.distinguished = {S : Set M | IsDeltaClosed δ S})
    (hN : N.distinguished = {T : Set N | IsDeltaClosed δ T})
    (f : M → N) (hf : Isometry f) (hrange : IsDeltaClosed δ (Set.range f)) :
    MarkedMetricEmb M N where
  toFun := f
  isometry' := hf
  range_mem := hN ▸ hrange
  image_mem_iff S := by
    rw [hM, hN, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    exact ⟨isDeltaClosed_of_image_isometry hf, isDeltaClosed_image_of_isometry hf hrange⟩

private lemma ratFinDist_essentiallyCountable (δ : ℝ) :
    MarkedMetricClass.IsEssentiallyCountable
      (finiteRatDistDeltaHyperbolicMarkedClass.{u} δ) := by
  classical
  let raw := Σ n : ℕ, (Fin n → Fin n → ℚ)
  let mkMetric : (n : ℕ) → (d : Fin n → Fin n → ℚ) →
      (∀ i, d i i = 0) → (∀ i j, d i j = d j i) →
      (∀ i j k, d i k ≤ d i j + d j k) → (∀ i j, d i j = 0 → i = j) →
      MetricSpace (ULift.{u} (Fin n)) := fun _ d h0 hc ht heq ↦
    { dist := fun i j ↦ (d i.down j.down : ℝ)
      dist_self := fun i ↦ by simp [h0 i.down]
      dist_comm := fun i j ↦ by simp [hc i.down j.down]
      dist_triangle := fun i j k ↦ by exact_mod_cast ht i.down j.down k.down
      eq_of_dist_eq_zero := fun {i j} h ↦ ULift.ext (heq i.down j.down (by exact_mod_cast h)) }
  let Valid := {p : raw // Nonempty (ULift.{u} (Fin p.1)) ∧
    ∃ (h0 : ∀ i, p.2 i i = 0) (hc : ∀ i j, p.2 i j = p.2 j i)
      (ht : ∀ i j k, p.2 i k ≤ p.2 i j + p.2 j k)
      (heq : ∀ i j, p.2 i j = 0 → i = j),
      @Metric.IsDeltaHyperbolic (ULift.{u} (Fin p.1))
        (mkMetric p.1 p.2 h0 hc ht heq).toPseudoMetricSpace δ}
  have _ : Countable raw := inferInstance
  have _ : Countable Valid := Subtype.countable
  let rep : Valid → MarkedMetricSpace.{u} := fun v ↦
    let _ : MetricSpace (ULift.{u} (Fin v.1.1)) :=
      mkMetric v.1.1 v.1.2 v.2.2.choose v.2.2.choose_spec.choose
        v.2.2.choose_spec.choose_spec.choose v.2.2.choose_spec.choose_spec.choose_spec.choose
    mkFiniteDeltaClosedMarkedSpace.{u} (ULift.{u} (Fin v.1.1)) δ
  refine ⟨Set.range rep, ?_, Set.countable_range rep, ?_⟩
  · rintro _ ⟨v, rfl⟩
    let _ : MetricSpace (ULift.{u} (Fin v.1.1)) :=
      mkMetric v.1.1 v.1.2 v.2.2.choose v.2.2.choose_spec.choose
        v.2.2.choose_spec.choose_spec.choose v.2.2.choose_spec.choose_spec.choose_spec.choose
    exact ⟨inferInstanceAs (Finite (ULift.{u} (Fin v.1.1))), v.2.1,
      v.2.2.choose_spec.choose_spec.choose_spec.choose_spec,
      fun i j ↦ ⟨v.1.2 i.down j.down, rfl⟩, rfl⟩
  · rintro M ⟨hfin, hne, hhyp, hrat, hdist⟩
    have _ : Finite M := hfin; have _ : Nonempty M := hne; have _ : Fintype M := Fintype.ofFinite M
    let n := Fintype.card M
    let e : M ≃ ULift.{u} (Fin n) := (Fintype.equivFin M).trans Equiv.ulift.symm
    let d : Fin n → Fin n → ℚ :=
      fun i j ↦ (hrat (e.symm (ULift.up i)) (e.symm (ULift.up j))).choose
    have hd : ∀ i j, (d i j : ℝ) = dist (e.symm (ULift.up i)) (e.symm (ULift.up j)) :=
      fun i j ↦ (hrat (e.symm (ULift.up i)) (e.symm (ULift.up j))).choose_spec.symm
    have h0 : ∀ i, d i i = 0 := fun i ↦ by exact_mod_cast (hd i i).trans (dist_self _)
    have hc : ∀ i j, d i j = d j i := fun i j ↦ by
      exact_mod_cast (hd i j).trans ((dist_comm _ _).trans (hd j i).symm)
    have ht : ∀ i j k, d i k ≤ d i j + d j k := fun i j k ↦ by
      have := dist_triangle (e.symm (ULift.up i)) (e.symm (ULift.up j)) (e.symm (ULift.up k))
      rw [← hd i k, ← hd i j, ← hd j k] at this; exact_mod_cast this
    have heq : ∀ i j, d i j = 0 → i = j := fun i j hij ↦ by
      have h' : dist (e.symm (ULift.up i)) (e.symm (ULift.up j)) = 0 := by
        rw [← hd i j, hij, Rat.cast_zero]
      exact ULift.up.inj (e.symm.injective (eq_of_dist_eq_zero h'))
    let _ : MetricSpace (ULift.{u} (Fin n)) := mkMetric n d h0 hc ht heq
    have hiso_fin : M ≃ᵢ ULift.{u} (Fin n) :=
      { toEquiv := e
        isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
          change (d (e x).down (e y).down : ℝ) = dist x y
          rw [hd, ULift.up_down, ULift.up_down, e.symm_apply_apply, e.symm_apply_apply] }
    have hhyp' : Metric.IsDeltaHyperbolic (ULift.{u} (Fin n)) δ :=
      hiso_fin.symm.isometry.isDeltaHyperbolic hhyp
    let v : Valid := ⟨⟨n, d⟩, ⟨e (Classical.arbitrary M)⟩, h0, hc, ht, heq, hhyp'⟩
    let _ : MetricSpace (rep v) := (rep v).metricSpace
    have hiso_rep : M ≃ᵢ rep v :=
      { toEquiv := e
        isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
          change (v.1.2 (e x).down (e y).down : ℝ) = dist x y
          rw [hd, ULift.up_down, ULift.up_down, e.symm_apply_apply, e.symm_apply_apply] }
    exact ⟨rep v, ⟨v, rfl⟩, ⟨deltaClosedIso0 hdist rfl hiso_rep⟩⟩

private noncomputable def amalgamFinRatSpace {B₁ B₂ : Type u} [Finite B₁] [Finite B₂]
    [MetricSpace B₁] [MetricSpace B₂] {A₁ : Set B₁} {A₂ : Set B₂}
    (hA₁ : Metric.IsGated A₁) (hA₂ : Metric.IsGated A₂) (e : A₁ ≃ᵢ A₂) (δ : ℝ) :
    MarkedMetricSpace.{u} where
  carrier := CanonicalAmalgam hA₁ hA₂ e
  metricSpace := inferInstance
  distinguished := {S : Set (CanonicalAmalgam hA₁ hA₂ e) | IsDeltaClosed δ S}
  countable_distinguished := Set.to_countable _
  inter_mem _ _ h1 h2 hne := h1.inter h2 hne

/-- For every $\delta \ge 0$, `finiteRatDistDeltaHyperbolicMarkedClass.{u} δ` is a marked Fraïssé
class. -/
theorem isMarkedFraisse_finiteRatDistDeltaHyperbolicMarkedClass {δ : ℝ} (hδ : 0 ≤ δ) :
    IsMarkedFraisse (finiteRatDistDeltaHyperbolicMarkedClass.{u} δ) := by
  classical
  refine IsMarkedFraisse.of_finite ?_ ?_
    (ratFinDist_essentiallyCountable.{u} δ) (fun M hM ↦ hM.1) ?_ ?_ ?_
  · have hhyp : Metric.IsDeltaHyperbolic (ULift.{u} PUnit) δ :=
      Metric.isDeltaHyperbolic_of_diam_le hδ
        fun x y ↦ by rw [Subsingleton.elim x y, dist_self]; exact hδ
    refine ⟨mkFiniteDeltaClosedMarkedSpace.{u} (ULift.{u} PUnit) δ,
      inferInstanceAs (Finite (ULift.{u} PUnit)), ⟨ULift.up PUnit.unit⟩, hhyp, fun x y ↦ ⟨0, ?_⟩,
      rfl⟩
    have hxy : x = y := Subsingleton.elim (α := ULift.{u} PUnit) x y
    rw [hxy, dist_self, Rat.cast_zero]
  · rintro M ⟨_, _, _, _, hdist⟩; rw [hdist]; exact isDeltaClosed_univ δ
  · rintro M ⟨hfin, -, hhyp, hrat, hdist⟩ S hS
    have hS_dc : IsDeltaClosed δ S := by rwa [hdist] at hS
    have _ : Finite M := hfin
    have hsub_dist : (M.restrict S hS).distinguished =
        {T : Set (M.restrict S hS) | IsDeltaClosed δ T} := by
      ext T
      change ((↑) : S → M) '' T ∈ M.distinguished ↔ IsDeltaClosed δ T
      rw [hdist, Set.mem_ofPred_eq]
      have hRange : IsDeltaClosed δ (Set.range ((↑) : S → M)) := by
        simpa only [Subtype.range_coe] using hS_dc
      exact ⟨isDeltaClosed_of_image_isometry isometry_subtype_coe,
        isDeltaClosed_image_of_isometry isometry_subtype_coe hRange⟩
    exact ⟨M.restrict S hS, ⟨inferInstanceAs (Finite S), hS_dc.nonempty.to_subtype,
      hhyp.subtype S, hrat.subtype S, hsub_dist⟩, ⟨MarkedMetricIso.refl _⟩⟩
  · rintro A ⟨hfinA, hneA, hhypA, hratA, hdistA⟩ B ⟨hfinB, hneB, hhypB, hratB, hdistB⟩
    have _ : Finite A := hfinA; have _ : Finite B := hfinB
    have _ : Nonempty A := hneA; have _ : Nonempty B := hneB
    let a₀ : A := Classical.arbitrary A; let b₀ : B := Classical.arbitrary B
    have ha₀ := isDeltaClosed_singleton hδ a₀
    have hb₀ := isDeltaClosed_singleton hδ b₀
    let e : ({a₀} : Set A) ≃ᵢ ({b₀} : Set B) :=
      { toFun := fun _ ↦ ⟨b₀, rfl⟩, invFun := fun _ ↦ ⟨a₀, rfl⟩,
        left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hx).symm,
        right_inv := fun ⟨_, hy⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hy).symm,
        isometry_toFun := Isometry.of_dist_eq fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ by
          cases Set.mem_singleton_iff.mp hx; cases Set.mem_singleton_iff.mp hy; simp }
    let D := amalgamFinRatSpace ha₀.isGated hb₀.isGated e δ
    have hD_dist : D.distinguished = {S : Set D | IsDeltaClosed δ S} := rfl
    refine ⟨D, ⟨inferInstanceAs (Finite (CanonicalAmalgam ha₀.isGated hb₀.isGated e)),
        inferInstanceAs (Nonempty (CanonicalAmalgam ha₀.isGated hb₀.isGated e)),
        isDeltaHyperbolic_canonicalAmalgam hhypA hhypB ha₀ hb₀,
        exists_rat_dist_canonicalAmalgam hratA hratB, rfl⟩,
      ⟨deltaClosedEmb0 hdistA hD_dist CanonicalAmalgam.inl
        (CanonicalAmalgam.isometry_inl ha₀.isGated hb₀.isGated e)
        (CanonicalAmalgam.isDeltaClosed_range_inl ha₀.isGated hb₀.isGated e hb₀)⟩,
      ⟨deltaClosedEmb0 hdistB hD_dist (CanonicalAmalgam.inr ha₀.isGated hb₀.isGated e)
        (CanonicalAmalgam.isometry_inr ha₀.isGated hb₀.isGated e)
        (CanonicalAmalgam.isDeltaClosed_range_inr ha₀.isGated hb₀.isGated e ha₀)⟩⟩
  · rintro A ⟨hfinA, hneA, hhypA, hratA, hdistA⟩
      B₁ ⟨hfin₁, hne₁, hhyp₁, hrat₁, hdist₁⟩ B₂ ⟨hfin₂, hne₂, hhyp₂, hrat₂, hdist₂⟩ i₁ i₂
    have _ : Finite B₁ := hfin₁; have _ : Finite B₂ := hfin₂
    have hA₁ : IsDeltaClosed δ (Set.range i₁) := by
      simpa [hdist₁] using i₁.range_mem_distinguished
    have hA₂ : IsDeltaClosed δ (Set.range i₂) := by
      simpa [hdist₂] using i₂.range_mem_distinguished
    let e : Set.range i₁ ≃ᵢ Set.range i₂ := canonicalAmalgamBridge i₁ i₂
    let D := amalgamFinRatSpace hA₁.isGated hA₂.isGated e δ
    have hD_dist : D.distinguished = {S : Set D | IsDeltaClosed δ S} := rfl
    let k₁ := deltaClosedEmb0 hdist₁ hD_dist CanonicalAmalgam.inl
      (CanonicalAmalgam.isometry_inl hA₁.isGated hA₂.isGated e)
      (CanonicalAmalgam.isDeltaClosed_range_inl hA₁.isGated hA₂.isGated e hA₂)
    let k₂ := deltaClosedEmb0 hdist₂ hD_dist (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e)
      (CanonicalAmalgam.isometry_inr hA₁.isGated hA₂.isGated e)
      (CanonicalAmalgam.isDeltaClosed_range_inr hA₁.isGated hA₂.isGated e hA₁)
    refine ⟨D, ⟨inferInstanceAs (Finite (CanonicalAmalgam hA₁.isGated hA₂.isGated e)),
        inferInstanceAs (Nonempty (CanonicalAmalgam hA₁.isGated hA₂.isGated e)),
        isDeltaHyperbolic_canonicalAmalgam hhyp₁ hhyp₂ hA₁ hA₂,
        exists_rat_dist_canonicalAmalgam hrat₁ hrat₂, rfl⟩,
      k₁, k₂, MarkedMetricEmb.ext fun a ↦ ?_⟩
    change CanonicalAmalgam.inl (i₁ a) =
      CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e (i₂ a)
    have h := CanonicalAmalgam.inl_eq_inr hA₁.isGated hA₂.isGated e ⟨i₁ a, ⟨a, rfl⟩⟩
    rwa [congrArg Subtype.val (canonicalAmalgamBridge_apply_mem i₁ i₂ a)] at h

/-- The universal $\le_\delta$-homogeneous rational-distance $\delta$-hyperbolic metric space
$\mathbb{H}_\delta$ for $\delta \ge 0$. -/
noncomputable def universalHyperbolicSpace (δ : ℝ) (hδ : 0 ≤ δ) : MarkedMetricSpace.{u} :=
  (isMarkedFraisse_finiteRatDistDeltaHyperbolicMarkedClass.{u} hδ).exists_limit.choose

/-- `universalHyperbolicSpace δ hδ` is a marked Fraïssé limit of
`finiteRatDistDeltaHyperbolicMarkedClass δ`. -/
theorem isMarkedFraisseLimit_universalHyperbolicSpace (δ : ℝ) (hδ : 0 ≤ δ) :
    IsMarkedFraisseLimit (finiteRatDistDeltaHyperbolicMarkedClass.{u} δ)
      (universalHyperbolicSpace.{u} δ hδ) :=
  (isMarkedFraisse_finiteRatDistDeltaHyperbolicMarkedClass.{u} hδ).exists_limit.choose_spec

/-- `universalHyperbolicSpace δ hδ` is countable. -/
theorem countable_universalHyperbolicSpace (δ : ℝ) (hδ : 0 ≤ δ) :
    Countable (universalHyperbolicSpace.{u} δ hδ) :=
  (isMarkedFraisseLimit_universalHyperbolicSpace.{u} δ hδ).countable_of_finite fun _ hA ↦ hA.1

/-- `universalHyperbolicSpace δ hδ` is nonempty. -/
theorem nonempty_universalHyperbolicSpace (δ : ℝ) (hδ : 0 ≤ δ) :
    Nonempty (universalHyperbolicSpace.{u} δ hδ) := by
  have hL := isMarkedFraisseLimit_universalHyperbolicSpace.{u} δ hδ
  obtain ⟨chain, hmem, -, -, -⟩ := hL.cofinal
  obtain ⟨A, hA, ⟨φ⟩⟩ := hL.age (chain 0) (hmem 0)
  exact ⟨(φ.symm hA.2.1.some).1⟩

/-- `universalHyperbolicSpace δ hδ` has rational distances (`HasRatDist`). -/
theorem hasRatDist_universalHyperbolicSpace (δ : ℝ) (hδ : 0 ≤ δ) :
    HasRatDist (universalHyperbolicSpace.{u} δ hδ) := by
  intro x y
  have hL := isMarkedFraisseLimit_universalHyperbolicSpace.{u} δ hδ
  obtain ⟨chain, hmem, hmono, huniv, -⟩ := hL.cofinal
  obtain ⟨nx, hnx⟩ := Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ x)
  obtain ⟨ny, hny⟩ := Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ y)
  obtain ⟨A, hA, ⟨φ⟩⟩ := hL.age (chain (max nx ny)) (hmem _)
  let x' : (universalHyperbolicSpace.{u} δ hδ).restrict (chain (max nx ny)) (hmem _) :=
    ⟨x, hmono (le_max_left nx ny) hnx⟩
  let y' : (universalHyperbolicSpace.{u} δ hδ).restrict (chain (max nx ny)) (hmem _) :=
    ⟨y, hmono (le_max_right nx ny) hny⟩
  obtain ⟨q, hq⟩ := hA.2.2.2.1 (φ x') (φ y')
  exact ⟨q, (φ.dist_eq x' y').symm.trans hq⟩

/-- `universalHyperbolicSpace δ hδ` is Gromov $\delta$-hyperbolic. -/
theorem isDeltaHyperbolic_universalHyperbolicSpace (δ : ℝ) (hδ : 0 ≤ δ) :
    Metric.IsDeltaHyperbolic (universalHyperbolicSpace.{u} δ hδ) δ :=
  (isMarkedFraisseLimit_deltaHyperbolic_of_amalgam_closed hδ
    (fun _ hA ↦ by
      rw [mem_finiteRatDistDeltaHyperbolicMarkedClass_iff] at hA
      exact hA.2.2.1)
    (fun _ hA S hS ↦ by
      rw [mem_finiteRatDistDeltaHyperbolicMarkedClass_iff] at hA
      rwa [hA.2.2.2.2] at hS)
    (isMarkedFraisseLimit_universalHyperbolicSpace.{u} δ hδ)).1

private lemma exists_mem_chain_of_finite {X : Type*} {chain : ℕ → Set X}
    (hmono : Monotone chain) (hunion : (⋃ n, chain n) = Set.univ)
    {F : Set X} (hF : F.Finite) : ∃ n : ℕ, F ⊆ chain n := by
  classical
  have _ : Fintype F := hF.fintype
  choose idx hidx using fun x : F ↦ Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x.1)
  exact ⟨Finset.univ.sup idx, fun x hx ↦
    hmono (Finset.le_sup (f := idx) (Finset.mem_univ ⟨x, hx⟩)) (hidx ⟨x, hx⟩)⟩

/-- In `universalHyperbolicSpace δ hδ`, a subset `S` is distinguished if and only if `S` is finite
and $\delta$-closed. -/
theorem mem_distinguished_universalHyperbolicSpace_iff {δ : ℝ} (hδ : 0 ≤ δ)
    {S : Set (universalHyperbolicSpace.{u} δ hδ)} :
    S ∈ (universalHyperbolicSpace.{u} δ hδ).distinguished ↔
      S.Finite ∧ IsDeltaClosed δ S := by
  have hL := isMarkedFraisseLimit_universalHyperbolicSpace.{u} δ hδ
  have hInv := isMarkedFraisseLimit_deltaHyperbolic_of_amalgam_closed hδ
    (fun _ hA ↦ by
      rw [mem_finiteRatDistDeltaHyperbolicMarkedClass_iff] at hA
      exact hA.2.2.1)
    (fun _ hA T hT ↦ by
      rw [mem_finiteRatDistDeltaHyperbolicMarkedClass_iff] at hA
      rwa [hA.2.2.2.2] at hT)
    hL
  obtain ⟨chain, hmem, hmono, huniv, -⟩ := hL.cofinal
  constructor
  · intro hS
    obtain ⟨A, hA, ⟨φ⟩⟩ := hL.age S hS
    have hfinA : Finite A := hA.1
    exact ⟨Set.finite_coe_iff.mp (Finite.of_equiv A φ.toIsometryEquiv.toEquiv.symm),
      hInv.2 S hS⟩
  · rintro ⟨hS_fin, hS_dc⟩
    obtain ⟨n, hSn⟩ := exists_mem_chain_of_finite hmono huniv hS_fin
    obtain ⟨B, hB, ⟨φB⟩⟩ := hL.age (chain n) (hmem n)
    have himg_mem : φB '' (((↑) : chain n → universalHyperbolicSpace.{u} δ hδ) ⁻¹' S) ∈
        B.distinguished := by
      rw [hB.2.2.2.2]; exact (hS_dc.of_subset hSn).image_isometryEquiv φB.toIsometryEquiv
    have hpre_mem := (φB.image_mem_distinguished_iff _).mp himg_mem
    have himg_eq : ((↑) : chain n → universalHyperbolicSpace.{u} δ hδ) ''
        (((↑) : chain n → universalHyperbolicSpace.{u} δ hδ) ⁻¹' S) = S :=
      Set.image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hSn)
    exact himg_eq ▸ (MarkedMetricSpace.mem_restrict_distinguished_iff _ (hmem n)).mp
      hpre_mem

private lemma finite_of_coe_image_subset {X : Type*} {S : Set X} (hS : S.Finite)
    (U : Set S) : U.Finite := by
  have hPreFin : (((↑) : S → X) ⁻¹' (((↑) : S → X) '' U)).Finite :=
    (hS.subset (Subtype.coe_image_subset S U)).preimage Subtype.val_injective.injOn
  rwa [Set.preimage_image_eq U Subtype.val_injective] at hPreFin

/-- Homogeneity of $\mathbb{H}_\delta$: any isometric equivalence `f : S ≃ᵢ T` between finite
$\delta$-closed subsets of `universalHyperbolicSpace δ hδ` extends to a marked automorphism
`φ : MarkedMetricIso (universalHyperbolicSpace δ hδ) (universalHyperbolicSpace δ hδ)`. -/
theorem isometryEquiv_extends_universalHyperbolicSpace {δ : ℝ} (hδ : 0 ≤ δ)
    {S T : Set (universalHyperbolicSpace.{u} δ hδ)}
    (hS_fin : S.Finite) (hS_dc : IsDeltaClosed δ S)
    (hT_fin : T.Finite) (hT_dc : IsDeltaClosed δ T)
    (f : S ≃ᵢ T) :
    ∃ φ : MarkedMetricIso
        (universalHyperbolicSpace.{u} δ hδ) (universalHyperbolicSpace.{u} δ hδ),
      ∀ s : S, φ s.1 = (f s).1 := by
  have hL := isMarkedFraisseLimit_universalHyperbolicSpace.{u} δ hδ
  have hS : S ∈ (universalHyperbolicSpace.{u} δ hδ).distinguished :=
    (mem_distinguished_universalHyperbolicSpace_iff hδ).mpr ⟨hS_fin, hS_dc⟩
  have hT : T ∈ (universalHyperbolicSpace.{u} δ hδ).distinguished :=
    (mem_distinguished_universalHyperbolicSpace_iff hδ).mpr ⟨hT_fin, hT_dc⟩
  let f_marked : MarkedMetricIso
      ((universalHyperbolicSpace.{u} δ hδ).restrict S hS)
      ((universalHyperbolicSpace.{u} δ hδ).restrict T hT) :=
    { toIsometryEquiv := f
      map_distinguished_iff U := by
        change ((↑) : T → universalHyperbolicSpace.{u} δ hδ) '' (f '' U) ∈
            (universalHyperbolicSpace.{u} δ hδ).distinguished ↔
          ((↑) : S → universalHyperbolicSpace.{u} δ hδ) '' U ∈
            (universalHyperbolicSpace.{u} δ hδ).distinguished
        rw [mem_distinguished_universalHyperbolicSpace_iff hδ,
          mem_distinguished_universalHyperbolicSpace_iff hδ]
        have hSubS := Subtype.coe_image_subset S U
        have hSubT := Subtype.coe_image_subset T (f '' U)
        have hPreS := Set.preimage_image_eq U Subtype.val_injective
        have hPreT := Set.preimage_image_eq (f '' U) Subtype.val_injective
        have hU_fin := finite_of_coe_image_subset hS_fin U
        constructor
        · rintro ⟨-, hdc⟩
          have hdcU : IsDeltaClosed δ U := by
            have h1 := hdc.of_subset hSubT
            rw [hPreT] at h1
            exact (isDeltaClosed_image_isometryEquiv_iff f).mp h1
          exact ⟨hU_fin.image _, (hPreS ▸ hdcU).trans hSubS hS_dc⟩
        · rintro ⟨-, hdc⟩
          have hdcU : IsDeltaClosed δ (f '' U) :=
            (isDeltaClosed_image_isometryEquiv_iff f).mpr (hPreS ▸ hdc.of_subset hSubS)
          exact ⟨(hU_fin.image f).image _, (hPreT ▸ hdcU).trans hSubT hT_dc⟩ }
  exact hL.homogeneous S T hS hT f_marked

universe v

/-- Universality of $\mathbb{H}_\delta$: every finite nonempty rational-distance $\delta$-hyperbolic
metric space `X` (in any universe `v`) admits an isometric embedding
`f : X → universalHyperbolicSpace.{u} δ hδ` with $\delta$-closed range. -/
theorem universal_universalHyperbolicSpace {δ : ℝ} (hδ : 0 ≤ δ)
    (X : Type v) [MetricSpace X] [Finite X] [Nonempty X]
    (hX_hyp : Metric.IsDeltaHyperbolic X δ) (hX_rat : HasRatDist X) :
    ∃ f : X → universalHyperbolicSpace.{u} δ hδ, Isometry f ∧ IsDeltaClosed δ (Set.range f) := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  let XU := ULift.{u} (Fin (Fintype.card X))
  let eX : X ≃ XU := (Fintype.equivFin X).trans Equiv.ulift.symm
  let _ : MetricSpace XU :=
    { dist := fun a b ↦ dist (eX.symm a) (eX.symm b)
      dist_self := fun a ↦ dist_self _
      dist_comm := fun a b ↦ dist_comm _ _
      dist_triangle := fun a b c ↦ dist_triangle _ _ _
      eq_of_dist_eq_zero := fun h ↦ eX.symm.injective (eq_of_dist_eq_zero h) }
  have heX_iso : Isometry (eX : X → XU) := Isometry.of_dist_eq fun x y ↦ by
    change dist (eX.symm (eX x)) (eX.symm (eX y)) = dist x y
    simp
  have hXU_hyp : Metric.IsDeltaHyperbolic XU δ :=
    Metric.isDeltaHyperbolic_iff_four_point.mpr
      ⟨hδ, fun a b c d ↦ hX_hyp.four_point (eX.symm a) (eX.symm b) (eX.symm c) (eX.symm d)⟩
  have hXU_rat : HasRatDist XU := fun a b ↦ hX_rat (eX.symm a) (eX.symm b)
  let M := mkFiniteDeltaClosedMarkedSpace.{u} XU δ
  have hM : M ∈ finiteRatDistDeltaHyperbolicMarkedClass.{u} δ :=
    ⟨inferInstanceAs (Finite XU), ⟨eX (Classical.arbitrary X)⟩, hXU_hyp, hXU_rat, rfl⟩
  obtain ⟨e⟩ := (isMarkedFraisseLimit_universalHyperbolicSpace.{u} δ hδ).universal M hM
  have hRange_eq : Set.range (e ∘ eX) = Set.range e := by
    ext z; constructor
    · rintro ⟨x, rfl⟩; exact ⟨eX x, rfl⟩
    · rintro ⟨y, rfl⟩; exact ⟨eX.symm y, congrArg e (eX.apply_symm_apply y)⟩
  exact ⟨e ∘ eX, e.isometry.comp heX_iso,
    hRange_eq ▸ ((mem_distinguished_universalHyperbolicSpace_iff.{u} hδ).mp
      e.range_mem_distinguished).2⟩

/-- One-step strong extension in $\mathbb{H}_\delta$: given a finite $\delta$-closed subset
$S \subseteq \mathbb{H}_\delta$ and an isometric embedding `i : S → B` into a finite
$\delta$-hyperbolic rational-distance space `B` (in any universe `v`) with $\delta$-closed range,
there is an isometry `k : B → universalHyperbolicSpace.{u} δ hδ` with $\delta$-closed range
extending `i` (`k (i s) = s.1`). -/
theorem exists_strong_extension_universalHyperbolicSpace {δ : ℝ} (hδ : 0 ≤ δ)
    {S : Set (universalHyperbolicSpace.{u} δ hδ)} (hS_fin : S.Finite)
    (hS_dc : IsDeltaClosed δ S) (B : Type v) [MetricSpace B] [Finite B]
    (hB_hyp : Metric.IsDeltaHyperbolic B δ) (hB_rat : HasRatDist B)
    (i : S → B) (hi : Isometry i) (hirange : IsDeltaClosed δ (Set.range i)) :
    ∃ k : B → universalHyperbolicSpace.{u} δ hδ,
      Isometry k ∧ IsDeltaClosed δ (Set.range k) ∧ ∀ s : S, k (i s) = s.1 := by
  classical
  obtain ⟨b₀, -⟩ := hirange.nonempty
  have _ : Fintype B := Fintype.ofFinite B
  have hL := isMarkedFraisseLimit_universalHyperbolicSpace.{u} δ hδ
  have hS : S ∈ (universalHyperbolicSpace.{u} δ hδ).distinguished :=
    (mem_distinguished_universalHyperbolicSpace_iff hδ).mpr ⟨hS_fin, hS_dc⟩
  let BU := ULift.{u} (Fin (Fintype.card B))
  let eB : B ≃ BU := (Fintype.equivFin B).trans Equiv.ulift.symm
  let _ : MetricSpace BU :=
    { dist := fun a b ↦ dist (eB.symm a) (eB.symm b)
      dist_self := fun a ↦ dist_self _
      dist_comm := fun a b ↦ dist_comm _ _
      dist_triangle := fun a b c ↦ dist_triangle _ _ _
      eq_of_dist_eq_zero := fun h ↦ eB.symm.injective (eq_of_dist_eq_zero h) }
  let eBIso : B ≃ᵢ BU :=
    { toEquiv := eB
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        change dist (eB.symm (eB x)) (eB.symm (eB y)) = dist x y
        simp }
  have hBU_hyp : Metric.IsDeltaHyperbolic BU δ :=
    Metric.isDeltaHyperbolic_iff_four_point.mpr
      ⟨hδ, fun a b c d ↦ hB_hyp.four_point (eB.symm a) (eB.symm b) (eB.symm c) (eB.symm d)⟩
  have hBU_rat : HasRatDist BU := fun a b ↦ hB_rat (eB.symm a) (eB.symm b)
  let MB := mkFiniteDeltaClosedMarkedSpace.{u} BU δ
  have hMB : MB ∈ finiteRatDistDeltaHyperbolicMarkedClass.{u} δ :=
    ⟨inferInstanceAs (Finite BU), ⟨eB b₀⟩, hBU_hyp, hBU_rat, rfl⟩
  have hS_dist : ((universalHyperbolicSpace.{u} δ hδ).restrict S hS).distinguished =
      {U : Set ((universalHyperbolicSpace.{u} δ hδ).restrict S hS) | IsDeltaClosed δ U} := by
    ext U
    change ((↑) : S → universalHyperbolicSpace.{u} δ hδ) '' U ∈
        (universalHyperbolicSpace.{u} δ hδ).distinguished ↔ IsDeltaClosed δ U
    rw [mem_distinguished_universalHyperbolicSpace_iff hδ]
    have hSub := Subtype.coe_image_subset S U
    have hPre := Set.preimage_image_eq U Subtype.val_injective
    have hU_fin := finite_of_coe_image_subset hS_fin U
    exact ⟨fun ⟨_, hdc⟩ ↦ hPre ▸ hdc.of_subset hSub,
      fun hU ↦ ⟨hU_fin.image _, (hPre ▸ hU).trans hSub hS_dc⟩⟩
  have hi'range : IsDeltaClosed δ (Set.range (eBIso ∘ i)) := by
    rw [Set.range_comp]
    exact hirange.image_isometryEquiv eBIso
  let i_marked : MarkedMetricEmb ((universalHyperbolicSpace.{u} δ hδ).restrict S hS) MB :=
    deltaClosedEmb0 hS_dist rfl (eBIso ∘ i) (eBIso.isometry.comp hi) hi'range
  obtain ⟨k', hk'⟩ := hL.exists_emb_extending S hS MB hMB i_marked
  have hRange_eq : Set.range (k' ∘ eBIso) = Set.range k' := by
    ext z; constructor
    · rintro ⟨b, rfl⟩; exact ⟨eBIso b, rfl⟩
    · rintro ⟨y, rfl⟩; exact ⟨eBIso.symm y, congrArg k' (eBIso.apply_symm_apply y)⟩
  exact ⟨k' ∘ eBIso, k'.isometry.comp eBIso.isometry,
    hRange_eq ▸ ((mem_distinguished_universalHyperbolicSpace_iff.{u} hδ).mp
      k'.range_mem_distinguished).2,
    fun s ↦ hk' s⟩

/-- For every positive rational $q > 0$, `universalHyperbolicSpace δ hδ` contains a $\delta$-closed
pair `{x, y}` at distance `q` (witnessing non-discreteness of $\mathbb{H}_\delta$). -/
theorem exists_deltaClosed_pair_of_rat {δ : ℝ} (hδ : 0 ≤ δ) {q : ℚ} (hq : 0 < q) :
    ∃ x y : universalHyperbolicSpace.{u} δ hδ, dist x y = (q : ℝ) ∧
      IsDeltaClosed δ ({x, y} : Set (universalHyperbolicSpace.{u} δ hδ)) := by
  let S2 : Set ℝ := {(0 : ℝ), (q : ℝ)}
  have hhyp : Metric.IsDeltaHyperbolic S2 δ :=
    Metric.isDeltaHyperbolic_real_zero.subtype S2 |>.mono hδ
  have hpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hrat : HasRatDist S2 := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
    rcases hx with rfl | hxq <;> rcases hy with rfl | hyq
    · exact ⟨0, by simp⟩
    · rw [Set.mem_singleton_iff] at hyq; subst hyq
      refine ⟨q, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hpos]
    · rw [Set.mem_singleton_iff] at hxq; subst hxq
      refine ⟨q, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hpos]
    · rw [Set.mem_singleton_iff] at hxq hyq; subst hxq; subst hyq
      exact ⟨0, by simp⟩
  have hS2_fin : S2.Finite := (Set.finite_singleton (q : ℝ)).insert (0 : ℝ)
  have _ : Finite S2 := hS2_fin.to_subtype
  have _ : Nonempty S2 := ⟨⟨0, Or.inl rfl⟩⟩
  obtain ⟨f, hf, hrange⟩ := universal_universalHyperbolicSpace.{u, 0} hδ S2 hhyp hrat
  let p0 : S2 := ⟨0, Or.inl rfl⟩
  let pq : S2 := ⟨(q : ℝ), Or.inr rfl⟩
  have hImg : Set.range f = {f p0, f pq} := by
    ext z; constructor
    · rintro ⟨⟨x, rfl | hxq⟩, rfl⟩
      · exact Or.inl rfl
      · rw [Set.mem_singleton_iff] at hxq; subst hxq; exact Or.inr rfl
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
  refine ⟨f p0, f pq, ?_, hImg ▸ hrange⟩
  rw [hf.dist_eq, Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hpos]

/-- Uniqueness of $\mathbb{H}_\delta$: any marked Fraïssé limit of
`finiteRatDistDeltaHyperbolicMarkedClass.{u} δ` is isomorphic as a marked metric space to
`universalHyperbolicSpace.{u} δ hδ`. -/
theorem unique_universalHyperbolicSpace {δ : ℝ} (hδ : 0 ≤ δ)
    (M : MarkedMetricSpace.{u})
    (hM : IsMarkedFraisseLimit (finiteRatDistDeltaHyperbolicMarkedClass.{u} δ) M) :
    Nonempty (MarkedMetricIso M (universalHyperbolicSpace.{u} δ hδ)) :=
  hM.nonempty_iso (isMarkedFraisseLimit_universalHyperbolicSpace.{u} δ hδ)

end UniversalHyperbolicSpace

end Papers.arxiv_2502_14813
