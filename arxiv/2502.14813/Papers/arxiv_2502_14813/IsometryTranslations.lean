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

public import Papers.arxiv_2502_14813.IsometryForest

/-!
# Bounded Displacement, Tree Translations, Fixed Points, and Non-Dense Conjugacy

Formalizes Corollaries 6.5 and 6.6 and the first part of Proposition 6.7
(`hyperbolicUrysohn.tex:689-717`) of Katrin Tent, *On universal-homogeneous hyperbolic graphs and
spaces and their isometry groups* (`arXiv:2502.14813`):

1. **Corollary 6.5**:
   `HasBoundedDisplacement` and `eq_one_of_hasBoundedDisplacement_universalHyperbolicSpace`
   (`HasBoundedDisplacement g ↔ g = 1` for every `g : universalHyperbolicSpace δ hδ ≃ᵢ _`),
   constructed via amalgamated leaf attachments, factor-swap automorphisms, and non-backtracking
   commutator paths in $T_{\{r\}}$.
2. **Corollary 6.6**:
   `IsTreeTranslation`, `exists_isTreeTranslation_universalHyperbolicSpace` (non-vacuity witness
   for every $\delta \ge 0$ and rational $r > \delta$), `IsTreeTranslation.no_fixedPoint_on_tree`,
   `no_fixedPoint_of_invariant_deltaClosed`, `no_fixedPoint_of_isTreeTranslation`,
   `isTreeTranslation_of_isDeltaClosed_pair_of_ne`, and `no_fixedPoint_of_isDeltaClosed_pair`.
3. **Proposition 6.7, first part**:
   `not_exists_dense_conjugacyClass_universalHyperbolicSpace`, proving that the full isometry
   group $\mathrm{Aut}(\mathbb{H}_\delta)$ has no dense conjugacy class via the Baire-category
   conjugacy criterion (`Metric.exists_dense_conjugacyClass_iff`) and a $2$-edge $T_{\{r\}}$-path.

## Main declarations

- `HasBoundedDisplacement`, `hasBoundedDisplacement_def`, `hasBoundedDisplacement_iff`,
  `hasBoundedDisplacement_one`, `HasBoundedDisplacement.inv`, `HasBoundedDisplacement.mul`,
  `HasBoundedDisplacement.conj`, `eq_one_of_hasBoundedDisplacement_universalHyperbolicSpace`,
  `hasBoundedDisplacement_universalHyperbolicSpace_iff`
- `IsTreeTranslation`, `isTreeTranslation_def`, `isTreeTranslation_iff`,
  `IsTreeTranslation.no_fixedPoint_on_tree`, `no_fixedPoint_of_invariant_deltaClosed`,
  `no_fixedPoint_of_isTreeTranslation`, `isTreeTranslation_of_isDeltaClosed_pair_of_ne`,
  `no_fixedPoint_of_isDeltaClosed_pair`, `exists_isTreeTranslation_universalHyperbolicSpace`
- `not_exists_dense_conjugacyClass_universalHyperbolicSpace`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{cor:no bounded isom}`, `\label{prop:not dense}` (first
  claim).

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set TopologicalSpace Topology

namespace Papers.arxiv_2502_14813

/-! ### Non-Backtracking Sequential Walks in Acyclic Graphs -/

section AcyclicWalkHelpers

private def walkOfSeq {V : Type*} {G : SimpleGraph V} (f : ℕ → V) :
    (n : ℕ) → (∀ i < n, G.Adj (f i) (f (i + 1))) → G.Walk (f 0) (f n)
  | 0, _ => .nil
  | k + 1, hadj =>
    (walkOfSeq f k (fun i hi ↦ hadj i (Nat.lt_succ_of_lt hi))).concat
      (hadj k (Nat.lt_succ_self k))

private lemma walkOfSeq_length {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (n : ℕ)
    (hadj : ∀ i < n, G.Adj (f i) (f (i + 1))) :
    (walkOfSeq f n hadj).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [walkOfSeq, ih]

private lemma walkOfSeq_support {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (n : ℕ)
    (hadj : ∀ i < n, G.Adj (f i) (f (i + 1))) :
    (walkOfSeq f n hadj).support = (List.range (n + 1)).map f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change ((walkOfSeq f k _).concat _).support = _
    rw [SimpleGraph.Walk.support_concat, ih, List.range_succ (n := k + 1), List.map_append,
      List.map_singleton]

private lemma isPath_walkOfSeq_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) (f : ℕ → V) (n : ℕ)
    (hadj : ∀ i < n, G.Adj (f i) (f (i + 1)))
    (hnobt : ∀ i, i + 2 ≤ n → f (i + 2) ≠ f i) :
    (walkOfSeq f n hadj).IsPath := by
  induction n with
  | zero => exact SimpleGraph.Walk.IsPath.nil
  | succ k ih =>
    have hp : (walkOfSeq f k (fun i hi ↦ hadj i (Nat.lt_succ_of_lt hi))).IsPath :=
      ih (fun i hi ↦ hadj i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ hnobt i (Nat.le_succ_of_le hi))
    change ((walkOfSeq f k _).concat (hadj k (Nat.lt_succ_self k))).IsPath
    rw [SimpleGraph.Walk.isPath_concat]
    refine ⟨hp, fun hmem ↦ ?_⟩
    cases k with
    | zero =>
      have hEq : f 1 = f 0 := List.mem_singleton.mp hmem
      exact (hadj 0 Nat.zero_lt_one).ne hEq.symm
    | succ j =>
      let q := walkOfSeq f j (fun i hi ↦ hadj i (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hi)))
      have hprev : G.Adj (f j) (f (j + 1)) :=
        hadj j (Nat.lt_succ_of_lt (Nat.lt_succ_self j))
      have hp_rev : (q.concat hprev).reverse.IsPath := hp.reverse
      have hmem_rev : f (j + 2) ∈ (q.concat hprev).reverse.support := by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
        exact hmem
      have heq_snd :=
        hG.eq_snd_of_adj_start hp_rev (hadj (j + 1) (Nat.lt_succ_self (j + 1))) hmem_rev
      have hsnd : (q.concat hprev).reverse.snd = f j := by
        simp [SimpleGraph.Walk.reverse_concat]
      exact hnobt j (Nat.le_refl (j + 2)) (heq_snd.trans hsnd)

private lemma walk_support_eq_cons {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : ∃ ts, p.support = u :: ts := by
  cases p <;> exact ⟨_, rfl⟩

private lemma polygonalLength_walk_append {X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph X} {u v w : X} (p₁ : G.Walk u v) (p₂ : G.Walk v w) :
    polygonalLength (p₁.append p₂).support =
      polygonalLength p₁.support + polygonalLength p₂.support := by
  induction p₁ with
  | nil => simp
  | @cons a b _ hadj q₁ ih =>
    obtain ⟨ts1, hts1⟩ := walk_support_eq_cons q₁
    obtain ⟨ts2, hts2⟩ := walk_support_eq_cons (q₁.append p₂)
    rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_cons, hts1, hts2, polygonalLength_cons_cons,
      polygonalLength_cons_cons, ← hts1, ← hts2, ih, add_assoc]

private lemma polygonalLength_walk_singleton {δ : ℝ} {hδ : 0 ≤ δ} {r : ℚ}
    {u v : universalHyperbolicSpace.{0} δ hδ} (p : (auxGraph δ hδ {r}).Walk u v) :
    polygonalLength p.support = (p.length : ℝ) * (r : ℝ) := by
  induction p with
  | nil => simp
  | @cons a b _ hadj q ih =>
    obtain ⟨-, ⟨q₀, hq₀, hdist⟩, -⟩ := auxGraph_adj_iff.mp hadj
    rw [mem_singleton_iff.mp hq₀] at hdist
    obtain ⟨ts, hts⟩ := walk_support_eq_cons q
    rw [SimpleGraph.Walk.support_cons, hts, polygonalLength_cons_cons, ← hts, ih, hdist,
      SimpleGraph.Walk.length_cons]
    push_cast
    ring

end AcyclicWalkHelpers

/-! ### Corollary 6.5: No Nontrivial Bounded-Displacement Automorphism -/

section BoundedDisplacement

/-- An isometric self-equivalence `g : X ≃ᵢ X` has *bounded displacement* if there exists $M \in
\mathbb{R}$ such that $d(x, g(x)) \le M$ for all $x \in X$. -/
def HasBoundedDisplacement {X : Type*} [PseudoMetricSpace X] (g : X ≃ᵢ X) : Prop :=
  ∃ M : ℝ, ∀ x : X, dist x (g x) ≤ M

lemma hasBoundedDisplacement_def {X : Type*} [PseudoMetricSpace X] (g : X ≃ᵢ X) :
    HasBoundedDisplacement g = (∃ M : ℝ, ∀ x : X, dist x (g x) ≤ M) := by rfl

@[simp, grind =]
lemma hasBoundedDisplacement_iff {X : Type*} [PseudoMetricSpace X] {g : X ≃ᵢ X} :
    HasBoundedDisplacement g ↔ ∃ M : ℝ, ∀ x : X, dist x (g x) ≤ M := by rfl

/-- The identity isometry has bounded displacement (with bound `0`). -/
theorem hasBoundedDisplacement_one (X : Type*) [PseudoMetricSpace X] :
    HasBoundedDisplacement (1 : X ≃ᵢ X) :=
  ⟨0, fun x ↦ by simp⟩

/-- Inverses of bounded-displacement isometries have bounded displacement. -/
theorem HasBoundedDisplacement.inv {X : Type*} [PseudoMetricSpace X] {g : X ≃ᵢ X}
    (hg : HasBoundedDisplacement g) : HasBoundedDisplacement g⁻¹ := by
  obtain ⟨M, hM⟩ := hg
  refine ⟨M, fun x ↦ ?_⟩
  calc dist x (g⁻¹ x) = dist (g (g⁻¹ x)) (g⁻¹ x) := by rw [g.apply_inv_self]
    _ = dist (g⁻¹ x) (g (g⁻¹ x)) := dist_comm _ _
    _ ≤ M := hM (g⁻¹ x)

/-- Products of bounded-displacement isometries have bounded displacement. -/
theorem HasBoundedDisplacement.mul {X : Type*} [PseudoMetricSpace X] {g₁ g₂ : X ≃ᵢ X}
    (hg₁ : HasBoundedDisplacement g₁) (hg₂ : HasBoundedDisplacement g₂) :
    HasBoundedDisplacement (g₁ * g₂) := by
  obtain ⟨M₁, hM₁⟩ := hg₁
  obtain ⟨M₂, hM₂⟩ := hg₂
  refine ⟨M₁ + M₂, fun x ↦ ?_⟩
  calc dist x ((g₁ * g₂) x) ≤ dist x (g₁ x) + dist (g₁ x) (g₁ (g₂ x)) := dist_triangle _ _ _
    _ = dist x (g₁ x) + dist x (g₂ x) := by rw [g₁.dist_eq]
    _ ≤ M₁ + M₂ := add_le_add (hM₁ x) (hM₂ x)

/-- Conjugates of bounded-displacement isometries have bounded displacement. -/
theorem HasBoundedDisplacement.conj {X : Type*} [PseudoMetricSpace X] {g : X ≃ᵢ X}
    (hg : HasBoundedDisplacement g) (h : X ≃ᵢ X) :
    HasBoundedDisplacement (h * g * h⁻¹) := by
  obtain ⟨M, hM⟩ := hg
  refine ⟨M, fun x ↦ ?_⟩
  have hEq : dist x ((h * g * h⁻¹) x) = dist (h⁻¹ x) (g (h⁻¹ x)) := by
    calc dist x (h (g (h⁻¹ x))) = dist (h (h⁻¹ x)) (h (g (h⁻¹ x))) := by rw [h.apply_inv_self]
      _ = dist (h⁻¹ x) (g (h⁻¹ x)) := h.dist_eq _ _
  rw [hEq]
  exact hM (h⁻¹ x)

private lemma dist_commutator_le_two_mul {X : Type*} [PseudoMetricSpace X] {g : X ≃ᵢ X} {M : ℝ}
    (hM : ∀ x : X, dist x (g x) ≤ M) (h : X ≃ᵢ X) (x : X) :
    dist x ((g⁻¹ * h⁻¹ * g * h) x) ≤ 2 * M := by
  have h1 : dist x ((g⁻¹ * h⁻¹ * g * h) x) = dist (g x) (h⁻¹ (g (h x))) := by
    calc dist x (g⁻¹ (h⁻¹ (g (h x))))
        = dist (g x) (g (g⁻¹ (h⁻¹ (g (h x))))) := (g.dist_eq _ _).symm
      _ = dist (g x) (h⁻¹ (g (h x))) := by rw [g.apply_inv_self]
  have h2 : dist x (h⁻¹ (g (h x))) = dist (h x) (g (h x)) := by
    calc dist x (h⁻¹ (g (h x)))
        = dist (h x) (h (h⁻¹ (g (h x)))) := (h.dist_eq _ _).symm
      _ = dist (h x) (g (h x)) := by rw [h.apply_inv_self]
  have htri := dist_triangle (g x) x (h⁻¹ (g (h x)))
  rw [dist_comm (g x) x, h2] at htri
  linarith [hM x, hM (h x)]

private lemma isDeltaClosed_image_of_range_isDeltaClosed {δ : ℝ} {hδ : 0 ≤ δ}
    {B : Type} [MetricSpace B] {k : B → universalHyperbolicSpace.{0} δ hδ}
    (hk_iso : Isometry k) (hk_dc : IsDeltaClosed δ (Set.range k))
    {E : Set B} (hE : IsDeltaClosed δ E) :
    IsDeltaClosed δ (k '' E) := by
  have hPre : ((↑) : Set.range k → universalHyperbolicSpace.{0} δ hδ) ⁻¹' (k '' E) =
      hk_iso.isometryEquivOnRange '' E := by
    ext ⟨z, _⟩
    exact ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩,
      by rintro ⟨w, hw, hwz⟩; exact ⟨w, hw, congrArg Subtype.val hwz⟩⟩
  have hSub : IsDeltaClosed δ
      (((↑) : Set.range k → universalHyperbolicSpace.{0} δ hδ) ⁻¹' (k '' E)) := by
    rw [hPre]
    exact hE.image_isometryEquiv hk_iso.isometryEquivOnRange
  exact hSub.trans (image_subset_range k E) hk_dc

private lemma exists_leaf_extension_at {δ : ℝ} (hδ : 0 ≤ δ)
    {K : Set (universalHyperbolicSpace.{0} δ hδ)} (hK_fin : K.Finite) (hK_dc : IsDeltaClosed δ K)
    {x₀ : universalHyperbolicSpace.{0} δ hδ} (hx₀ : x₀ ∈ K) {r : ℚ} (hr_gt : δ < (r : ℝ)) :
    ∃ p₁ : universalHyperbolicSpace.{0} δ hδ,
      p₁ ∉ K ∧
      (insert p₁ K).Finite ∧
      IsDeltaClosed δ (insert p₁ K) ∧
      (auxGraph δ hδ {r}).Adj x₀ p₁ ∧
      ∀ a ∈ K, dist p₁ a = (r : ℝ) + dist x₀ a := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := hδ.trans_lt hr_gt
  have _ : Finite K := hK_fin.to_subtype
  let S2 : Set ℝ := {(0 : ℝ), (r : ℝ)}
  have hS2_fin : S2.Finite := (finite_singleton (r : ℝ)).insert (0 : ℝ)
  have _ : Finite S2 := hS2_fin.to_subtype
  have hS2_hyp : Metric.IsDeltaHyperbolic S2 δ :=
    (Metric.isDeltaHyperbolic_real_zero.subtype S2).mono hδ
  have hS2_rat : HasRatDist S2 := fun s₁ s₂ ↦ by
    rcases s₁ with ⟨a, ha⟩
    rcases s₂ with ⟨b, hb⟩
    change ∃ q : ℚ, dist a b = (q : ℝ)
    rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
    · exact ⟨0, by simp⟩
    · rw [mem_singleton_iff.mp hb']
      exact ⟨r, by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hr_pos]⟩
    · rw [mem_singleton_iff.mp ha']
      exact ⟨r, by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]⟩
    · rw [mem_singleton_iff.mp ha', mem_singleton_iff.mp hb']
      exact ⟨0, by simp⟩
  let a₀ : K := ⟨x₀, hx₀⟩
  let b₀ : S2 := ⟨0, Or.inl rfl⟩
  let b₁ : S2 := ⟨(r : ℝ), Or.inr rfl⟩
  have ha₀_dc : IsDeltaClosed δ ({a₀} : Set K) := isDeltaClosed_singleton hδ a₀
  have hb₀_dc : IsDeltaClosed δ ({b₀} : Set S2) := isDeltaClosed_singleton hδ b₀
  let e : ({a₀} : Set K) ≃ᵢ ({b₀} : Set S2) :=
    { toFun := fun _ ↦ ⟨b₀, rfl⟩
      invFun := fun _ ↦ ⟨a₀, rfl⟩
      left_inv := fun ⟨_, hz⟩ ↦ Subtype.ext (mem_singleton_iff.mp hz).symm
      right_inv := fun ⟨_, hz⟩ ↦ Subtype.ext (mem_singleton_iff.mp hz).symm
      isometry_toFun := Isometry.of_dist_eq fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ by
        cases mem_singleton_iff.mp h₁; cases mem_singleton_iff.mp h₂; simp }
  let B₁ := CanonicalAmalgam ha₀_dc.isGated hb₀_dc.isGated e
  have hB₁_hyp : Metric.IsDeltaHyperbolic B₁ δ :=
    isDeltaHyperbolic_canonicalAmalgam
      ((isDeltaHyperbolic_universalHyperbolicSpace.{0} δ hδ).subtype K) hS2_hyp ha₀_dc hb₀_dc
  have hB₁_rat : HasRatDist B₁ :=
    exists_rat_dist_canonicalAmalgam
      ((hasRatDist_universalHyperbolicSpace.{0} δ hδ).subtype K) hS2_rat
  obtain ⟨k, hk_iso, hk_dc, hk_ext⟩ := exists_strong_extension_universalHyperbolicSpace.{0, 0} hδ
    hK_fin hK_dc B₁ hB₁_hyp hB₁_rat CanonicalAmalgam.inl
    (CanonicalAmalgam.isometry_inl ha₀_dc.isGated hb₀_dc.isGated e)
    (CanonicalAmalgam.isDeltaClosed_range_inl ha₀_dc.isGated hb₀_dc.isGated e hb₀_dc)
  let inrB := CanonicalAmalgam.inr ha₀_dc.isGated hb₀_dc.isGated e
  let p₁ : universalHyperbolicSpace.{0} δ hδ := k (inrB b₁)
  have hk_b₀ : k (inrB b₀) = x₀ := by
    have hEq := CanonicalAmalgam.inl_eq_inr ha₀_dc.isGated hb₀_dc.isGated e ⟨a₀, rfl⟩
    have he₀ : (e ⟨a₀, rfl⟩).1 = b₀ := rfl
    rw [he₀] at hEq
    change k (CanonicalAmalgam.inr ha₀_dc.isGated hb₀_dc.isGated e b₀) = x₀
    rw [← hEq]
    exact hk_ext a₀
  have hrange_eq : Set.range k = insert p₁ K := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      rcases mem_univ w |> (CanonicalAmalgam.range_inl_union_range_inr
        ha₀_dc.isGated hb₀_dc.isGated e ▸ ·) with ⟨a, rfl⟩ | ⟨⟨y, hy⟩, rfl⟩
      · exact Or.inr (hk_ext a ▸ a.2)
      · rcases hy with rfl | hyr
        · change k (inrB b₀) ∈ insert p₁ K
          rw [hk_b₀]; exact Or.inr hx₀
        · rw [mem_singleton_iff] at hyr; subst hyr
          exact Or.inl rfl
    · rintro (rfl | hzK)
      · exact ⟨inrB b₁, rfl⟩
      · exact ⟨CanonicalAmalgam.inl ⟨z, hzK⟩, hk_ext ⟨z, hzK⟩⟩
  have hdist_K : ∀ a ∈ K, dist p₁ a = (r : ℝ) + dist x₀ a := by
    intro a ha
    have ha_eq : a = k (CanonicalAmalgam.inl ⟨a, ha⟩) := (hk_ext ⟨a, ha⟩).symm
    have hg1 : gate ({a₀} : Set K) ha₀_dc.isGated ⟨a, ha⟩ = a₀ :=
      mem_singleton_iff.mp (gate_mem ({a₀} : Set K) ha₀_dc.isGated ⟨a, ha⟩)
    have hg2 : gate ({b₀} : Set S2) hb₀_dc.isGated b₁ = b₀ :=
      mem_singleton_iff.mp (gate_mem ({b₀} : Set S2) hb₀_dc.isGated b₁)
    have hd1 : dist (⟨a, ha⟩ : K) a₀ = dist x₀ a := by rw [Subtype.dist_eq, dist_comm]
    have hd2 : dist b₀ b₁ = (r : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hr_pos]
    calc dist p₁ a = dist (k (inrB b₁)) (k (CanonicalAmalgam.inl ⟨a, ha⟩)) :=
          congrArg (dist p₁) ha_eq
      _ = dist (inrB b₁) (CanonicalAmalgam.inl ⟨a, ha⟩) := hk_iso.dist_eq _ _
      _ = CanonicalAmalgam.crossDist ha₀_dc.isGated hb₀_dc.isGated e ⟨a, ha⟩ b₁ :=
          CanonicalAmalgam.dist_inr_inl _ _ _ _ _
      _ = dist (⟨a, ha⟩ : K) (gate ({a₀} : Set K) ha₀_dc.isGated ⟨a, ha⟩) +
            dist b₀ (gate ({b₀} : Set S2) hb₀_dc.isGated b₁) +
            dist (gate ({b₀} : Set S2) hb₀_dc.isGated b₁) b₁ := rfl
      _ = (r : ℝ) + dist x₀ a := by rw [hg1, hg2, dist_self, add_zero, hd1, hd2, add_comm]
  have hp₁_notMem : p₁ ∉ K := by
    intro hp₁K
    have hself := hdist_K p₁ hp₁K
    rw [dist_self] at hself
    linarith [dist_nonneg (x := x₀) (y := p₁)]
  have hpair_eq : k '' Set.range inrB = {x₀, p₁} := by
    ext z
    constructor
    · rintro ⟨_, ⟨⟨y, rfl | hyr⟩, rfl⟩, rfl⟩
      · change k (inrB b₀) ∈ {x₀, p₁}
        rw [hk_b₀]; exact Or.inl rfl
      · rw [mem_singleton_iff] at hyr; subst hyr
        exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨inrB b₀, ⟨b₀, rfl⟩, hk_b₀⟩
      · exact ⟨inrB b₁, ⟨b₁, rfl⟩, rfl⟩
  have hpair_dc : IsDeltaClosed δ ({x₀, p₁} : Set (universalHyperbolicSpace.{0} δ hδ)) :=
    hpair_eq ▸ isDeltaClosed_image_of_range_isDeltaClosed (hδ := hδ) hk_iso hk_dc
      (CanonicalAmalgam.isDeltaClosed_range_inr ha₀_dc.isGated hb₀_dc.isGated e ha₀_dc)
  have hdist_x₀_p₁ : dist x₀ p₁ = (r : ℝ) := by
    have h := hdist_K x₀ hx₀
    rw [dist_self, add_zero, dist_comm] at h
    exact h
  have hx₀_ne_p₁ : x₀ ≠ p₁ := by
    intro hEq; rw [hEq, dist_self] at hdist_x₀_p₁; linarith
  exact ⟨p₁, hp₁_notMem, hK_fin.insert p₁, hrange_eq ▸ hk_dc,
    auxGraph_adj_iff.mpr ⟨hx₀_ne_p₁, ⟨r, rfl, hdist_x₀_p₁⟩, hpair_dc⟩, hdist_K⟩

private lemma exists_automorphism_fixing_moving_outside {δ : ℝ} (hδ : 0 ≤ δ)
    {D₀ : Set (universalHyperbolicSpace.{0} δ hδ)} (hD₀_fin : D₀.Finite)
    (hD₀_dc : IsDeltaClosed δ D₀) {q₁ : universalHyperbolicSpace.{0} δ hδ} (hq₁_notMem : q₁ ∉ D₀) :
    ∃ h : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ,
      (∀ d ∈ D₀, h d = d) ∧ h q₁ ≠ q₁ := by
  obtain ⟨L, hL_fin, hL_dc, hsubL⟩ :=
    exists_finite_isDeltaClosed_superset hδ (hD₀_fin.insert q₁)
  have hq₁L : q₁ ∈ L := hsubL (Or.inl rfl)
  have hD₀L : D₀ ⊆ L := fun d hd ↦ hsubL (Or.inr hd)
  have _ : Finite L := hL_fin.to_subtype
  let A_L : Set L := ((↑) : L → universalHyperbolicSpace.{0} δ hδ) ⁻¹' D₀
  have hA_dc : IsDeltaClosed δ A_L := hD₀_dc.of_subset hD₀L
  let eA : A_L ≃ᵢ A_L := IsometryEquiv.refl A_L
  let B₂ := CanonicalAmalgam hA_dc.isGated hA_dc.isGated eA
  have hB₂_hyp : Metric.IsDeltaHyperbolic B₂ δ :=
    isDeltaHyperbolic_canonicalAmalgam
      ((isDeltaHyperbolic_universalHyperbolicSpace.{0} δ hδ).subtype L)
      ((isDeltaHyperbolic_universalHyperbolicSpace.{0} δ hδ).subtype L) hA_dc hA_dc
  have hB₂_rat : HasRatDist B₂ :=
    exists_rat_dist_canonicalAmalgam
      ((hasRatDist_universalHyperbolicSpace.{0} δ hδ).subtype L)
      ((hasRatDist_universalHyperbolicSpace.{0} δ hδ).subtype L)
  obtain ⟨m, hm_iso, hm_dc, hm_ext⟩ := exists_strong_extension_universalHyperbolicSpace.{0, 0} hδ
    hL_fin hL_dc B₂ hB₂_hyp hB₂_rat CanonicalAmalgam.inl
    (CanonicalAmalgam.isometry_inl hA_dc.isGated hA_dc.isGated eA)
    (CanonicalAmalgam.isDeltaClosed_range_inl hA_dc.isGated hA_dc.isGated eA hA_dc)
  have hM_fin : (Set.range m).Finite := Set.finite_range m
  let σ : B₂ ≃ᵢ B₂ := CanonicalAmalgam.swap hA_dc.isGated hA_dc.isGated eA
  let em : B₂ ≃ᵢ Set.range m := hm_iso.isometryEquivOnRange
  let fM : Set.range m ≃ᵢ Set.range m := em.symm.trans (σ.trans em)
  obtain ⟨φ, hφ⟩ := isometryEquiv_extends_universalHyperbolicSpace.{0} hδ
    hM_fin hm_dc hM_fin hm_dc fM
  refine ⟨φ.toIsometryEquiv, fun d hd ↦ ?_, ?_⟩
  · let dL : L := ⟨d, hD₀L hd⟩
    have hd_eq : d = m (CanonicalAmalgam.inl dL) := (hm_ext dL).symm
    have hσ_fix : σ (CanonicalAmalgam.inl dL) = CanonicalAmalgam.inl dL := by
      change CanonicalAmalgam.inr hA_dc.isGated hA_dc.isGated eA.symm dL =
        CanonicalAmalgam.inl dL
      rw [CanonicalAmalgam.inr_of_mem hA_dc.isGated hA_dc.isGated eA.symm hd]
      rfl
    have happ := hφ ⟨m (CanonicalAmalgam.inl dL), CanonicalAmalgam.inl dL, rfl⟩
    have hfM_val : (fM ⟨m (CanonicalAmalgam.inl dL), CanonicalAmalgam.inl dL, rfl⟩).1 =
        m (σ (CanonicalAmalgam.inl dL)) := by
      change m (σ (em.symm (em (CanonicalAmalgam.inl dL)))) = _
      rw [em.symm_apply_apply]
    rw [hd_eq]
    exact (happ.trans hfM_val).trans (congrArg m hσ_fix)
  · let qL : L := ⟨q₁, hq₁L⟩
    have hq_notA : qL ∉ A_L := hq₁_notMem
    have hq_eq : q₁ = m (CanonicalAmalgam.inl qL) := (hm_ext qL).symm
    have hσ_ne : σ (CanonicalAmalgam.inl qL) ≠ CanonicalAmalgam.inl qL := by
      change CanonicalAmalgam.inr hA_dc.isGated hA_dc.isGated eA.symm qL ≠
        CanonicalAmalgam.inl qL
      rw [CanonicalAmalgam.inr_of_notMem hA_dc.isGated hA_dc.isGated eA.symm hq_notA]
      intro hEq; cases hEq
    have happ := hφ ⟨m (CanonicalAmalgam.inl qL), CanonicalAmalgam.inl qL, rfl⟩
    have hfM_val : (fM ⟨m (CanonicalAmalgam.inl qL), CanonicalAmalgam.inl qL, rfl⟩).1 =
        m (σ (CanonicalAmalgam.inl qL)) := by
      change m (σ (em.symm (em (CanonicalAmalgam.inl qL)))) = _
      rw [em.symm_apply_apply]
    intro hEq
    rw [hq_eq] at hEq
    exact hσ_ne (hm_iso.injective ((happ.trans hfM_val).symm.trans hEq))

private lemma exists_nonbacktracking_ray_auxGraph {δ : ℝ} (hδ : 0 ≤ δ) {r : ℚ}
    (hr_gt : δ < (r : ℝ)) {x₀ p₁ : universalHyperbolicSpace.{0} δ hδ}
    (hadj₀ : (auxGraph δ hδ {r}).Adj x₀ p₁) :
    ∃ z : ℕ → universalHyperbolicSpace.{0} δ hδ,
      z 0 = x₀ ∧ z 1 = p₁ ∧
      (∀ k : ℕ, (auxGraph δ hδ {r}).Adj (z k) (z (k + 1))) ∧
      ∀ k : ℕ, z (k + 2) ≠ z k := by
  have hR : ∀ q ∈ ({r} : Set ℚ), δ < (q : ℝ) := fun q hq ↦ mem_singleton_iff.mp hq ▸ hr_gt
  let Edge := {p : universalHyperbolicSpace.{0} δ hδ × universalHyperbolicSpace.{0} δ hδ //
    (auxGraph δ hδ {r}).Adj p.1 p.2}
  have hstep : ∀ e : Edge, ∃ w : universalHyperbolicSpace.{0} δ hδ,
      (auxGraph δ hδ {r}).Adj e.1.2 w ∧ w ≠ e.1.1 := by
    intro e
    have hinf := (infinite_neighborSet_auxGraph hδ hR (singleton_nonempty r) e.1.2).sdiff
      (finite_singleton e.1.1)
    obtain ⟨w, hw_adj, hw_ne⟩ := hinf.nonempty
    exact ⟨w, hw_adj, mem_singleton_iff.not.mp hw_ne⟩
  choose nxt hnxt_adj hnxt_ne using hstep
  let state : ℕ → Edge :=
    Nat.rec ⟨(x₀, p₁), hadj₀⟩ fun _ e ↦ ⟨(e.1.2, nxt e), hnxt_adj e⟩
  let z : ℕ → universalHyperbolicSpace.{0} δ hδ := fun k ↦ (state k).1.1
  have hz_snd : ∀ k : ℕ, (state k).1.2 = z (k + 1) := fun _ ↦ rfl
  refine ⟨z, rfl, rfl, fun k ↦ ?_, fun k ↦ hnxt_ne (state k)⟩
  rw [← hz_snd k]
  exact (state k).2

/-- **Corollary 6.5.** No nontrivial automorphism of
$\mathbb{H}_\delta$ has bounded displacement: if `HasBoundedDisplacement g`, then `g = 1`. -/
theorem eq_one_of_hasBoundedDisplacement_universalHyperbolicSpace {δ : ℝ} (hδ : 0 ≤ δ)
    {g : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ}
    (hg : HasBoundedDisplacement g) : g = 1 := by
  classical
  obtain ⟨M, hM⟩ := hg
  by_contra hg_ne
  have hex : ∃ x₀ : universalHyperbolicSpace.{0} δ hδ, g x₀ ≠ x₀ := by
    by_contra hall; push Not at hall; exact hg_ne (IsometryEquiv.ext hall)
  obtain ⟨x₀, hx₀_ne⟩ := hex
  obtain ⟨K, hK_fin, hK_dc, hxK⟩ :=
    exists_finite_isDeltaClosed_superset hδ ((finite_singleton (g x₀)).insert x₀)
  have hx₀K : x₀ ∈ K := hxK (Or.inl rfl)
  have hgx₀K : g x₀ ∈ K := hxK (Or.inr rfl)
  let Kprod := hK_fin.toFinset ×ˢ hK_fin.toFinset
  have hKprod_ne : Kprod.Nonempty :=
    ⟨(x₀, x₀), Finset.mem_product.mpr ⟨hK_fin.mem_toFinset.mpr hx₀K,
      hK_fin.mem_toFinset.mpr hx₀K⟩⟩
  let D : ℝ := Kprod.sup' hKprod_ne (fun p ↦ dist p.1 p.2)
  have hD_le : ∀ a ∈ K, ∀ b ∈ K, dist a b ≤ D := fun a ha b hb ↦
    Finset.le_sup' (f := fun p : _ × _ ↦ dist p.1 p.2) (b := (a, b))
      (Finset.mem_product.mpr ⟨hK_fin.mem_toFinset.mpr ha, hK_fin.mem_toFinset.mpr hb⟩)
  obtain ⟨r, hr_max⟩ := exists_rat_gt (max δ (D + 1))
  have hr_gt_delta : δ < (r : ℝ) := (le_max_left δ (D + 1)).trans_lt hr_max
  have hr_gt_D : D < (r : ℝ) := by linarith [le_max_right δ (D + 1)]
  obtain ⟨p₁, -, hD₀_fin, hD₀_dc, hadj_x₀_p₁, hdist_p₁⟩ :=
    exists_leaf_extension_at hδ hK_fin hK_dc hx₀K hr_gt_delta
  let D₀ : Set (universalHyperbolicSpace.{0} δ hδ) := insert p₁ K
  let q₁ : universalHyperbolicSpace.{0} δ hδ := g p₁
  have hx₀_p₁_dist : dist x₀ p₁ = (r : ℝ) := by
    obtain ⟨-, ⟨q₀, hq₀, hd⟩, -⟩ := auxGraph_adj_iff.mp hadj_x₀_p₁
    exact mem_singleton_iff.mp hq₀ ▸ hd
  have hq₁_dist : dist q₁ (g x₀) = (r : ℝ) := by
    rw [show q₁ = g p₁ from rfl, g.dist_eq, dist_comm, hx₀_p₁_dist]
  have hq₁_notMem : q₁ ∉ D₀ := by
    rintro (hq_eq | hqK)
    · have hp₁_gx₀ : dist p₁ (g x₀) = (r : ℝ) + dist x₀ (g x₀) := hdist_p₁ (g x₀) hgx₀K
      rw [← hq_eq, hq₁_dist] at hp₁_gx₀
      linarith [dist_pos.mpr hx₀_ne.symm]
    · linarith [hD_le q₁ hqK (g x₀) hgx₀K]
  obtain ⟨h, hh_fix, hh_move⟩ :=
    exists_automorphism_fixing_moving_outside hδ hD₀_fin hD₀_dc hq₁_notMem
  let c : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ :=
    g⁻¹ * h⁻¹ * g * h
  have hc_x₀ : c x₀ = x₀ := by
    change g⁻¹ (h⁻¹ (g (h x₀))) = x₀
    have hh_gx₀ : h⁻¹ (g x₀) = g x₀ := by
      calc h⁻¹ (g x₀) = h⁻¹ (h (g x₀)) := by rw [hh_fix (g x₀) (Or.inr hgx₀K)]
        _ = g x₀ := h.inv_apply_self _
    rw [hh_fix x₀ (Or.inr hx₀K), hh_gx₀, g.inv_apply_self]
  have hc_p₁_ne : c p₁ ≠ p₁ := by
    change g⁻¹ (h⁻¹ (g (h p₁))) ≠ p₁
    rw [hh_fix p₁ (Or.inl rfl)]
    intro hEq
    have hhq₁ : h⁻¹ q₁ = q₁ := by
      calc h⁻¹ q₁ = g (g⁻¹ (h⁻¹ q₁)) := (g.apply_inv_self _).symm
        _ = g p₁ := congrArg g hEq
        _ = q₁ := rfl
    exact hh_move (by calc h q₁ = h (h⁻¹ q₁) := by rw [hhq₁]
      _ = q₁ := h.apply_inv_self _)
  have hc_bound : ∀ z : universalHyperbolicSpace.{0} δ hδ, dist z (c z) ≤ 2 * M :=
    dist_commutator_le_two_mul hM h
  obtain ⟨z, hz0, hz1, hz_adj, hz_nobt⟩ :=
    exists_nonbacktracking_ray_auxGraph hδ hr_gt_delta hadj_x₀_p₁
  have hr_pos : (0 : ℝ) < (r : ℝ) := hδ.trans_lt hr_gt_delta
  let n : ℕ := Nat.floor (max 0 M / (r : ℝ)) + 1
  have hn_pos : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  let f : ℕ → universalHyperbolicSpace.{0} δ hδ :=
    fun i ↦ if i ≤ n then z (n - i) else c (z (i - n))
  have hf_adj : ∀ i < 2 * n, (auxGraph δ hδ {r}).Adj (f i) (f (i + 1)) := by
    intro i hi; dsimp [f]
    by_cases h1 : i + 1 ≤ n
    · have h0 : i ≤ n := Nat.le_of_succ_le h1
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h0),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h h1),
        show n - i = n - (i + 1) + 1 by omega]
      exact (hz_adj (n - (i + 1))).symm
    · by_cases h0 : i ≤ n
      · have hin : i = n := by omega
        rw [hin, ite_eq_left_iff.mpr fun h ↦ False.elim (h le_rfl),
          ite_eq_right (by omega : ¬ (n + 1 ≤ n)), Nat.sub_self, Nat.add_sub_cancel_left,
          hz0, ← hc_x₀, ← hz0]
        exact (auxGraph_adj_map_iff c).mpr (hz_adj 0)
      · rw [ite_eq_right h0, ite_eq_right h1, show i + 1 - n = i - n + 1 by omega]
        exact (auxGraph_adj_map_iff c).mpr (hz_adj (i - n))
  have hf_nobt : ∀ i, i + 2 ≤ 2 * n → f (i + 2) ≠ f i := by
    intro i hi; dsimp [f]
    by_cases h2 : i + 2 ≤ n
    · have h0 : i ≤ n := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h2),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h h0),
        show n - i = n - (i + 2) + 2 by omega]
      exact (hz_nobt (n - (i + 2))).symm
    · by_cases h1 : i + 1 = n
      · have h0 : i ≤ n := by omega
        rw [ite_eq_right h2, ite_eq_left_iff.mpr fun h ↦ False.elim (h h0),
          show i + 2 - n = 1 by omega, show n - i = 1 by omega, hz1]
        exact hc_p₁_ne
      · by_cases h0 : i = n
        · rw [h0, ite_eq_right (by omega : ¬ (n + 2 ≤ n)),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h le_rfl),
            Nat.add_sub_cancel_left, Nat.sub_self, hz0, ← hc_x₀, ← hz0]
          exact c.injective.ne (hz_nobt 0)
        · rw [ite_eq_right h2, ite_eq_right (by omega : ¬ (i ≤ n)),
            show i + 2 - n = i - n + 2 by omega]
          exact c.injective.ne (hz_nobt (i - n))
  have hR_gt : ∀ q ∈ ({r} : Set ℚ), δ < (q : ℝ) := fun q hq ↦ mem_singleton_iff.mp hq ▸ hr_gt_delta
  have hp_path : (walkOfSeq f (2 * n) hf_adj).IsPath :=
    isPath_walkOfSeq_of_isAcyclic (isAcyclic_auxGraph hδ hR_gt) f (2 * n) hf_adj hf_nobt
  have hdist_eq := dist_eq_polygonalLength_of_isPath_auxGraph hδ hR_gt hp_path
  rw [polygonalLength_walk_singleton, walkOfSeq_length] at hdist_eq
  have hf0 : f 0 = z n := by simp [f]
  have hf2n : f (2 * n) = c (z n) := by
    dsimp [f]
    rw [ite_eq_right (by omega : ¬ (2 * n ≤ n)), show 2 * n - n = n by omega]
  rw [hf0, hf2n] at hdist_eq
  have hle_2M : ((2 * n : ℕ) : ℝ) * (r : ℝ) ≤ 2 * M := hdist_eq ▸ hc_bound (z n)
  have hn_gt : max 0 M / (r : ℝ) < (n : ℝ) := by
    simpa [n] using Nat.lt_floor_add_one (max 0 M / (r : ℝ))
  have hM_lt : M < (n : ℝ) * (r : ℝ) :=
    (le_max_right 0 M).trans_lt ((div_lt_iff₀ hr_pos).mp hn_gt)
  push_cast at hle_2M
  linarith

/-- Characterization of bounded-displacement automorphisms of $\mathbb{H}_\delta$:
`HasBoundedDisplacement g ↔ g = 1`. -/
theorem hasBoundedDisplacement_universalHyperbolicSpace_iff {δ : ℝ} (hδ : 0 ≤ δ)
    {g : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ} :
    HasBoundedDisplacement g ↔ g = 1 :=
  ⟨eq_one_of_hasBoundedDisplacement_universalHyperbolicSpace hδ,
    by rintro rfl; exact hasBoundedDisplacement_one _⟩

end BoundedDisplacement

/-! ### Corollary 6.6: Tree Translations and Fixed-Point-Free Automorphisms -/

section TreeTranslationsAndFixedPoints

/-- An automorphism $\alpha \in \mathrm{Aut}(\mathbb{H}_\delta)$ acts as a *translation* on a
$T_R$-tree $X$ ($R \subseteq \mathbb{Q}_{> \delta}$) if $\alpha(X) = X$ and there exist an
injective bi-infinite $E_R$-path $\gamma : \mathbb{Z} \to X$ and step length $k > 0$ with
$\alpha(\gamma(n)) = \gamma(n + k)$ for all $n \in \mathbb{Z}$. -/
def IsTreeTranslation (δ : ℝ) (hδ : 0 ≤ δ) (R : Set ℚ)
    (X : Set (universalHyperbolicSpace.{0} δ hδ))
    (α : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) : Prop :=
  (∀ q ∈ R, δ < (q : ℝ)) ∧ IsTRTree δ hδ R X ∧ α '' X = X ∧
    ∃ (γ : ℤ → universalHyperbolicSpace.{0} δ hδ) (k : ℕ),
      0 < k ∧ Function.Injective γ ∧
      (∀ n : ℤ, γ n ∈ X ∧ (auxGraph δ hδ R).Adj (γ n) (γ (n + 1))) ∧
      ∀ n : ℤ, α (γ n) = γ (n + k)

lemma isTreeTranslation_def (δ : ℝ) (hδ : 0 ≤ δ) (R : Set ℚ)
    (X : Set (universalHyperbolicSpace.{0} δ hδ))
    (α : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) :
    IsTreeTranslation δ hδ R X α =
      ((∀ q ∈ R, δ < (q : ℝ)) ∧ IsTRTree δ hδ R X ∧ α '' X = X ∧
        ∃ (γ : ℤ → universalHyperbolicSpace.{0} δ hδ) (k : ℕ),
          0 < k ∧ Function.Injective γ ∧
          (∀ n : ℤ, γ n ∈ X ∧ (auxGraph δ hδ R).Adj (γ n) (γ (n + 1))) ∧
          ∀ n : ℤ, α (γ n) = γ (n + k)) := by rfl

@[simp, grind =]
lemma isTreeTranslation_iff {δ : ℝ} {hδ : 0 ≤ δ} {R : Set ℚ}
    {X : Set (universalHyperbolicSpace.{0} δ hδ)}
    {α : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ} :
    IsTreeTranslation δ hδ R X α ↔
      (∀ q ∈ R, δ < (q : ℝ)) ∧ IsTRTree δ hδ R X ∧ α '' X = X ∧
        ∃ (γ : ℤ → universalHyperbolicSpace.{0} δ hδ) (k : ℕ),
          0 < k ∧ Function.Injective γ ∧
          (∀ n : ℤ, γ n ∈ X ∧ (auxGraph δ hδ R).Adj (γ n) (γ (n + 1))) ∧
          ∀ n : ℤ, α (γ n) = γ (n + k) := by rfl

/-- No tree translation on a $T_R$-tree `X` has a fixed point inside `X`. -/
theorem IsTreeTranslation.no_fixedPoint_on_tree {δ : ℝ} {hδ : 0 ≤ δ} {R : Set ℚ}
    {X : Set (universalHyperbolicSpace.{0} δ hδ)}
    {α : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ}
    (hT : IsTreeTranslation δ hδ R X α) :
    ∀ x ∈ X, α x ≠ x := by
  obtain ⟨hR, -, -, γ, k, hk_pos, hγ_inj, hγ_step, hγ_trans⟩ := hT
  intro x _ hx_fix
  have h0k_ne : γ 0 ≠ γ (k : ℤ) := fun hEq ↦ by
    have := hγ_inj hEq; omega
  let L : ℝ := dist (γ 0) (γ (k : ℤ))
  have hL_pos : 0 < L := dist_pos.mpr h0k_ne
  have hiter : ∀ (m : ℕ) (n : ℤ), (α ^ m) (γ n) = γ (n + (m : ℕ) * (k : ℤ)) := by
    intro m
    induction m with
    | zero => intro n; simp
    | succ m ih =>
      intro n
      calc (α ^ (m + 1)) (γ n) = ((α ^ m) * α) (γ n) := by rw [pow_succ]
        _ = (α ^ m) (γ (n + (k : ℤ))) := by simp [hγ_trans n]
        _ = γ (n + (k : ℤ) + (m : ℕ) * (k : ℤ)) := ih (n + (k : ℤ))
        _ = γ (n + ((m + 1 : ℕ) : ℤ) * (k : ℤ)) := by congr 1; push_cast; ring
  have hfix_pow : ∀ m : ℕ, (α ^ m) x = x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      calc (α ^ (m + 1)) x = α ((α ^ m) x) := by rw [pow_succ']; rfl
        _ = α x := by rw [ih]
        _ = x := hx_fix
  have hdist_const : ∀ m : ℕ, dist x (γ ((m : ℕ) * (k : ℤ))) = dist x (γ 0) := fun m ↦ by
    have hγm : γ ((m : ℕ) * (k : ℤ)) = (α ^ m) (γ 0) := by simpa using (hiter m 0).symm
    rw [hγm, ← hfix_pow m, (α ^ m).dist_eq, hfix_pow m]
  have hblock_dist : ∀ m : ℕ,
      dist (γ ((m : ℕ) * (k : ℤ))) (γ (((m + 1 : ℕ) : ℤ) * (k : ℤ))) = L := fun m ↦ by
    have h1 : γ ((m : ℕ) * (k : ℤ)) = (α ^ m) (γ 0) := by simpa using (hiter m 0).symm
    have h2 : γ (((m + 1 : ℕ) : ℤ) * (k : ℤ)) = (α ^ m) (γ (k : ℤ)) := by
      have := (hiter m (k : ℤ)).symm
      convert this using 2; push_cast; ring
    rw [h1, h2, (α ^ m).dist_eq]
  have hseg_geo : ∀ a b : ℕ,
      dist (γ 0) (γ ((a + b : ℕ) : ℤ)) =
        dist (γ 0) (γ (a : ℤ)) + dist (γ (a : ℤ)) (γ ((a + b : ℕ) : ℤ)) := by
    intro a b
    let f1 : ℕ → universalHyperbolicSpace.{0} δ hδ := fun i ↦ γ (i : ℤ)
    let f2 : ℕ → universalHyperbolicSpace.{0} δ hδ := fun i ↦ γ ((a + i : ℕ) : ℤ)
    have hf1_adj : ∀ i < a, (auxGraph δ hδ R).Adj (f1 i) (f1 (i + 1)) := fun i _ ↦ by
      simpa [f1, Nat.cast_add] using (hγ_step (i : ℤ)).2
    have hf2_adj : ∀ i < b, (auxGraph δ hδ R).Adj (f2 i) (f2 (i + 1)) := fun i _ ↦ by
      change (auxGraph δ hδ R).Adj (γ ((a + i : ℕ) : ℤ)) (γ ((a + (i + 1) : ℕ) : ℤ))
      rw [show ((a + (i + 1) : ℕ) : ℤ) = ((a + i : ℕ) : ℤ) + 1 by push_cast; ring]
      exact (hγ_step ((a + i : ℕ) : ℤ)).2
    have hf1_nobt : ∀ i, i + 2 ≤ a → f1 (i + 2) ≠ f1 i := fun i _ hEq ↦ by
      have := hγ_inj hEq; omega
    have hf2_nobt : ∀ i, i + 2 ≤ b → f2 (i + 2) ≠ f2 i := fun i _ hEq ↦ by
      have := hγ_inj hEq; omega
    have hacyc := isAcyclic_auxGraph hδ hR
    let p1 := walkOfSeq f1 a hf1_adj
    let p2 := walkOfSeq f2 b hf2_adj
    have hp1 : p1.IsPath := isPath_walkOfSeq_of_isAcyclic hacyc f1 a hf1_adj hf1_nobt
    have hp2 : p2.IsPath := isPath_walkOfSeq_of_isAcyclic hacyc f2 b hf2_adj hf2_nobt
    have hp12 : (p1.append p2).IsPath := by
      rw [SimpleGraph.Walk.isPath_append]
      refine ⟨hp1, hp2.tail, fun z hz1 hz2 ↦ ?_⟩
      rw [walkOfSeq_support, List.mem_map] at hz1
      rw [walkOfSeq_support, List.range_succ_eq_map, List.map_cons, List.tail_cons,
        List.map_map, List.mem_map] at hz2
      obtain ⟨i, hi, rfl⟩ := hz1
      obtain ⟨j, -, hzj⟩ := hz2
      have hij : (a + (j + 1) : ℕ) = i := by
        exact_mod_cast hγ_inj hzj
      have hila : i < a + 1 := List.mem_range.mp hi
      omega
    have hd1 := dist_eq_polygonalLength_of_isPath_auxGraph hδ hR hp1
    have hd2 := dist_eq_polygonalLength_of_isPath_auxGraph hδ hR hp2
    have hd12 := dist_eq_polygonalLength_of_isPath_auxGraph hδ hR hp12
    rw [polygonalLength_walk_append, ← hd1, ← hd2] at hd12
    exact hd12
  have haxis_dist : ∀ m : ℕ, dist (γ 0) (γ ((m : ℕ) * (k : ℤ))) = (m : ℝ) * L := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hcast1 : ((m * k : ℕ) : ℤ) = (m : ℕ) * (k : ℤ) := by push_cast; rfl
      have hcast2 : ((m * k + k : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) * (k : ℤ) := by
        push_cast; ring
      have hstep := hseg_geo (m * k) k
      rw [hcast1, hcast2, ih, hblock_dist m] at hstep
      rw [hstep]; push_cast; ring
  let M : ℕ := Nat.floor (2 * dist x (γ 0) / L) + 1
  have hM_gt : 2 * dist x (γ 0) / L < (M : ℝ) := by
    simpa [M] using Nat.lt_floor_add_one (2 * dist x (γ 0) / L)
  have hML_gt : 2 * dist x (γ 0) < (M : ℝ) * L := (div_lt_iff₀ hL_pos).mp hM_gt
  have htri : dist (γ 0) (γ ((M : ℕ) * (k : ℤ))) ≤
      dist (γ 0) x + dist x (γ ((M : ℕ) * (k : ℤ))) := dist_triangle _ _ _
  rw [haxis_dist M, dist_comm (γ 0) x, hdist_const M] at htri
  linarith

/-- Tent's gate argument (`hyperbolicUrysohn.tex:700`): if `X` is $\delta$-closed, invariant under
`α`, and `α` has no fixed points in `X`, then `α` has no fixed points anywhere in
$\mathbb{H}_\delta$. -/
theorem no_fixedPoint_of_invariant_deltaClosed {δ : ℝ} {hδ : 0 ≤ δ}
    {X : Set (universalHyperbolicSpace.{0} δ hδ)} (hX : IsDeltaClosed δ X)
    {α : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ}
    (hinv : α '' X = X) (hnofix : ∀ x ∈ X, α x ≠ x) :
    ∀ c : universalHyperbolicSpace.{0} δ hδ, α c ≠ c := by
  intro c hc_fix
  by_cases hcX : c ∈ X
  · exact hnofix c hcX hc_fix
  · let g := gate X hX.isGated c
    have hgX : g ∈ X := gate_mem X hX.isGated c
    have hαgX : α g ∈ X := hinv ▸ ⟨g, hgX, rfl⟩
    have hlt : dist c g < dist c (α g) := dist_gate_lt_of_ne hX.isGated hαgX (hnofix g hgX)
    have heq : dist c (α g) = dist c g := by
      calc dist c (α g) = dist (α c) (α g) := by rw [hc_fix]
        _ = dist c g := α.dist_eq c g
    linarith

/-- **Corollary 6.6, first part.** If $\alpha \in
\mathrm{Aut}(\mathbb{H}_\delta)$ acts as a translation on some $T_R$-tree $X$, then $\alpha$ has no
fixed point in $\mathbb{H}_\delta$. -/
theorem no_fixedPoint_of_isTreeTranslation {δ : ℝ} {hδ : 0 ≤ δ} {R : Set ℚ}
    {X : Set (universalHyperbolicSpace.{0} δ hδ)}
    {α : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ}
    (hT : IsTreeTranslation δ hδ R X α) :
    ∀ c : universalHyperbolicSpace.{0} δ hδ, α c ≠ c :=
  no_fixedPoint_of_invariant_deltaClosed (hT.2.1.isDeltaClosed hT.1) hT.2.2.1
    hT.no_fixedPoint_on_tree

private lemma injective_zpow_orbit_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) (γ : ℤ → V)
    (hadj : ∀ n : ℤ, G.Adj (γ n) (γ (n + 1)))
    (hnobt : ∀ n : ℤ, γ (n + 2) ≠ γ n) :
    Function.Injective γ := by
  have hlt : ∀ ⦃a b : ℤ⦄, a < b → γ a ≠ γ b := by
    intro a b hab hEq
    obtain ⟨k, hbm⟩ : ∃ k : ℕ, a + ((k : ℤ) + 1) = b := ⟨(b - a).toNat - 1, by omega⟩
    let f : ℕ → V := fun i ↦ γ (a + (i : ℤ))
    have hf_adj : ∀ i < k + 1, G.Adj (f i) (f (i + 1)) := fun i _ ↦ by
      change G.Adj (γ (a + (i : ℤ))) (γ (a + ((i + 1 : ℕ) : ℤ)))
      rw [show a + ((i + 1 : ℕ) : ℤ) = a + (i : ℤ) + 1 by push_cast; ring]
      exact hadj (a + (i : ℤ))
    have hf_nobt : ∀ i, i + 2 ≤ k + 1 → f (i + 2) ≠ f i := fun i _ ↦ by
      change γ (a + ((i + 2 : ℕ) : ℤ)) ≠ γ (a + (i : ℤ))
      rw [show a + ((i + 2 : ℕ) : ℤ) = a + (i : ℤ) + 2 by push_cast; ring]
      exact hnobt (a + (i : ℤ))
    have hp : (walkOfSeq f (k + 1) hf_adj).IsPath :=
      isPath_walkOfSeq_of_isAcyclic hG f (k + 1) hf_adj hf_nobt
    have hf_end : f 0 = f (k + 1) := by
      change γ (a + (0 : ℤ)) = γ (a + ((k : ℤ) + 1))
      rw [add_zero, hbm]
      exact hEq
    change ((walkOfSeq f k _).concat (hf_adj k (Nat.lt_succ_self k))).IsPath at hp
    rw [SimpleGraph.Walk.isPath_concat] at hp
    exact hp.2 (hf_end ▸ SimpleGraph.Walk.start_mem_support _)
  intro a b hEq
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact False.elim (hlt hab hEq)
  · rfl
  · exact False.elim (hlt hba hEq.symm)

/-- If `{x, α x}` is $\delta$-closed, `dist x (α x) = q > δ`, and `α (α x) ≠ x`, then `α` acts as a
`k = 1` translation along the bi-infinite axis `n ↦ (α ^ n) x` on the $T_{\{q\}}$-tree of `x`
(`hyperbolicUrysohn.tex:702`). -/
theorem isTreeTranslation_of_isDeltaClosed_pair_of_ne {δ : ℝ} (hδ : 0 ≤ δ)
    {α : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ}
    {x : universalHyperbolicSpace.{0} δ hδ} {q : ℚ}
    (hdc : IsDeltaClosed δ ({x, α x} : Set (universalHyperbolicSpace.{0} δ hδ)))
    (hdist : dist x (α x) = (q : ℝ)) (hq_gt : δ < (q : ℝ)) (hne2 : α (α x) ≠ x) :
    IsTreeTranslation δ hδ {q} {y | (auxGraph δ hδ {q}).Reachable x y} α := by
  have hR : ∀ r ∈ ({q} : Set ℚ), δ < (r : ℝ) := fun r hr ↦ mem_singleton_iff.mp hr ▸ hq_gt
  have hx_ne : x ≠ α x := by
    rintro hEq; rw [← hEq, dist_self] at hdist
    linarith [hδ.trans_lt hq_gt]
  have hadj₀ : (auxGraph δ hδ {q}).Adj x (α x) :=
    auxGraph_adj_iff.mpr ⟨hx_ne, ⟨q, rfl, hdist⟩, hdc⟩
  let X : Set (universalHyperbolicSpace.{0} δ hδ) := {y | (auxGraph δ hδ {q}).Reachable x y}
  have hinv : α '' X = X := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hαy : (auxGraph δ hδ {q}).Reachable (α x) (α y) := by
        simpa only [auxGraphIso_apply] using (auxGraphIso δ hδ {q} α).reachable_iff.mpr hy
      exact hadj₀.reachable.trans hαy
    · intro hz
      refine ⟨α.symm z, ?_, α.apply_symm_apply z⟩
      have hα : (auxGraph δ hδ {q}).Reachable (auxGraphIso δ hδ {q} α x)
          (auxGraphIso δ hδ {q} α (α.symm z)) := by
        simpa [auxGraphIso_apply] using hadj₀.reachable.symm.trans hz
      exact (auxGraphIso δ hδ {q} α).reachable_iff.mp hα
  let γ : ℤ → universalHyperbolicSpace.{0} δ hδ := fun n ↦ (α ^ n) x
  have hγ_succ : ∀ n : ℤ, γ (n + 1) = (α ^ n) (α x) := fun n ↦ by
    dsimp [γ]; rw [zpow_add_one]; rfl
  have hγ_trans : ∀ n : ℤ, α (γ n) = γ (n + 1) := fun n ↦ by
    dsimp [γ]
    have hEq : α * α ^ n = α ^ (n + 1) := by rw [← zpow_one_add, add_comm]
    exact congrArg (fun g : _ ≃ᵢ _ ↦ g x) hEq
  have hγ_adj : ∀ n : ℤ, (auxGraph δ hδ {q}).Adj (γ n) (γ (n + 1)) := fun n ↦ by
    rw [hγ_succ n]
    exact (auxGraph_adj_map_iff (α ^ n)).mpr hadj₀
  have hγ_nobt : ∀ n : ℤ, γ (n + 2) ≠ γ n := fun n ↦ by
    have h2 : γ (n + 2) = (α ^ n) (α (α x)) := by
      rw [show n + 2 = (n + 1) + 1 by ring, hγ_succ (n + 1), zpow_add_one]
      rfl
    rw [h2]
    exact (α ^ n).injective.ne hne2
  have hγ_inj : Function.Injective γ :=
    injective_zpow_orbit_of_isAcyclic (isAcyclic_auxGraph hδ hR) γ hγ_adj hγ_nobt
  have hγ_mem : ∀ n : ℤ, γ n ∈ X := by
    intro n
    induction n using Int.induction_on with
    | zero => exact SimpleGraph.Reachable.refl x
    | succ k ih => exact ih.trans (hγ_adj k).reachable
    | pred k ih =>
      have hprev := (hγ_adj (-(k : ℤ) - 1)).symm.reachable
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at hprev
      exact ih.trans hprev
  exact ⟨hR, isTRTree_reachable δ hδ {q} x, hinv, γ, 1, Nat.zero_lt_one, hγ_inj,
    fun n ↦ ⟨hγ_mem n, hγ_adj n⟩, fun n ↦ by simpa using hγ_trans n⟩

/-- **Corollary 6.6, second part.** Any $\alpha \in
\mathrm{Aut}(\mathbb{H}_\delta)$ for which there exists $x \in \mathbb{H}_\delta$ such that
`{x, α x}` is $\delta$-closed and $d(x, \alpha(x)) > \delta$ is fixed-point-free. -/
theorem no_fixedPoint_of_isDeltaClosed_pair {δ : ℝ} (hδ : 0 ≤ δ)
    {α : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ}
    {x : universalHyperbolicSpace.{0} δ hδ}
    (hdc : IsDeltaClosed δ ({x, α x} : Set (universalHyperbolicSpace.{0} δ hδ)))
    (hgt : δ < dist x (α x)) :
    ∀ c : universalHyperbolicSpace.{0} δ hδ, α c ≠ c := by
  by_cases hinv_edge : α (α x) = x
  · have hx_ne : α x ≠ x := by
      rintro hEq; rw [hEq, dist_self] at hgt
      exact (hδ.trans_lt hgt).false
    have hset_inv : α '' ({x, α x} : Set (universalHyperbolicSpace.{0} δ hδ)) = {x, α x} := by
      rw [image_pair, hinv_edge, pair_comm]
    have hnofix_pair : ∀ y ∈ ({x, α x} : Set (universalHyperbolicSpace.{0} δ hδ)), α y ≠ y := by
      rintro y (rfl | hy)
      · exact hx_ne
      · rw [mem_singleton_iff.mp hy, hinv_edge]
        exact hx_ne.symm
    exact no_fixedPoint_of_invariant_deltaClosed hdc hset_inv hnofix_pair
  · obtain ⟨q, hq_dist⟩ := hasRatDist_universalHyperbolicSpace.{0} δ hδ x (α x)
    have hq_gt : δ < (q : ℝ) := hq_dist ▸ hgt
    exact no_fixedPoint_of_isTreeTranslation
      (isTreeTranslation_of_isDeltaClosed_pair_of_ne hδ hdc hq_dist hq_gt hinv_edge)

private lemma exists_two_edge_shift_automorphism {δ : ℝ} (hδ : 0 ≤ δ) {r : ℚ}
    (hr : δ < (r : ℝ)) :
    ∃ (x₀ x₁ x₂ : universalHyperbolicSpace.{0} δ hδ)
      (u₀ : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ),
      (auxGraph δ hδ {r}).Adj x₀ x₁ ∧
      (auxGraph δ hδ {r}).Adj x₁ x₂ ∧
      x₂ ≠ x₀ ∧ u₀ x₀ = x₁ ∧ u₀ x₁ = x₂ := by
  have hR : ∀ q ∈ ({r} : Set ℚ), δ < (q : ℝ) := fun q hq ↦ mem_singleton_iff.mp hq ▸ hr
  let x₀ : universalHyperbolicSpace.{0} δ hδ := (nonempty_universalHyperbolicSpace.{0} δ hδ).some
  obtain ⟨x₁, hx₀₁⟩ :=
    (infinite_neighborSet_auxGraph hδ hR (singleton_nonempty r) x₀).nonempty
  obtain ⟨x₂, hx₁₂, hx₂_not⟩ :=
    ((infinite_neighborSet_auxGraph hδ hR (singleton_nonempty r) x₁).sdiff
      (finite_singleton x₀)).nonempty
  have hx₂_ne_x₀ : x₂ ≠ x₀ := mem_singleton_iff.not.mp hx₂_not
  obtain ⟨hx₀₁_ne, ⟨q₁', hq₁', hx₀₁_d⟩, hx₀₁_dc⟩ := auxGraph_adj_iff.mp hx₀₁
  obtain ⟨hx₁₂_ne, ⟨q₂', hq₂', hx₁₂_d⟩, hx₁₂_dc⟩ := auxGraph_adj_iff.mp hx₁₂
  have hx₀₁_dist : dist x₀ x₁ = (r : ℝ) := mem_singleton_iff.mp hq₁' ▸ hx₀₁_d
  have hx₁₂_dist : dist x₁ x₂ = (r : ℝ) := mem_singleton_iff.mp hq₂' ▸ hx₁₂_d
  classical
  let S : Set (universalHyperbolicSpace.{0} δ hδ) := {x₀, x₁}
  let T : Set (universalHyperbolicSpace.{0} δ hδ) := {x₁, x₂}
  let toT : universalHyperbolicSpace.{0} δ hδ → T :=
    fun y ↦ if y = x₀ then ⟨x₁, Or.inl rfl⟩ else ⟨x₂, Or.inr rfl⟩
  let toS : universalHyperbolicSpace.{0} δ hδ → S :=
    fun y ↦ if y = x₁ then ⟨x₀, Or.inl rfl⟩ else ⟨x₁, Or.inr rfl⟩
  have htoT_x₀ : (toT x₀).1 = x₁ := by simp [toT]
  have htoT_x₁ : (toT x₁).1 = x₂ := by simp [toT, hx₀₁_ne.symm]
  have htoS_x₁ : (toS x₁).1 = x₀ := by simp [toS]
  have htoS_x₂ : (toS x₂).1 = x₁ := by simp [toS, hx₁₂_ne.symm]
  let f : S ≃ᵢ T :=
    { toFun := fun s ↦ toT s.1
      invFun := fun t ↦ toS t.1
      left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
        change (toS (toT y).1).1 = y
        rcases hy with rfl | hy'
        · rw [htoT_x₀, htoS_x₁]
        · rw [mem_singleton_iff.mp hy', htoT_x₁, htoS_x₂]
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
        change (toT (toS y).1).1 = y
        rcases hy with rfl | hy'
        · rw [htoS_x₁, htoT_x₀]
        · rw [mem_singleton_iff.mp hy', htoS_x₂, htoT_x₁]
      isometry_toFun := Isometry.of_dist_eq fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        change dist (toT a).1 (toT b).1 = dist a b
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · rw [htoT_x₀, dist_self, dist_self]
        · rw [mem_singleton_iff.mp hb', htoT_x₀, htoT_x₁, hx₀₁_dist, hx₁₂_dist]
        · rw [mem_singleton_iff.mp ha', htoT_x₁, htoT_x₀, dist_comm x₂ x₁, dist_comm x₁ x₀,
            hx₁₂_dist, hx₀₁_dist]
        · rw [mem_singleton_iff.mp ha', mem_singleton_iff.mp hb', htoT_x₁, dist_self, dist_self] }
  obtain ⟨φ, hφ⟩ := isometryEquiv_extends_universalHyperbolicSpace.{0} hδ
    ((finite_singleton x₁).insert x₀) hx₀₁_dc
    ((finite_singleton x₂).insert x₁) hx₁₂_dc f
  have hu₀_x₀ : φ.toIsometryEquiv x₀ = x₁ := (hφ ⟨x₀, Or.inl rfl⟩).trans htoT_x₀
  have hu₀_x₁ : φ.toIsometryEquiv x₁ = x₂ := (hφ ⟨x₁, Or.inr rfl⟩).trans htoT_x₁
  exact ⟨x₀, x₁, x₂, φ.toIsometryEquiv, hx₀₁, hx₁₂, hx₂_ne_x₀, hu₀_x₀, hu₀_x₁⟩

/-- Non-vacuity witness: for every $\delta \ge 0$ and rational $r > \delta$,
$\mathrm{Aut}(\mathbb{H}_\delta)$ contains a genuine tree translation on a $T_{\{r\}}$-tree. -/
theorem exists_isTreeTranslation_universalHyperbolicSpace (δ : ℝ) (hδ : 0 ≤ δ)
    {r : ℚ} (hr : δ < (r : ℝ)) :
    ∃ (X : Set (universalHyperbolicSpace.{0} δ hδ))
      (α : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ),
      IsTreeTranslation δ hδ {r} X α := by
  obtain ⟨x₀, x₁, x₂, u₀, hx₀₁, -, hx₂_ne_x₀, hu₀_x₀, hu₀_x₁⟩ :=
    exists_two_edge_shift_automorphism hδ hr
  obtain ⟨-, ⟨q, hq, hd⟩, hx₀₁_dc⟩ := auxGraph_adj_iff.mp hx₀₁
  have hx₀₁_dist : dist x₀ (u₀ x₀) = (r : ℝ) := by
    rw [hu₀_x₀]; exact mem_singleton_iff.mp hq ▸ hd
  have hdc : IsDeltaClosed δ ({x₀, u₀ x₀} : Set (universalHyperbolicSpace.{0} δ hδ)) :=
    hu₀_x₀ ▸ hx₀₁_dc
  have hne2 : u₀ (u₀ x₀) ≠ x₀ := by rw [hu₀_x₀, hu₀_x₁]; exact hx₂_ne_x₀
  exact ⟨{y | (auxGraph δ hδ {r}).Reachable x₀ y}, u₀,
    isTreeTranslation_of_isDeltaClosed_pair_of_ne hδ hdc hx₀₁_dist hr hne2⟩

end TreeTranslationsAndFixedPoints

/-! ### Proposition 6.7 (Part 1): No Dense Conjugacy Class in $\mathrm{Aut}(\mathbb{H}_\delta)$ -/

section NonDenseConjugacy

/-- **Proposition 6.7, first part.** The full isometry group
$G = \mathrm{Aut}(\mathbb{H}_\delta)$ has no dense conjugacy class. -/
theorem not_exists_dense_conjugacyClass_universalHyperbolicSpace (δ : ℝ) (hδ : 0 ≤ δ) :
    ¬ ∃ g : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ,
      Dense {x | ∃ h, x = h * g * h⁻¹} := by
  let G := universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ
  have _ : SecondCountableTopology G :=
    secondCountableTopology_isometryEquiv_universalHyperbolicSpace δ hδ
  have _ : BaireSpace G := baireSpace_isometryEquiv_universalHyperbolicSpace δ hδ
  rw [Metric.exists_dense_conjugacyClass_iff]
  intro hconj
  obtain ⟨r, hr⟩ := exists_rat_gt δ
  obtain ⟨x₀, x₁, x₂, u₀, hx₀₁, _, hx₂_ne_x₀, hu₀_x₀, hu₀_x₁⟩ :=
    exists_two_edge_shift_automorphism hδ hr
  obtain ⟨-, ⟨q, hq, hd⟩, hx₀₁_dc⟩ := auxGraph_adj_iff.mp hx₀₁
  have hx₀₁_dist : dist x₀ x₁ = (r : ℝ) := mem_singleton_iff.mp hq ▸ hd
  have hopen := isOpen_stabilizer_universalHyperbolicSpace δ hδ
  let U : Set G := {g : G | g x₀ = x₁} ∩ {g : G | g x₁ = x₂}
  let V : Set G := {g : G | g x₀ = x₀}
  have hU_open : IsOpen U :=
    (Metric.isOpen_isometryEquiv_apply_eq hopen x₀ x₁).inter
      (Metric.isOpen_isometryEquiv_apply_eq hopen x₁ x₂)
  have hU_ne : U.Nonempty := ⟨u₀, hu₀_x₀, hu₀_x₁⟩
  have hV_open : IsOpen V := hopen x₀
  have hV_ne : V.Nonempty := ⟨1, rfl⟩
  obtain ⟨h, v, ⟨u, ⟨hu_x₀, hu_x₁⟩, rfl⟩, hv_fix⟩ :=
    hconj U V hU_open hU_ne hV_open hV_ne
  change (h * u * h⁻¹) x₀ = x₀ at hv_fix
  have hv_hx₀ : (h * u * h⁻¹) (h x₀) = h x₁ := by
    change h (u (h⁻¹ (h x₀))) = h x₁
    rw [h.inv_apply_self, hu_x₀]
  have hv_hx₁ : (h * u * h⁻¹) (h x₁) = h x₂ := by
    change h (u (h⁻¹ (h x₁))) = h x₂
    rw [h.inv_apply_self, hu_x₁]
  have hv_dist : dist (h x₀) ((h * u * h⁻¹) (h x₀)) = (r : ℝ) := by
    rw [hv_hx₀, h.dist_eq, hx₀₁_dist]
  have hv_dc : IsDeltaClosed δ
      ({h x₀, (h * u * h⁻¹) (h x₀)} : Set (universalHyperbolicSpace.{0} δ hδ)) := by
    rw [hv_hx₀, ← image_pair h x₀ x₁]
    exact hx₀₁_dc.image_isometryEquiv h
  have hv_ne2 : (h * u * h⁻¹) ((h * u * h⁻¹) (h x₀)) ≠ h x₀ := by
    rw [hv_hx₀, hv_hx₁]
    exact h.injective.ne hx₂_ne_x₀
  have hT := isTreeTranslation_of_isDeltaClosed_pair_of_ne hδ hv_dc hv_dist hr hv_ne2
  exact no_fixedPoint_of_isTreeTranslation hT x₀ hv_fix

end NonDenseConjugacy

end Papers.arxiv_2502_14813
