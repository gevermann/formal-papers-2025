module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Białożyt, "Medial Axis in
   Pseudo-Euclidean Spaces", arXiv:2502.06746, https://arxiv.org/abs/2502.06746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06746.NormalSets

import PaperLib.Topology.Dimension.SphereExtension
import TauCeti.AlgebraicTopology.Sphere.Puncture

/-!
# Central Set and Containment Between Medial Axis and Its Closure

Formalizes Section 4 (`L268-291`) of Adam Białożyt, *Medial Axis in Pseudo-Euclidean Spaces*
(`arXiv:2502.06746v1`):

1. **Central set definitions (`L278`)**: `centralRaySet`, `centralRayRadius`, and `centralSet`
   consisting of finite positive ray endpoints `x + r_v • v` with `x ∈ X`,
   `v ∈ pseudoNormalCone X x`, `BddAbove (centralRaySet X x v)`, and `0 < centralRayRadius X x v`.
2. **Repaired Theorem 4.1 (Section 4, `L279-286`)**:
   `medialAxis_subset_centralSet`, `centralSet_subset_closure_medialAxis`, and
   `medialAxis_subset_centralSet_subset_closure` establishing
   $M_X \subseteq C_X \subseteq \overline{M_X}$ for nonempty closed $L$-pseudo-Lipschitz sets
   ($L < 1$).
3. **Question 4.2 (`L288-290`)**: `IsGermMaximalBall` and `centralSetGermBallEquivQuestion`,
   capturing the open question on whether `centralSet X` coincides with centers of pseudo-balls
   maximally disjoint from $X$ under germ inclusion near their intersection points with $X$.

## Source correspondence

- `main.tex`:
  - Section 4 (`L278`): `centralRaySet`, `centralRayRadius`, `centralSet`.
  - Section 4, Theorem 4.1 (`L279-286`):
    `medialAxis_subset_centralSet`, `centralSet_subset_closure_medialAxis`,
    `medialAxis_subset_centralSet_subset_closure`.
  - Section 4, Question 4.2 (`L288-290`): `IsGermMaximalBall`, `centralSetGermBallEquivQuestion`.

For the standing hypotheses of Theorem 4.1 (acausality, nonemptiness, $L$-pseudo-Lipschitz with
$L < 1$, and finite positive ray parameters), see `Papers/arxiv_2502_06746/README.md`.
-/

public section

open Filter Metric NormedSpace Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace Topology unitInterval

namespace Papers.arxiv_2502_06746

/-! ### Central Ray Radius and Central Set (`L278`) -/

section CentralSetDefinitions

/-- Set of nonnegative ray parameters $t \ge 0$ along $v$ from $x$ such that $x \in m(x + t v)$.
-/
def centralRaySet {l p : ℕ} (X : Set (PseudoEuclid l p)) (x v : PseudoEuclid l p) :
    Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ x ∈ closestPoints X (x + t • v)}

/-- Formula for `centralRaySet`. -/
lemma centralRaySet_def {l p : ℕ} (X : Set (PseudoEuclid l p)) (x v : PseudoEuclid l p) :
    centralRaySet X x v = {t : ℝ | 0 ≤ t ∧ x ∈ closestPoints X (x + t • v)} := by rfl

/-- Membership characterization for `centralRaySet`. -/
@[simp] lemma mem_centralRaySet_iff {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {x v : PseudoEuclid l p} {t : ℝ} :
    t ∈ centralRaySet X x v ↔ 0 ≤ t ∧ x ∈ closestPoints X (x + t • v) := by exact Iff.rfl

/-- `centralRaySet X x v` is closed in `ℝ`. -/
lemma isClosed_centralRaySet {l p : ℕ} (X : Set (PseudoEuclid l p)) (x v : PseudoEuclid l p) :
    IsClosed (centralRaySet X x v) := by
  have hcont : Continuous fun t : ℝ ↦ x + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hEq : centralRaySet X x v =
      Set.Ici (0 : ℝ) ∩ (fun t : ℝ ↦ x + t • v) ⁻¹' normalSet X x := by
    ext t
    simp only [mem_centralRaySet_iff, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage,
      mem_normalSet_iff]
  rw [hEq]
  exact isClosed_Ici.inter ((isClosed_normalSet X x).preimage hcont)

/-- Maximal nonnegative ray parameter $r_v = \sup \{t \ge 0 \mid x \in m(x + t v)\}$
(totalized to `0` on `ℝ` when empty or unbounded above). -/
noncomputable def centralRayRadius {l p : ℕ} (X : Set (PseudoEuclid l p))
    (x v : PseudoEuclid l p) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ x ∈ closestPoints X (x + t • v)}

/-- Formula for `centralRayRadius`. -/
lemma centralRayRadius_def {l p : ℕ} (X : Set (PseudoEuclid l p)) (x v : PseudoEuclid l p) :
    centralRayRadius X x v = sSup {t : ℝ | 0 ≤ t ∧ x ∈ closestPoints X (x + t • v)} := by rfl

/-- Formula for `centralRayRadius` in terms of `centralRaySet`. -/
lemma centralRayRadius_eq_sSup_centralRaySet {l p : ℕ} (X : Set (PseudoEuclid l p))
    (x v : PseudoEuclid l p) :
    centralRayRadius X x v = sSup (centralRaySet X x v) := by rfl

/-- `centralRayRadius` is always nonnegative. -/
lemma centralRayRadius_nonneg {l p : ℕ} (X : Set (PseudoEuclid l p))
    (x v : PseudoEuclid l p) : 0 ≤ centralRayRadius X x v := by
  rw [centralRayRadius_eq_sSup_centralRaySet]
  exact Real.sSup_nonneg fun t ht ↦ (mem_centralRaySet_iff.mp ht).1

/-- When `centralRaySet X x v` is bounded above and `centralRayRadius X x v > 0`, the supremum is
attained in `centralRaySet X x v`. -/
lemma centralRayRadius_mem_centralRaySet {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {x v : PseudoEuclid l p} (hbdd : BddAbove (centralRaySet X x v))
    (hpos : 0 < centralRayRadius X x v) :
    centralRayRadius X x v ∈ centralRaySet X x v := by
  have hne : (centralRaySet X x v).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [centralRayRadius_eq_sSup_centralRaySet, hempty, Real.sSup_empty] at hpos
    exact lt_irrefl 0 hpos
  rw [centralRayRadius_eq_sSup_centralRaySet]
  exact (isClosed_centralRaySet X x v).csSup_mem hne hbdd

/-- A finite positive `centralRayRadius X x v` forces `v ≠ 0` (since along `v = 0`, the ray set is
either `[0, ∞)` — not bounded above — or `∅`, which has `sSup = 0`). -/
lemma ne_zero_of_bddAbove_centralRaySet_of_pos {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {x v : PseudoEuclid l p} (hbdd : BddAbove (centralRaySet X x v))
    (hpos : 0 < centralRayRadius X x v) : v ≠ 0 := by
  intro hv0
  subst hv0
  by_cases hmem : x ∈ closestPoints X x
  · have hIci : Set.Ici (0 : ℝ) ⊆ centralRaySet X x 0 := fun t ht ↦ by
      rw [mem_centralRaySet_iff, smul_zero, add_zero]
      exact ⟨ht, hmem⟩
    exact not_bddAbove_Ici (0 : ℝ) (hbdd.mono hIci)
  · have hempty : centralRaySet X x 0 = ∅ := by
      ext t
      simp only [mem_centralRaySet_iff, smul_zero, add_zero, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro _
      exact hmem
    rw [centralRayRadius_eq_sSup_centralRaySet, hempty, Real.sSup_empty] at hpos
    exact lt_irrefl 0 hpos

/-- Central set $C_X$ (`main.tex:278`): all finite positive ray endpoints $x + r_v v$ with
$x \in X$, $v \in \mathcal{N}_x X$, `BddAbove (centralRaySet X x v)`, and `0 < r_v`. Requiring
`BddAbove` and `0 < r_v` ensures well-definedness (excluding infinite rays where Lean's `sSup`
totalizes to `0`, and degenerate $r_v = 0$ boundary points inside $X$). -/
def centralSet {l p : ℕ} (X : Set (PseudoEuclid l p)) : Set (PseudoEuclid l p) :=
  {a | ∃ x ∈ X, ∃ v ∈ pseudoNormalCone X x,
    BddAbove {t : ℝ | 0 ≤ t ∧ x ∈ closestPoints X (x + t • v)} ∧
      0 < centralRayRadius X x v ∧ a = x + centralRayRadius X x v • v}

/-- Formula for `centralSet`. -/
lemma centralSet_def {l p : ℕ} (X : Set (PseudoEuclid l p)) :
    centralSet X = {a | ∃ x ∈ X, ∃ v ∈ pseudoNormalCone X x,
      BddAbove {t : ℝ | 0 ≤ t ∧ x ∈ closestPoints X (x + t • v)} ∧
        0 < centralRayRadius X x v ∧ a = x + centralRayRadius X x v • v} := by rfl

/-- Membership characterization for `centralSet`. -/
@[simp] lemma mem_centralSet_iff {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {a : PseudoEuclid l p} :
    a ∈ centralSet X ↔ ∃ x ∈ X, ∃ v ∈ pseudoNormalCone X x,
      BddAbove (centralRaySet X x v) ∧ 0 < centralRayRadius X x v ∧
        a = x + centralRayRadius X x v • v := by exact Iff.rfl

/-- In `0`-dimensional ambient space `l + p = 0`, every vector is `0`, so `centralSet X = ∅`. -/
theorem centralSet_eq_empty_of_add_eq_zero {l p : ℕ} (hlp : l + p = 0)
    (X : Set (PseudoEuclid l p)) : centralSet X = ∅ := by
  have : IsEmpty (Fin (l + p)) := hlp ▸ Fin.isEmpty
  ext a
  simp only [mem_centralSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro x _ v _ hbdd hpos _
  exact ne_zero_of_bddAbove_centralRaySet_of_pos hbdd hpos (Subsingleton.elim v 0)

/-- For an acausal set $X$, the central set is disjoint from $X$. -/
theorem centralSet_subset_compl {l p : ℕ} {X : Set (PseudoEuclid l p)} (hX : IsAcausal X) :
    centralSet X ⊆ Xᶜ := by
  intro a ha haX
  rcases mem_centralSet_iff.mp ha with ⟨x, _, v, _, hbdd, hpos, rfl⟩
  have hv0 : v ≠ 0 := ne_zero_of_bddAbove_centralRaySet_of_pos hbdd hpos
  have hxmem : x ∈ closestPoints X (x + centralRayRadius X x v • v) :=
    (mem_centralRaySet_iff.mp (centralRayRadius_mem_centralRaySet hbdd hpos)).2
  rw [closestPoints_eq_singleton_of_mem hX haX, Set.mem_singleton_iff] at hxmem
  have hzero : centralRayRadius X x v • v = 0 := by
    have h1 := hxmem.symm
    rwa [add_eq_left] at h1
  rcases smul_eq_zero.mp hzero with hr0 | hv
  · exact hpos.ne' hr0
  · exact hv0 hv

end CentralSetDefinitions

/-! ### Theorem 4.1: Containment Between Medial Axis and Its Closure (`L279-286`) -/

section ContainmentTheorem

/-- First inclusion of Theorem 4.1: $M_X \subseteq C_X$
for any acausal set $X$. -/
theorem medialAxis_subset_centralSet {l p : ℕ} {X : Set (PseudoEuclid l p)} (hX : IsAcausal X) :
    medialAxis X ⊆ centralSet X := by
  intro a ha
  rcases mem_medialAxis_iff.mp ha with ⟨x₁, hx₁, x₂, hx₂, hne⟩
  have hx₁X : x₁ ∈ X := closestPoints_subset X a hx₁
  let v : PseudoEuclid l p := a - x₁
  have hv_cone : v ∈ pseudoNormalCone X x₁ :=
    normalSet_sub_subset_pseudoNormalCone X x₁ ⟨a, mem_normalSet_iff.mpr hx₁, rfl⟩
  have h1_mem : (1 : ℝ) ∈ centralRaySet X x₁ v := by
    rw [mem_centralRaySet_iff, one_smul]
    refine ⟨zero_le_one, ?_⟩
    simpa [v] using hx₁
  have hupper : ∀ t ∈ centralRaySet X x₁ v, t ≤ 1 := by
    intro t ht
    by_contra hlt
    have ht1 : 1 < t := not_le.mp hlt
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    have hinv_Ico : t⁻¹ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨(inv_pos.mpr ht_pos).le, inv_lt_one_of_one_lt₀ ht1⟩
    have hstrict := Ico_segment_subset_strictNormalSet hX hx₁X
      (mem_normalSet_iff.mpr (mem_centralRaySet_iff.mp ht).2) hinv_Ico
    have ha_eq : (1 - t⁻¹) • x₁ + t⁻¹ • (x₁ + t • v) = a := by
      simp only [v, smul_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul, sub_smul]
      abel
    rw [ha_eq, mem_strictNormalSet_iff] at hstrict
    have hx₂' : x₂ ∈ ({x₁} : Set (PseudoEuclid l p)) := hstrict ▸ hx₂
    exact hne (Set.mem_singleton_iff.mp hx₂').symm
  have hbdd : BddAbove (centralRaySet X x₁ v) := ⟨1, hupper⟩
  have hr_eq : centralRayRadius X x₁ v = 1 := by
    rw [centralRayRadius_eq_sSup_centralRaySet]
    exact le_antisymm (csSup_le ⟨1, h1_mem⟩ hupper) (le_csSup hbdd h1_mem)
  refine mem_centralSet_iff.mpr ⟨x₁, hx₁X, v, hv_cone, hbdd, hr_eq.symm ▸ zero_lt_one, ?_⟩
  rw [hr_eq, one_smul]
  dsimp [v]
  abel

private lemma inner_pos_of_norm_sub_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a x₀ y : E} (hx₀ : x₀ ≠ a) (hdist : ‖y - x₀‖ < ‖x₀ - a‖) : 0 < ⟪y - a, x₀ - a⟫_ℝ := by
  have hnorm_pos : 0 < ‖x₀ - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₀)
  have hcs : |⟪y - x₀, x₀ - a⟫_ℝ| ≤ ‖y - x₀‖ * ‖x₀ - a‖ := abs_real_inner_le_norm _ _
  have hmul : ‖y - x₀‖ * ‖x₀ - a‖ < ‖x₀ - a‖ * ‖x₀ - a‖ :=
    mul_lt_mul_of_pos_right hdist hnorm_pos
  have hdecomp : y - a = (x₀ - a) + (y - x₀) := by abel
  rw [hdecomp, inner_add_left, real_inner_self_eq_norm_sq]
  have hneg : -(‖x₀ - a‖ ^ 2) < ⟪y - x₀, x₀ - a⟫_ℝ := by
    have := (abs_lt.mp (lt_of_le_of_lt hcs hmul)).1
    nlinarith [sq (‖x₀ - a‖)]
  linarith

private lemma nullhomotopic_of_avoid_point {n : ℕ}
    (f₀ : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (p₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (hf₀_ne : ∀ u, f₀ u ≠ p₀) :
    f₀.Nullhomotopic := by
  let ι : C(({p₀}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)),
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ({p₀}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))) :=
    ⟨fun u ↦ ⟨f₀ u, Set.mem_compl_singleton_iff.mpr (hf₀_ne u)⟩, f₀.continuous.subtype_mk _⟩
  have hfac : f₀ = ι.comp g := ContinuousMap.ext fun _ ↦ rfl
  rw [hfac]
  exact (TauCeti.nullhomotopic_inclusion_sphere_compl_singleton p₀).comp_left g

private lemma contradiction_of_sphere_homotopy {n : ℕ}
    (Φ : C(I × sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (h1 : ∀ u, Φ (1, u) = u) (p₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (h0 : ∀ u, Φ (0, u) ≠ p₀) : False := by
  let f₀ : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Φ.comp ⟨fun u ↦ (0, u), continuous_const.prodMk continuous_id⟩
  have hHom : (ContinuousMap.id (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).Homotopic f₀ :=
    ContinuousMap.Homotopic.symm ⟨{
      toContinuousMap := Φ
      map_zero_left := fun _ ↦ rfl
      map_one_left := h1 }⟩
  rcases nullhomotopic_of_avoid_point f₀ p₀ h0 with ⟨c, hnull⟩
  exact not_nullhomotopic_id_sphere n ⟨c, hHom.trans hnull⟩

private noncomputable def radialSegment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (r : ℝ) (mS : sphere (0 : E) 1 → E)
    (z : I × sphere (0 : E) 1) : E :=
  (z.1 : ℝ) • (a + r • (z.2 : E)) + (1 - (z.1 : ℝ)) • mS z.2

private lemma radialSegment_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (r : ℝ) (mS : sphere (0 : E) 1 → E) (hmS_cont : Continuous mS) :
    Continuous (radialSegment a r mS) := by
  unfold radialSegment
  fun_prop

private lemma radialSegment_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (r : ℝ) (mS : sphere (0 : E) 1 → E) (u : sphere (0 : E) 1) :
    radialSegment a r mS (1, u) - a = r • (u : E) := by
  simp [radialSegment]

private lemma radialSegment_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (r : ℝ) (mS : sphere (0 : E) 1 → E) (u : sphere (0 : E) 1) :
    radialSegment a r mS (0, u) - a = mS u - a := by
  simp [radialSegment]

private lemma inner_normalize_neg_lt_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : v ≠ 0) : ⟪normalize (-v), v⟫_ℝ < 0 := by
  rw [NormedSpace.normalize, real_inner_smul_left, inner_neg_left,
    real_inner_self_eq_norm_sq, norm_neg]
  have hpos_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hmul_neg : ‖v‖⁻¹ * -(‖v‖ ^ 2) = -‖v‖ := by
    rw [mul_neg, sq, ← mul_assoc, inv_mul_cancel₀ hpos_norm.ne', one_mul]
  linarith

private lemma not_exists_sphere_homotopy_to_ball {l p : ℕ}
    {a x₀ : PseudoEuclid l p} {r : ℝ} (hr : 0 < r) (hx₀ : x₀ ≠ a)
    (mS : sphere (0 : PseudoEuclid l p) 1 → PseudoEuclid l p) (hmS_cont : Continuous mS)
    (hmS_ne_a : ∀ u, mS u ≠ a) (hS_dist : ∀ u, ‖mS u - x₀‖ < ‖x₀ - a‖)
    (hH_ne : ∀ z : I × sphere (0 : PseudoEuclid l p) 1,
      radialSegment a r mS z - a ≠ 0) :
    False := by
  let Φ : C(I × sphere (0 : PseudoEuclid l p) 1, sphere (0 : PseudoEuclid l p) 1) :=
    TauCeti.normalizeToSphere (fun z ↦ radialSegment a r mS z - a)
      ((radialSegment_continuous a r mS hmS_cont).sub continuous_const) hH_ne
  have hΦ1 : ∀ u, Φ (1, u) = u := fun u ↦ by
    apply Subtype.ext
    rw [TauCeti.coe_normalizeToSphere_apply, radialSegment_one, normalize_smul_of_pos hr,
      normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere u)]
  let p₀ : sphere (0 : PseudoEuclid l p) 1 :=
    ⟨normalize (-(x₀ - a)), mem_sphere_zero_iff_norm.mpr
      (norm_normalize (neg_ne_zero.mpr (sub_ne_zero.mpr hx₀)))⟩
  have hΦ0_ne_p₀ : ∀ u, Φ (0, u) ≠ p₀ := fun u hu ↦ by
    have hval : normalize (mS u - a) = normalize (-(x₀ - a)) := by
      have h0 := congrArg Subtype.val hu
      rwa [TauCeti.coe_normalizeToSphere_apply, radialSegment_zero] at h0
    have hinner_eq := congrArg (fun w : PseudoEuclid l p ↦ ⟪w, x₀ - a⟫_ℝ) hval
    have hlhs_pos : 0 < ⟪normalize (mS u - a), x₀ - a⟫_ℝ := by
      rw [NormedSpace.normalize, real_inner_smul_left]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (hmS_ne_a u))))
        (inner_pos_of_norm_sub_lt hx₀ (hS_dist u))
    have hrhs_neg : ⟪normalize (-(x₀ - a)), x₀ - a⟫_ℝ < 0 :=
      inner_normalize_neg_lt_zero (sub_ne_zero.mpr hx₀)
    exact absurd hinner_eq (ne_of_gt (hrhs_neg.trans hlhs_pos))
  exact contradiction_of_sphere_homotopy Φ hΦ1 p₀ hΦ0_ne_p₀

/-- Second inclusion of Theorem 4.1:
$C_X \subseteq \overline{M_X}$ for any nonempty closed $L$-pseudo-Lipschitz set $X$ with $L < 1$.
-/
theorem centralSet_subset_closure_medialAxis {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hXclosed : IsClosed X) (hXne : X.Nonempty) (hXL : IsPseudoLipschitz L X) (hL : L < 1) :
    centralSet X ⊆ closure (medialAxis X) := by
  intro a ha
  by_contra ha_not_closure
  have hXacausal : IsAcausal X := hXL.isAcausal hL
  rcases mem_centralSet_iff.mp ha with ⟨x₀, hx₀X, v, _, hbdd, hr_pos, ha_eq⟩
  let r_v : ℝ := centralRayRadius X x₀ v
  have hv_ne : v ≠ 0 := ne_zero_of_bddAbove_centralRaySet_of_pos hbdd hr_pos
  have hx₀_closest : x₀ ∈ closestPoints X a := by
    have hmem := (mem_centralRaySet_iff.mp (centralRayRadius_mem_centralRaySet hbdd hr_pos)).2
    rwa [← ha_eq] at hmem
  have hx₀_ne_a : x₀ ≠ a := by
    intro h
    have hsmul : r_v • v = 0 := by
      have h1 : x₀ = x₀ + r_v • v := h.trans ha_eq
      rwa [left_eq_add] at h1
    rcases smul_eq_zero.mp hsmul with hr0 | hv0
    · exact hr_pos.ne' hr0
    · exact hv_ne hv0
  have ha_not_X : a ∉ X := centralSet_subset_compl hXacausal ha
  have ha_not_M : a ∉ medialAxis X := fun hM ↦ ha_not_closure (subset_closure hM)
  have hm_a : closestPoint X a = x₀ := by
    have hsing := closestPoints_eq_singleton_closestPoint ha_not_M ⟨x₀, hx₀_closest⟩
    exact (Set.mem_singleton_iff.mp (hsing ▸ hx₀_closest)).symm
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp
    isClosed_closure.isOpen_compl a ha_not_closure
  have hcont_a : ContinuousAt (closestPoint X) a :=
    continuousAt_closestPoint_of_notMem_medialAxis hXclosed hXne hXL hL ha_not_M
  have hdist_pos : 0 < ‖x₀ - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₀_ne_a)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hcont_a ‖x₀ - a‖ hdist_pos
  let r : ℝ := min δ₁ δ₂ / 2
  have hr : 0 < r := half_pos (lt_min hδ₁ hδ₂)
  have hS_not_M : ∀ u : sphere (0 : PseudoEuclid l p) 1, a + r • (u : PseudoEuclid l p) ∉
      medialAxis X := fun u ↦ by
    have hdist : dist (a + r • (u : PseudoEuclid l p)) a < δ₁ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        norm_eq_of_mem_sphere u, mul_one]
      exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
    exact fun hM ↦ hball₁ hdist (subset_closure hM)
  have hS_dist : ∀ u : sphere (0 : PseudoEuclid l p) 1,
      ‖closestPoint X (a + r • (u : PseudoEuclid l p)) - x₀‖ < ‖x₀ - a‖ := fun u ↦ by
    have hdist : dist (a + r • (u : PseudoEuclid l p)) a < δ₂ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        norm_eq_of_mem_sphere u, mul_one]
      exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
    simpa only [dist_eq_norm, hm_a] using hball₂ hdist
  let mS : sphere (0 : PseudoEuclid l p) 1 → PseudoEuclid l p :=
    fun u ↦ closestPoint X (a + r • (u : PseudoEuclid l p))
  have hmS_cont : Continuous mS := continuous_iff_continuousAt.mpr fun u ↦
    (continuousAt_closestPoint_of_notMem_medialAxis hXclosed hXne hXL hL (hS_not_M u)).comp
      (f := fun z : sphere (0 : PseudoEuclid l p) 1 ↦ a + r • (z : PseudoEuclid l p))
      (Continuous.continuousAt (by fun_prop))
  have hmS_ne_a : ∀ u, mS u ≠ a := fun u heq ↦
    ha_not_X (heq ▸ closestPoints_subset X (a + r • (u : PseudoEuclid l p))
      (closestPoint_mem (nonempty_closestPoints_of_isPseudoLipschitz hXclosed hXne hXL hL _)))
  refine not_exists_sphere_homotopy_to_ball hr hx₀_ne_a mS hmS_cont hmS_ne_a hS_dist ?_
  rintro ⟨t, u⟩ hzero
  have hHa : (t : ℝ) • (a + r • (u : PseudoEuclid l p)) + (1 - (t : ℝ)) • mS u = a :=
    sub_eq_zero.mp hzero
  let y : PseudoEuclid l p := a + r • (u : PseudoEuclid l p)
  have hy_ne : (closestPoints X y).Nonempty :=
    nonempty_closestPoints_of_isPseudoLipschitz hXclosed hXne hXL hL y
  have hm_y_mem : mS u ∈ closestPoints X y := closestPoint_mem hy_ne
  have hm_y_X : mS u ∈ X := closestPoints_subset X y hm_y_mem
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
  · have ha_eq_m : mS u = a := by
      simpa [← ht0] using hHa
    exact ha_not_X (ha_eq_m ▸ hm_y_X)
  · rcases eq_or_lt_of_le t.2.2 with ht1 | ht_lt1
    · have hru0 : r • (u : PseudoEuclid l p) = 0 := by
        have hy_eq_a : a + r • (u : PseudoEuclid l p) = a := by
          simpa [ht1] using hHa
        rwa [add_eq_left] at hy_eq_a
      exact (smul_ne_zero hr.ne' (ne_zero_of_mem_sphere one_ne_zero u)) hru0
    · have hstrict := Ico_segment_subset_strictNormalSet hXacausal hm_y_X
        (mem_normalSet_iff.mpr hm_y_mem) ⟨ht_pos.le, ht_lt1⟩
      have hconv : (1 - (t : ℝ)) • mS u + (t : ℝ) • y = a := by
        rw [add_comm]
        exact hHa
      rw [hconv, mem_strictNormalSet_iff] at hstrict
      have hm_eq_x₀ : mS u = x₀ :=
        (Set.mem_singleton_iff.mp (hstrict ▸ hx₀_closest)).symm
      have hy_ray : y = x₀ + ((t : ℝ)⁻¹ * r_v) • v := by
        have hscale : (t : ℝ) • y = (t : ℝ) • (x₀ + ((t : ℝ)⁻¹ * r_v) • v) := by
          have hrhs : (t : ℝ) • (x₀ + ((t : ℝ)⁻¹ * r_v) • v) = (t : ℝ) • x₀ + r_v • v := by
            rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
          rw [hrhs]
          have hlin : (t : ℝ) • y + (1 - (t : ℝ)) • x₀ = x₀ + r_v • v := by
            have hHa' : (t : ℝ) • y + (1 - (t : ℝ)) • x₀ = a := by
              rw [← hm_eq_x₀]
              exact hHa
            exact hHa'.trans ha_eq
          calc (t : ℝ) • y
              = (x₀ + r_v • v) - (1 - (t : ℝ)) • x₀ := eq_sub_of_add_eq hlin
            _ = (t : ℝ) • x₀ + r_v • v := by
              rw [sub_smul, one_smul]
              abel
        exact smul_right_injective (PseudoEuclid l p) ht_pos.ne' hscale
      have hray_mem : (t : ℝ)⁻¹ * r_v ∈ centralRaySet X x₀ v := by
        refine mem_centralRaySet_iff.mpr ⟨by positivity, ?_⟩
        rw [← hy_ray, ← hm_eq_x₀]
        exact hm_y_mem
      have hle : (t : ℝ)⁻¹ * r_v ≤ r_v := by
        dsimp [r_v]
        rw [centralRayRadius_eq_sSup_centralRaySet]
        exact le_csSup hbdd hray_mem
      have hlt : r_v < (t : ℝ)⁻¹ * r_v :=
        lt_mul_of_one_lt_left hr_pos (one_lt_inv₀ ht_pos |>.mpr ht_lt1)
      exact absurd hle (not_le_of_gt hlt)

/-- Combined statement of Theorem 4.1:
$M_X \subseteq C_X \subseteq \overline{M_X}$. -/
theorem medialAxis_subset_centralSet_subset_closure {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXclosed : IsClosed X) (hXne : X.Nonempty)
    (hXL : IsPseudoLipschitz L X) (hL : L < 1) :
    medialAxis X ⊆ centralSet X ∧ centralSet X ⊆ closure (medialAxis X) :=
  ⟨medialAxis_subset_centralSet (hXL.isAcausal hL),
    centralSet_subset_closure_medialAxis hXclosed hXne hXL hL⟩

end ContainmentTheorem

/-! ### Question 4.2: Germ-Ball Maximality Equivalence (`L288-290`) -/

section GermBallQuestion

/-- Germ-ball maximality near intersection points with $X$: $a \notin X$, `pseudoBall a r ⊆ Xᶜ`,
`closedPseudoBall a r ∩ X` is nonempty, and no `pseudoBall a' r' ⊆ Xᶜ` strictly contains
`pseudoBall a r` on an open neighborhood of `closedPseudoBall a r ∩ X`. -/
def IsGermMaximalBall {l p : ℕ} (X : Set (PseudoEuclid l p)) (a : PseudoEuclid l p)
    (r : ℝ) : Prop :=
  a ∉ X ∧ pseudoBall a r ⊆ Xᶜ ∧ (closedPseudoBall a r ∩ X).Nonempty ∧
    ∀ a' : PseudoEuclid l p, ∀ r' : ℝ, pseudoBall a' r' ⊆ Xᶜ →
      (∃ U : Set (PseudoEuclid l p), IsOpen U ∧ closedPseudoBall a r ∩ X ⊆ U ∧
        pseudoBall a r ∩ U ⊆ pseudoBall a' r' ∩ U) →
      pseudoBall a r = pseudoBall a' r'

/-- Formula for `IsGermMaximalBall`. -/
lemma isGermMaximalBall_def {l p : ℕ} (X : Set (PseudoEuclid l p)) (a : PseudoEuclid l p)
    (r : ℝ) :
    IsGermMaximalBall X a r =
      (a ∉ X ∧ pseudoBall a r ⊆ Xᶜ ∧ (closedPseudoBall a r ∩ X).Nonempty ∧
        ∀ a' : PseudoEuclid l p, ∀ r' : ℝ, pseudoBall a' r' ⊆ Xᶜ →
          (∃ U : Set (PseudoEuclid l p), IsOpen U ∧ closedPseudoBall a r ∩ X ⊆ U ∧
            pseudoBall a r ∩ U ⊆ pseudoBall a' r' ∩ U) →
          pseudoBall a r = pseudoBall a' r') := by rfl

/-- Characterization of `IsGermMaximalBall`. -/
@[simp] lemma isGermMaximalBall_iff {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {a : PseudoEuclid l p} {r : ℝ} :
    IsGermMaximalBall X a r ↔
      a ∉ X ∧ pseudoBall a r ⊆ Xᶜ ∧ (closedPseudoBall a r ∩ X).Nonempty ∧
        ∀ a' : PseudoEuclid l p, ∀ r' : ℝ, pseudoBall a' r' ⊆ Xᶜ →
          (∃ U : Set (PseudoEuclid l p), IsOpen U ∧ closedPseudoBall a r ∩ X ⊆ U ∧
            pseudoBall a r ∩ U ⊆ pseudoBall a' r' ∩ U) →
          pseudoBall a r = pseudoBall a' r' := by exact Iff.rfl

/-- Question 4.2 (`main.tex:288-290`): for every closed nonempty $L$-pseudo-Lipschitz subset
$X \subseteq \mathbb{R}_{(l,p)}$ ($L < 1$), is `centralSet X` equal to the set of centers of
pseudo-balls maximal under germ inclusion near their intersection points with $X$? -/
def centralSetGermBallEquivQuestion (l p : ℕ) : Prop :=
  ∀ {L : ℝ} {X : Set (PseudoEuclid l p)},
    IsClosed X → X.Nonempty → IsPseudoLipschitz L X → L < 1 →
      centralSet X = {a | ∃ r : ℝ, IsGermMaximalBall X a r}

/-- Formula for `centralSetGermBallEquivQuestion`. -/
lemma centralSetGermBallEquivQuestion_def (l p : ℕ) :
    centralSetGermBallEquivQuestion l p =
      (∀ {L : ℝ} {X : Set (PseudoEuclid l p)},
        IsClosed X → X.Nonempty → IsPseudoLipschitz L X → L < 1 →
          centralSet X = {a | ∃ r : ℝ, IsGermMaximalBall X a r}) := by rfl

end GermBallQuestion

end Papers.arxiv_2502_06746
