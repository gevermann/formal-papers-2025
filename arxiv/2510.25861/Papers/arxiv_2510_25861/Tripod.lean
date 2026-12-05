module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Coester, Tze-Yang Poon, "Online
   3-Taxi on General Metrics", arXiv:2510.25861, https://arxiv.org/abs/2510.25861. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Topology.MetricSpace.Kuratowski
import Mathlib.Tactic.Linarith

/-!
# Bridges, Tripods, and Hyperconvex Embedding

This module formalizes bridges, tripods, Lemma `lemma:deformBridges`, and the isometric
embedding of an arbitrary metric space into a normed hyperconvex space containing bridges
for every pair of points and tripods for every triple of points (Section 2 of
`arXiv:2510.25861`).

## Main definitions

- `arm x y z`: Gromov product `(d(x, y) + d(x, z) - d(y, z)) / 2`, the length of the `x`-edge
  of any tripod `B(x, y, z)`.
- `IsBridge x y γ`: an isometric embedding of `[0, d(x, y)]` into the metric space from `x` to `y`.
- `IsTripodCenter x y z e`: `e` satisfies the three tripod equations of `B(x, y, z)`.
- `moveToward u v d`: point at distance `d` along the straight-line bridge from `u` to `v` in a
  real normed space.
- `tripodCenter f g h`: explicit branching point of `B(f, g, h)` in `S →ᵇ ℝ`.

## Main results

- `isTripodCenter_iff_arm`: characterization of branching points via equation `(1)`.
- `deformBridges_arm`, `deformBridges`: Lemma `lemma:deformBridges` (`main.tex:107-109`).
- `isBridge_moveToward`: straight-line segments in any real normed space are isometric bridges.
- `isTripodCenter_tripodCenter`: every triple in `S →ᵇ ℝ` admits a branching point.
- `isTripodCenter_moveToward_two`, `isTripodCenter_moveToward_one`: tripod center preservation
  during continuous movement.
-/

public section

namespace Papers.arxiv_2510_25861

universe u

/-! ### Tripod Arm Lengths and Lemma `lemma:deformBridges` -/

/-- Length of the `x`-edge of the tripod `B(x, y, z)`, i.e., `(xy + xz - yz) / 2` (eq. `(1)`). -/
noncomputable def arm {X : Type u} [PseudoMetricSpace X] (x y z : X) : ℝ :=
  (dist x y + dist x z - dist y z) / 2

theorem arm_eq {X : Type u} [PseudoMetricSpace X] (x y z : X) :
    arm x y z = (dist x y + dist x z - dist y z) / 2 := by rfl

theorem arm_nonneg {X : Type u} [PseudoMetricSpace X] (x y z : X) : 0 ≤ arm x y z := by
  unfold arm
  linarith [dist_triangle y x z, dist_comm y x]

theorem arm_comm {X : Type u} [PseudoMetricSpace X] (x y z : X) : arm x y z = arm x z y := by
  unfold arm
  rw [dist_comm y z]
  ring

theorem arm_add_arm_eq_dist {X : Type u} [PseudoMetricSpace X] (x y z : X) :
    arm x y z + arm y x z = dist x y := by
  unfold arm
  rw [dist_comm y x, dist_comm y z]
  ring

theorem arm_le_dist_left {X : Type u} [PseudoMetricSpace X] (x y z : X) :
    arm x y z ≤ dist x y := by
  linarith [arm_add_arm_eq_dist x y z, arm_nonneg y x z]

theorem arm_le_dist_right {X : Type u} [PseudoMetricSpace X] (x y z : X) :
    arm x y z ≤ dist x z := by
  rw [arm_comm]
  exact arm_le_dist_left x z y

theorem arm_self_left {X : Type u} [PseudoMetricSpace X] (x y : X) : arm x x y = 0 := by
  simp [arm]

theorem arm_self_right {X : Type u} [PseudoMetricSpace X] (x y : X) : arm x y x = 0 := by
  rw [arm_comm]
  exact arm_self_left x y

theorem arm_diag {X : Type u} [PseudoMetricSpace X] (x y : X) : arm x y y = dist x y := by
  simp [arm]

/-- A continuous bridge `B(x, y)` parameterized by arc length `t ∈ [0, d(x, y)]`. -/
def IsBridge {X : Type u} [PseudoMetricSpace X] (x y : X) (γ : ℝ → X) : Prop :=
  γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ t₁ ∈ Set.Icc (0 : ℝ) (dist x y), ∀ t₂ ∈ Set.Icc (0 : ℝ) (dist x y),
      dist (γ t₁) (γ t₂) = |t₁ - t₂|

/-- A point `e` is a center (branching point) of the tripod `B(x, y, z)` if it lies on shortest
paths between every pair of endpoints among `x, y, z` (Section 2, line 101). -/
def IsTripodCenter {X : Type u} [PseudoMetricSpace X] (x y z e : X) : Prop :=
  dist x y = dist x e + dist y e ∧
  dist x z = dist x e + dist e z ∧
  dist y z = dist y e + dist e z

theorem IsTripodCenter.dist_xy {X : Type u} [PseudoMetricSpace X] {x y z e : X}
    (h : IsTripodCenter x y z e) : dist x y = dist x e + dist y e := h.1

theorem IsTripodCenter.dist_xz {X : Type u} [PseudoMetricSpace X] {x y z e : X}
    (h : IsTripodCenter x y z e) : dist x z = dist x e + dist e z := h.2.1

theorem IsTripodCenter.dist_yz {X : Type u} [PseudoMetricSpace X] {x y z e : X}
    (h : IsTripodCenter x y z e) : dist y z = dist y e + dist e z := h.2.2

theorem IsTripodCenter.symm_xy {X : Type u} [PseudoMetricSpace X] {x y z e : X}
    (h : IsTripodCenter x y z e) : IsTripodCenter y x z e :=
  ⟨by rw [dist_comm y x, h.1, add_comm], h.2.2, h.2.1⟩

/-- Equivalence between `IsTripodCenter` and the tripod edge-length formulas (eq. `(1)`). -/
theorem isTripodCenter_iff_arm {X : Type u} [PseudoMetricSpace X] (x y z e : X) :
    IsTripodCenter x y z e ↔
      dist x e = arm x y z ∧ dist y e = arm y x z ∧ dist z e = arm z x y := by
  constructor
  · rintro ⟨hxy, hxz, hyz⟩
    rw [dist_comm e z] at hxz hyz
    have hyx : dist y x = dist x y := dist_comm y x
    have hzx : dist z x = dist x z := dist_comm z x
    have hzy : dist z y = dist y z := dist_comm z y
    refine ⟨?_, ?_, ?_⟩ <;> unfold arm <;> linarith
  · rintro ⟨hx, hy, hz⟩
    unfold IsTripodCenter
    rw [dist_comm e z]
    refine ⟨?_, ?_, ?_⟩
    · rw [hx, hy, arm_add_arm_eq_dist]
    · rw [hx, hz, arm_comm x y z, arm_add_arm_eq_dist]
    · rw [hy, hz, arm_comm y x z, arm_comm z x y, arm_add_arm_eq_dist]

/-- Arm-length form of Lemma `lemma:deformBridges` (`main.tex:107-109`). -/
theorem deformBridges_arm {X : Type u} [PseudoMetricSpace X] (u v w₁ w₂ : X) :
    |arm u v w₁ - arm u v w₂| ≤ dist w₁ w₂ ∧
    |arm v u w₁ - arm v u w₂| ≤ dist w₁ w₂ ∧
    |arm w₁ u v - arm w₂ u v| ≤ dist w₁ w₂ := by
  have hu1 : dist u w₁ - dist u w₂ ≤ dist w₁ w₂ := by
    linarith [dist_triangle u w₂ w₁, dist_comm w₂ w₁]
  have hu2 : -(dist w₁ w₂) ≤ dist u w₁ - dist u w₂ := by linarith [dist_triangle u w₁ w₂]
  have hv1 : dist v w₁ - dist v w₂ ≤ dist w₁ w₂ := by
    linarith [dist_triangle v w₂ w₁, dist_comm w₂ w₁]
  have hv2 : -(dist w₁ w₂) ≤ dist v w₁ - dist v w₂ := by linarith [dist_triangle v w₁ w₂]
  have hw1u : dist w₁ u = dist u w₁ := dist_comm w₁ u
  have hw1v : dist w₁ v = dist v w₁ := dist_comm w₁ v
  have hw2u : dist w₂ u = dist u w₂ := dist_comm w₂ u
  have hw2v : dist w₂ v = dist v w₂ := dist_comm w₂ v
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
    unfold arm <;> linarith

/-- **Lemma `lemma:deformBridges`** (`main.tex:107-109`): if `h₁` and `h₂` are branching points
of `B(u, v, w₁)` and `B(u, v, w₂)`, then corresponding edges differ in length by at most
`d(w₁, w₂)`. -/
theorem deformBridges {X : Type u} [PseudoMetricSpace X] {u v w₁ w₂ h₁ h₂ : X}
    (hh₁ : IsTripodCenter u v w₁ h₁) (hh₂ : IsTripodCenter u v w₂ h₂) :
    |dist u h₁ - dist u h₂| ≤ dist w₁ w₂ ∧
    |dist v h₁ - dist v h₂| ≤ dist w₁ w₂ ∧
    |dist w₁ h₁ - dist w₂ h₂| ≤ dist w₁ w₂ := by
  obtain ⟨hu₁, hv₁, hw₁⟩ := (isTripodCenter_iff_arm u v w₁ h₁).1 hh₁
  obtain ⟨hu₂, hv₂, hw₂⟩ := (isTripodCenter_iff_arm u v w₂ h₂).1 hh₂
  rw [hu₁, hu₂, hv₁, hv₂, hw₁, hw₂]
  exact deformBridges_arm u v w₁ w₂

/-! ### Straight-Line Bridges in Any Real Normed Space -/

/-- Point at distance `t` along the straight-line segment from `u` toward `v` in a real
normed space (for `t ∈ [0, dist u v]`). When `dist u v = 0`, returns `u`. -/
noncomputable def moveToward {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (t : ℝ) : E :=
  if dist u v = 0 then u else u + (t / dist u v) • (v - u)

theorem moveToward_zero {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) :
    moveToward u v 0 = u := by
  simp [moveToward]

theorem moveToward_dist {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) :
    moveToward u v (dist u v) = v := by
  unfold moveToward
  split_ifs with h
  · exact (dist_eq_zero.1 h)
  · rw [div_self h, one_smul, add_sub_cancel]

theorem moveToward_sub_moveToward {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (t₁ t₂ : ℝ) :
    dist (moveToward u v t₁) (moveToward u v t₂) =
      if dist u v = 0 then 0 else |t₁ - t₂| := by
  unfold moveToward
  split_ifs with h
  · simp
  · rw [dist_eq_norm]
    have heq : (u + (t₁ / dist u v) • (v - u)) - (u + (t₂ / dist u v) • (v - u)) =
        ((t₁ - t₂) / dist u v) • (v - u) := by
      rw [add_sub_add_left_eq_sub, ← sub_smul, sub_div]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_div, ← dist_eq_norm',
      abs_of_nonneg (dist_nonneg (x := u) (y := v)), div_mul_cancel₀ _ h]

theorem dist_moveToward_moveToward {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) (dist u v))
    (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) (dist u v)) :
    dist (moveToward u v t₁) (moveToward u v t₂) = |t₁ - t₂| := by
  rw [moveToward_sub_moveToward]
  split_ifs with h
  · have h1 : t₁ = 0 := le_antisymm (h ▸ ht₁.2) ht₁.1
    have h2 : t₂ = 0 := le_antisymm (h ▸ ht₂.2) ht₂.1
    simp [h1, h2]
  · rfl

theorem dist_left_moveToward {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) {t : ℝ} (ht0 : 0 ≤ t) (htd : t ≤ dist u v) :
    dist u (moveToward u v t) = t := by
  have h := dist_moveToward_moveToward u v
    (Set.left_mem_Icc.2 (dist_nonneg (x := u) (y := v))) ⟨ht0, htd⟩
  rw [moveToward_zero, abs_sub_comm, sub_zero, abs_of_nonneg ht0] at h
  exact h

theorem dist_moveToward_right {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) {t : ℝ} (ht0 : 0 ≤ t) (htd : t ≤ dist u v) :
    dist (moveToward u v t) v = dist u v - t := by
  have h := dist_moveToward_moveToward u v ⟨ht0, htd⟩
    (Set.right_mem_Icc.2 (dist_nonneg (x := u) (y := v)))
  rw [moveToward_dist, abs_sub_comm, abs_of_nonneg (by linarith)] at h
  exact h

/-- Straight-line segments in a real normed space are isometric bridges. -/
theorem isBridge_moveToward {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) :
    IsBridge u v (moveToward u v) :=
  ⟨moveToward_zero u v, moveToward_dist u v, fun _ h₁ _ h₂ ↦ dist_moveToward_moveToward u v h₁ h₂⟩

theorem continuous_moveToward {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) : Continuous (moveToward u v) := by
  unfold moveToward
  split_ifs
  · exact continuous_const
  · exact continuous_const.add ((continuous_id.div_const _).smul continuous_const)

theorem moveToward_moveToward {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) {s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hst : s + t ≤ dist u v) :
    moveToward (moveToward u v s) v t = moveToward u v (s + t) := by
  by_cases hd : dist u v = 0
  · simp [moveToward, hd]
  · have hrem : dist (moveToward u v s) v = dist u v - s :=
      dist_moveToward_right u v hs0 (by linarith)
    by_cases hrem0 : dist u v - s = 0
    · have ht : t = 0 := by linarith
      rw [ht, moveToward_zero, add_zero]
    · have hrem_ne : dist (moveToward u v s) v ≠ 0 := by rw [hrem]; exact hrem0
      conv_lhs => rw [moveToward, ite_eq_right hrem_ne]
      rw [hrem]
      simp only [moveToward, hd, ↓reduceIte]
      have hsub : v - (u + (s / dist u v) • (v - u)) =
          ((dist u v - s) / dist u v) • (v - u) := by
        calc
          v - (u + (s / dist u v) • (v - u))
              = (1 : ℝ) • (v - u) - (s / dist u v) • (v - u) := by simp [sub_add_eq_sub_sub]
          _ = (1 - s / dist u v) • (v - u) := by rw [sub_smul]
          _ = ((dist u v - s) / dist u v) • (v - u) := by
            congr 1; field_simp [hd]
      rw [hsub, smul_smul, add_assoc, ← add_smul]
      congr 2
      field_simp [hd, hrem0]

/-! ### Preservation of Tripod Centers Under Bridge Movement -/

/-- Moving both `x` and `y` toward a tripod center `e` along straight bridges preserves `e` as
a tripod center of `(x', y', r)`. -/
theorem isTripodCenter_moveToward_two {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y r e : E} (he : IsTripodCenter x y r e) {tx ty : ℝ}
    (htx0 : 0 ≤ tx) (htx : tx ≤ dist x e) (hty0 : 0 ≤ ty) (hty : ty ≤ dist y e) :
    IsTripodCenter (moveToward x e tx) (moveToward y e ty) r e := by
  set x' := moveToward x e tx
  set y' := moveToward y e ty
  have hx'e : dist x' e = dist x e - tx := dist_moveToward_right x e htx0 htx
  have hy'e : dist y' e = dist y e - ty := dist_moveToward_right y e hty0 hty
  have hxx' : dist x x' = tx := dist_left_moveToward x e htx0 htx
  have hyy' : dist y y' = ty := dist_left_moveToward y e hty0 hty
  obtain ⟨hxy, hxr, hyr⟩ := he
  refine ⟨le_antisymm (dist_triangle_right x' y' e) ?_,
    le_antisymm (dist_triangle x' e r) ?_, le_antisymm (dist_triangle y' e r) ?_⟩
  · have htri : dist x y ≤ dist x x' + dist x' y' + dist y' y := by
      calc dist x y ≤ dist x y' + dist y' y := dist_triangle x y' y
        _ ≤ dist x x' + dist x' y' + dist y' y := by linarith [dist_triangle x x' y']
    rw [dist_comm y' y] at htri
    linarith
  · linarith [dist_triangle x x' r]
  · linarith [dist_triangle y y' r]

/-- Moving a single unobstructed taxi sitting at `e = x` toward `r` along `B(e, r)` keeps
the moving taxi as the branching point of `B(x', y, r)`. -/
theorem isTripodCenter_moveToward_one {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y r : E} (he : IsTripodCenter x y r x) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ dist x r) :
    IsTripodCenter (moveToward x r t) y r (moveToward x r t) := by
  set x' := moveToward x r t
  have hxx' : dist x x' = t := dist_left_moveToward x r ht0 ht
  have hx'r : dist x' r = dist x r - t := dist_moveToward_right x r ht0 ht
  obtain ⟨_, _, hyr⟩ := he
  have hyx' : dist y x' = dist y x + t := by
    apply le_antisymm
    · linarith [dist_triangle y x x']
    · linarith [dist_triangle y x' r]
  refine ⟨by rw [dist_self, zero_add, dist_comm], by rw [dist_self, zero_add], ?_⟩
  linarith

/-! ### Explicit Tripod Centers in `BoundedContinuousFunction S ℝ` (Hyperconvex Ambient Space) -/

/-- Explicit branching point of `B(f, g, h)` in the Banach space `BoundedContinuousFunction S ℝ`
of bounded continuous real-valued functions on `S` (using hyperconvexity of `ℓ^∞`). -/
noncomputable def tripodCenter {S : Type u} [TopologicalSpace S]
    (f g h : BoundedContinuousFunction S ℝ) : BoundedContinuousFunction S ℝ :=
  let rf := arm f g h
  let rg := arm g f h
  let rh := arm h f g
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p ↦ max (f p - rf) (max (g p - rg) (h p - rh)))
    ((f.continuous.sub continuous_const).max
      ((g.continuous.sub continuous_const).max (h.continuous.sub continuous_const)))
    (‖f‖ + rf)
    (fun p ↦ by
      have hfg : |f p - g p| ≤ dist f g := by
        simpa [Real.norm_eq_abs] using
          BoundedContinuousFunction.abs_sub_coe_le_dist (f := f) (g := g) (x := p)
      have hfh : |f p - h p| ≤ dist f h := by
        simpa [Real.norm_eq_abs] using
          BoundedContinuousFunction.abs_sub_coe_le_dist (f := f) (g := h) (x := p)
      have hrf_rg : rf + rg = dist f g := arm_add_arm_eq_dist f g h
      have hrf_rh : rf + rh = dist f h := by
        change arm f g h + arm h f g = dist f h
        rw [arm_comm f g h]
        exact arm_add_arm_eq_dist f h g
      have hval_ge : f p - rf ≤ max (f p - rf) (max (g p - rg) (h p - rh)) := le_max_left _ _
      have hval_le : max (f p - rf) (max (g p - rg) (h p - rh)) ≤ f p + rf := by
        apply max_le
        · linarith [arm_nonneg f g h]
        · apply max_le
          · linarith [(abs_le.1 hfg).1]
          · linarith [(abs_le.1 hfh).1]
      have hf_norm : |f p| ≤ ‖f‖ := by
        simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm f p
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(abs_le.1 hf_norm).1], by linarith [(abs_le.1 hf_norm).2]⟩)

theorem tripodCenter_apply {S : Type u} [TopologicalSpace S]
    (f g h : BoundedContinuousFunction S ℝ) (p : S) :
    tripodCenter f g h p =
      max (f p - arm f g h) (max (g p - arm g f h) (h p - arm h f g)) := by
  unfold tripodCenter
  rfl

/-- Every triple of points in `BoundedContinuousFunction S ℝ` has `tripodCenter f g h` as an
exact tripod center. -/
theorem isTripodCenter_tripodCenter {S : Type u} [TopologicalSpace S]
    (f g h : BoundedContinuousFunction S ℝ) :
    IsTripodCenter f g h (tripodCenter f g h) := by
  set e := tripodCenter f g h
  have hdist_le : ∀ (a : BoundedContinuousFunction S ℝ) (r : ℝ), 0 ≤ r →
      (∀ p, |a p - e p| ≤ r) → dist a e ≤ r := by
    intro a r hr hbound
    rw [dist_eq_norm, BoundedContinuousFunction.norm_le hr]
    intro p
    simpa [Real.norm_eq_abs] using hbound p
  have hfe : dist f e ≤ arm f g h := by
    refine hdist_le f (arm f g h) (arm_nonneg f g h) (fun p ↦ abs_le.2 ⟨?_, ?_⟩)
    · have hfg : |f p - g p| ≤ dist f g := by
        simpa [Real.norm_eq_abs] using
          BoundedContinuousFunction.abs_sub_coe_le_dist (f := f) (g := g) (x := p)
      have hfh : |f p - h p| ≤ dist f h := by
        simpa [Real.norm_eq_abs] using
          BoundedContinuousFunction.abs_sub_coe_le_dist (f := f) (g := h) (x := p)
      have hfg_sum : arm f g h + arm g f h = dist f g := arm_add_arm_eq_dist f g h
      have hfh_sum : arm f g h + arm h f g = dist f h := by
        simpa [arm_comm f g h] using arm_add_arm_eq_dist f h g
      have hle : e p ≤ f p + arm f g h := by
        rw [tripodCenter_apply]
        exact max_le (by linarith [arm_nonneg f g h])
          (max_le (by linarith [(abs_le.1 hfg).1]) (by linarith [(abs_le.1 hfh).1]))
      linarith
    · have hge : f p - arm f g h ≤ e p := le_max_left _ _
      linarith
  have hge : dist g e ≤ arm g f h := by
    refine hdist_le g (arm g f h) (arm_nonneg g f h) (fun p ↦ abs_le.2 ⟨?_, ?_⟩)
    · have hgf : |g p - f p| ≤ dist g f := by
        simpa [Real.norm_eq_abs] using
          BoundedContinuousFunction.abs_sub_coe_le_dist (f := g) (g := f) (x := p)
      have hgh : |g p - h p| ≤ dist g h := by
        simpa [Real.norm_eq_abs] using
          BoundedContinuousFunction.abs_sub_coe_le_dist (f := g) (g := h) (x := p)
      have hgf_sum : arm g f h + arm f g h = dist g f := arm_add_arm_eq_dist g f h
      have hgh_sum : arm g f h + arm h f g = dist g h := by
        simpa [arm_comm g f h, arm_comm h f g] using arm_add_arm_eq_dist g h f
      have hle : e p ≤ g p + arm g f h := by
        rw [tripodCenter_apply]
        exact max_le (by linarith [(abs_le.1 hgf).1])
          (max_le (by linarith [arm_nonneg g f h]) (by linarith [(abs_le.1 hgh).1]))
      linarith
    · have hge' : g p - arm g f h ≤ e p := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
  have hhe : dist h e ≤ arm h f g := by
    refine hdist_le h (arm h f g) (arm_nonneg h f g) (fun p ↦ abs_le.2 ⟨?_, ?_⟩)
    · have hhf : |h p - f p| ≤ dist h f := by
        simpa [Real.norm_eq_abs] using
          BoundedContinuousFunction.abs_sub_coe_le_dist (f := h) (g := f) (x := p)
      have hhg : |h p - g p| ≤ dist h g := by
        simpa [Real.norm_eq_abs] using
          BoundedContinuousFunction.abs_sub_coe_le_dist (f := h) (g := g) (x := p)
      have hhf_sum : arm h f g + arm f g h = dist h f := by
        simpa [arm_comm f g h] using arm_add_arm_eq_dist h f g
      have hhg_sum : arm h f g + arm g f h = dist h g := by
        simpa [arm_comm h f g, arm_comm g f h] using arm_add_arm_eq_dist h g f
      have hle : e p ≤ h p + arm h f g := by
        rw [tripodCenter_apply]
        exact max_le (by linarith [(abs_le.1 hhf).1])
          (max_le (by linarith [(abs_le.1 hhg).1]) (by linarith [arm_nonneg h f g]))
      linarith
    · have hge' : h p - arm h f g ≤ e p := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
  have hfg_sum : arm f g h + arm g f h = dist f g := arm_add_arm_eq_dist f g h
  have hfh_sum : arm f g h + arm h f g = dist f h := by
    simpa [arm_comm f g h] using arm_add_arm_eq_dist f h g
  have hgh_sum : arm g f h + arm h f g = dist g h := by
    simpa [arm_comm g f h, arm_comm h f g] using arm_add_arm_eq_dist g h f
  refine ⟨le_antisymm (dist_triangle_right f g e) (by linarith),
    le_antisymm (dist_triangle f e h) (by rw [dist_comm e h]; linarith),
    le_antisymm (dist_triangle g e h) (by rw [dist_comm e h]; linarith)⟩

end Papers.arxiv_2510_25861
