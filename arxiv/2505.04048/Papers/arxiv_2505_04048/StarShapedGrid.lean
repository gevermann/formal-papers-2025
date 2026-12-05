module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Munch, Elena Xinyi Wang, Carola
   Wenk, "The Kinetic Hourglass Data Structure for Computing the Bottleneck Distance of Dynamic
   Data", arXiv:2505.04048, https://arxiv.org/abs/2505.04048. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04048.StarShapedTransition

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Periodic Critical-Angle Grid, Tracing, and Zero-Cycle Theorem

This module builds the periodic critical-angle grid and proves the Zero-Cycle Theorem needed for
the global monodromy assembly in `StarShapedMonodromy.lean`:

- **Angle wrapping & `2π`-shift invariance**: `wrapTwoPi`, `wrapFrom`, and exact `2π`-shift laws
  for `unitVec`, `perpVec`, `genericOrder`, `IsRightState`, `pairAngle`, and `vertexPairCurve`.
- **Periodic critical-angle grid**: `CritGrid` (`crit (i + M) = crit i + 2π`, `M ≥ 8`, step
  `≤ π / 4`, regular open intervals) and `exists_critGrid`.
- **Periodic transition steps & tracing**: `PeriodicSteps`, `exists_periodicSteps`, `gridD`,
  `traceFwd`, `traceBwd`, and exact forward/backward inverse laws.
- **Zero-Cycle Theorem (`traceFwd_M_eq_none`, `traceBwd_M_eq_none`)**: no finite persistence pair
  can survive a full `2π` rotation (`g.M` grid steps), proved from `state_mono`, `angle_mono`, and
  `switch_bounds`.
-/

public section

namespace Papers.arxiv_2505_04048

open SimpleGraph

/-! ## Integer Division Helper and `2π`-Wrapping -/

/-- Uniqueness of Euclidean division on `ℤ`. -/
theorem int_ediv_emod_unique {a m q r : ℤ} (hm : 0 < m)
    (heq : a = m * q + r) (hr0 : 0 ≤ r) (hrm : r < m) :
    a / m = q ∧ a % m = r := by
  have h := Int.mul_ediv_add_emod a m
  have h0 := Int.emod_nonneg a (ne_of_gt hm)
  have h1 := Int.emod_lt_of_pos a hm
  have hq : a / m = q := by nlinarith
  exact ⟨hq, by nlinarith⟩

/-- Wrap a real angle into `[0, 2π)`. -/
noncomputable def wrapTwoPi (x : ℝ) : ℝ :=
  x - 2 * Real.pi * (⌊x / (2 * Real.pi)⌋ : ℝ)

private theorem two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

theorem wrapTwoPi_nonneg (x : ℝ) : 0 ≤ wrapTwoPi x := by
  unfold wrapTwoPi
  have h := Int.floor_le (x / (2 * Real.pi))
  have h2 := mul_le_mul_of_nonneg_left h (le_of_lt two_pi_pos)
  rw [mul_div_cancel₀ _ (ne_of_gt two_pi_pos)] at h2
  linarith

theorem wrapTwoPi_lt (x : ℝ) : wrapTwoPi x < 2 * Real.pi := by
  unfold wrapTwoPi
  have h := Int.lt_floor_add_one (x / (2 * Real.pi))
  have h2 := mul_lt_mul_of_pos_left h two_pi_pos
  rw [mul_div_cancel₀ _ (ne_of_gt two_pi_pos)] at h2
  linarith

theorem wrapTwoPi_add_int_mul (x : ℝ) (k : ℤ) :
    wrapTwoPi (x + (k : ℝ) * (2 * Real.pi)) = wrapTwoPi x := by
  unfold wrapTwoPi
  have hdiv : (x + (k : ℝ) * (2 * Real.pi)) / (2 * Real.pi) = x / (2 * Real.pi) + (k : ℝ) := by
    field_simp [ne_of_gt two_pi_pos]
  rw [hdiv, Int.floor_add_intCast]
  push_cast
  ring

theorem wrapTwoPi_eq_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 2 * Real.pi) :
    wrapTwoPi x = x := by
  unfold wrapTwoPi
  have hfl : ⌊x / (2 * Real.pi)⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg h0 (le_of_lt two_pi_pos), (div_lt_one two_pi_pos).mpr h1⟩
  rw [hfl]
  simp

/-- Wrap a real angle into `[a, a + 2π)`. -/
noncomputable def wrapFrom (a θ : ℝ) : ℝ :=
  a + wrapTwoPi (θ - a)

theorem wrapFrom_ge (a θ : ℝ) : a ≤ wrapFrom a θ := by
  unfold wrapFrom; linarith [wrapTwoPi_nonneg (θ - a)]

theorem wrapFrom_lt (a θ : ℝ) : wrapFrom a θ < a + 2 * Real.pi := by
  unfold wrapFrom; linarith [wrapTwoPi_lt (θ - a)]

theorem wrapFrom_add_int_mul (a θ : ℝ) (k : ℤ) :
    wrapFrom a (θ + (k : ℝ) * (2 * Real.pi)) = wrapFrom a θ := by
  unfold wrapFrom
  rw [show θ + (k : ℝ) * (2 * Real.pi) - a = (θ - a) + (k : ℝ) * (2 * Real.pi) by ring,
    wrapTwoPi_add_int_mul]

theorem wrapFrom_add_two_pi (a θ : ℝ) :
    wrapFrom a (θ + 2 * Real.pi) = wrapFrom a θ := by
  have h := wrapFrom_add_int_mul a θ 1
  simpa using h

theorem wrapFrom_eq_self {a θ : ℝ} (h0 : a ≤ θ) (h1 : θ < a + 2 * Real.pi) :
    wrapFrom a θ = θ := by
  unfold wrapFrom
  rw [wrapTwoPi_eq_self (by linarith) (by linarith)]
  ring

theorem wrapFrom_sub_int_mul (a θ : ℝ) :
    ∃ k : ℤ, wrapFrom a θ = θ + (k : ℝ) * (2 * Real.pi) := by
  refine ⟨-⌊(θ - a) / (2 * Real.pi)⌋, ?_⟩
  unfold wrapFrom wrapTwoPi
  push_cast
  ring

/-! ## `2π`-Shift Invariance Lemmas -/

theorem unitVec_add_int_mul_two_pi (θ : ℝ) (q : ℤ) :
    unitVec (θ + (q : ℝ) * (2 * Real.pi)) = unitVec θ := by
  ext i
  fin_cases i
  · change (unitVec (θ + (q : ℝ) * (2 * Real.pi))) 0 = (unitVec θ) 0
    rw [unitVec_apply_zero, unitVec_apply_zero, Real.cos_add_int_mul_two_pi]
  · change (unitVec (θ + (q : ℝ) * (2 * Real.pi))) 1 = (unitVec θ) 1
    rw [unitVec_apply_one, unitVec_apply_one, Real.sin_add_int_mul_two_pi]

theorem perpVec_add_int_mul_two_pi (θ : ℝ) (q : ℤ) :
    perpVec (θ + (q : ℝ) * (2 * Real.pi)) = perpVec θ := by
  ext i
  fin_cases i
  · change (perpVec (θ + (q : ℝ) * (2 * Real.pi))) 0 = (perpVec θ) 0
    rw [perpVec_apply_zero, perpVec_apply_zero, Real.sin_add_int_mul_two_pi]
  · change (perpVec (θ + (q : ℝ) * (2 * Real.pi))) 1 = (perpVec θ) 1
    rw [perpVec_apply_one, perpVec_apply_one, Real.cos_add_int_mul_two_pi]

theorem genericOrder_add_int_mul_two_pi {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {θ : ℝ} (hgen : IsGenericAngle K θ) (q : ℤ) :
    genericOrder K hfin (θ + (q : ℝ) * (2 * Real.pi)) = genericOrder K hfin θ := by
  have hgen' : IsGenericAngle K (θ + (q : ℝ) * (2 * Real.pi)) := by
    rw [isGenericAngle_iff]
    intro u v hne; rw [unitVec_add_int_mul_two_pi]; exact (isGenericAngle_iff.mp hgen) u v hne
  exact genericOrder_eq_of_same_lt hfin hgen' hgen fun u v => by
    rw [unitVec_add_int_mul_two_pi]

theorem radialSlope_add_int_mul_two_pi (center : Plane) (θ : ℝ) (x : Plane) (q : ℤ) :
    radialSlope center (θ + (q : ℝ) * (2 * Real.pi)) x = radialSlope center θ x := by
  rw [radialSlope_eq, radialSlope_eq, perpVec_add_int_mul_two_pi, unitVec_add_int_mul_two_pi]

theorem unwrappedAngle_add_int_mul_two_pi (center : Plane) (θ : ℝ) (x : Plane) (q : ℤ) :
    unwrappedAngle center (θ + (q : ℝ) * (2 * Real.pi)) x =
      unwrappedAngle center θ x + (q : ℝ) * (2 * Real.pi) := by
  rw [unwrappedAngle_eq, unwrappedAngle_eq, radialSlope_add_int_mul_two_pi]
  ring

theorem isRightState_add_int_mul_two_pi {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) (center : Plane) {θ : ℝ} (hgen : IsGenericAngle K θ)
    (q : ℤ) (p : K.vertices × K.vertices) :
    IsRightState K hfin center (θ + (q : ℝ) * (2 * Real.pi)) p ↔
      IsRightState K hfin center θ p := by
  have hord := genericOrder_add_int_mul_two_pi hfin hgen q
  rw [isRightState_iff, isRightState_iff]
  dsimp only
  have haux : ∀ (ord₂ : List K.vertices), genericOrder K hfin θ = ord₂ →
      ((∃ (m : Fin ord₂.length)
          (c_b c_old : (prefixGraph (oneSkeleton K) ord₂ m.1).ConnectedComponent),
          c_b ∈ adjPrevComps (oneSkeleton K) ord₂ m ∧
          c_old ∈ adjPrevComps (oneSkeleton K) ord₂ m ∧
          (∀ c ∈ adjPrevComps (oneSkeleton K) ord₂ m, compBirthIdx c_old ≤ compBirthIdx c) ∧
          compBirthVert c_b = p.1 ∧ ord₂[m] = p.2 ∧
          PrefixCompSlopeLt center (θ + (q : ℝ) * (2 * Real.pi)) c_b c_old) ↔
       (∃ (m : Fin (genericOrder K hfin θ).length)
          (c_b c_old : (prefixGraph (oneSkeleton K)
            (genericOrder K hfin θ) m.1).ConnectedComponent),
          c_b ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ) m ∧
          c_old ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ) m ∧
          (∀ c ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ) m,
            compBirthIdx c_old ≤ compBirthIdx c) ∧
          compBirthVert c_b = p.1 ∧ (genericOrder K hfin θ)[m] = p.2 ∧
          PrefixCompSlopeLt center θ c_b c_old)) := by
    intro ord₂ heq; subst heq
    simp only [prefixCompSlopeLt_iff, radialSlope_add_int_mul_two_pi]
  exact haux (genericOrder K hfin (θ + (q : ℝ) * (2 * Real.pi))) hord.symm

private theorem finset_max'_congr {s t : Finset ℝ} (hst : s = t) (hs : s.Nonempty) :
    s.max' hs = t.max' (hst ▸ hs) := by subst hst; rfl

private theorem finset_min'_congr {s t : Finset ℝ} (hst : s = t) (hs : s.Nonempty) :
    s.min' hs = t.min' (hst ▸ hs) := by subst hst; rfl

private theorem finset_max'_image_add {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (c : ℝ) :
    (s.image fun a => f a + c).max' (hs.image _) = (s.image f).max' (hs.image _) + c := by
  refine le_antisymm ?_ ?_
  · refine Finset.max'_le _ _ _ fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    linarith [Finset.le_max' (s.image f) (f a) (Finset.mem_image_of_mem f ha)]
  · obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp (Finset.max'_mem (s.image f) (hs.image _))
    rw [← hfa]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun x => f x + c) ha)

private theorem finset_min'_image_add {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (c : ℝ) :
    (s.image fun a => f a + c).min' (hs.image _) = (s.image f).min' (hs.image _) + c := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp (Finset.min'_mem (s.image f) (hs.image _))
    rw [← hfa]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun x => f x + c) ha)
  · refine Finset.le_min' _ _ _ fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    linarith [Finset.min'_le (s.image f) (f a) (Finset.mem_image_of_mem f ha)]

theorem pairAngle_add_int_mul_two_pi_of_mem {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) (center : Plane) {θ : ℝ} (hgen : IsGenericAngle K θ)
    (q : ℤ) {p : K.vertices × K.vertices}
    (hp : let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
      p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ)) :
    pairAngle K hfin center (θ + (q : ℝ) * (2 * Real.pi)) p =
      pairAngle K hfin center θ p + (q : ℝ) * (2 * Real.pi) := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  by_cases hne : p.2.1 ≠ center
  · rw [pairAngle_eq_type1 hfin center _ hne, pairAngle_eq_type1 hfin center _ hne,
      unwrappedAngle_add_int_mul_two_pi]
  · push Not at hne
    have hord := genericOrder_add_int_mul_two_pi hfin hgen q
    have hstat := isRightState_add_int_mul_two_pi hfin center hgen q p
    obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ p).mp hp
    obtain ⟨c_b, _, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ m p).mp hm
    have hpb : compBirthVert c_b = p.1 := (congrArg Prod.fst hpeq).symm
    have hpd : (genericOrder K hfin θ)[m] = p.2 := (congrArg Prod.snd hpeq).symm
    have haux : ∀ (ord₂ : List K.vertices), genericOrder K hfin θ = ord₂ →
        ∃ (m₂ : Fin ord₂.length)
          (c₂ : (prefixGraph (oneSkeleton K) ord₂ m₂.1).ConnectedComponent),
          compBirthVert c₂ = p.1 ∧ ord₂[m₂] = p.2 ∧
          compVertFinset hfin c₂ = compVertFinset hfin c_b := by
      intro ord₂ heq; subst heq; exact ⟨m, c_b, hpb, hpd, rfl⟩
    obtain ⟨m₂, c₂, hpb₂, hpd₂, hset₂⟩ :=
      haux (genericOrder K hfin (θ + (q : ℝ) * (2 * Real.pi))) hord.symm
    rw [pairAngle_eq_type2 hfin center _ hne hpb₂ hpd₂,
      pairAngle_eq_type2 hfin center _ hne hpb hpd]
    have himg : (compVertFinset hfin c₂).image
          (fun v : K.vertices => unwrappedAngle center (θ + (q : ℝ) * (2 * Real.pi)) v.1) =
        (compVertFinset hfin c_b).image
          (fun v : K.vertices => unwrappedAngle center θ v.1 + (q : ℝ) * (2 * Real.pi)) := by
      rw [hset₂]
      refine Finset.image_congr fun v _ => unwrappedAngle_add_int_mul_two_pi center θ v.1 q
    by_cases hr : IsRightState K hfin center θ p
    · have hr' := hstat.mpr hr
      simp only [hr, hr', ↓reduceIte]
      exact (finset_max'_congr himg ((compVertFinset_nonempty hfin c₂).image _)).trans
        (finset_max'_image_add (compVertFinset hfin c_b) (compVertFinset_nonempty hfin c_b)
          (fun v : K.vertices => unwrappedAngle center θ v.1) ((q : ℝ) * (2 * Real.pi)))
    · have hr' : ¬IsRightState K hfin center (θ + (q : ℝ) * (2 * Real.pi)) p := mt hstat.mp hr
      simp only [hr, hr', ↓reduceIte]
      exact (finset_min'_congr himg ((compVertFinset_nonempty hfin c₂).image _)).trans
        (finset_min'_image_add (compVertFinset hfin c_b) (compVertFinset_nonempty hfin c_b)
          (fun v : K.vertices => unwrappedAngle center θ v.1) ((q : ℝ) * (2 * Real.pi)))

theorem vertexPairCurve_add_int_mul_two_pi (a b : Plane) (θ : ℝ) (q : ℤ) :
    vertexPairCurve a b (θ + (q : ℝ) * (2 * Real.pi)) = vertexPairCurve a b θ := by
  rw [vertexPairCurve_eq, vertexPairCurve_eq, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

/-! ## Periodic Critical-Angle Grid -/

private noncomputable def zeroAngle (w : Plane) : ℝ :=
  if w 1 = 0 then Real.pi / 2 else Real.arctan (-w 0 / w 1)

private theorem wrapTwoPi_eq_of_heightFn_eq_zero {w : Plane} (hw : w ≠ 0) {θ : ℝ}
    (h0 : heightFn (unitVec θ) w = 0) :
    wrapTwoPi θ = wrapTwoPi (zeroAngle w) ∨
      wrapTwoPi θ = wrapTwoPi (zeroAngle w + Real.pi) := by
  have hsin0 : Real.sin (θ - zeroAngle w) = 0 := by
    by_cases hw1 : w 1 = 0
    · have hw0 : w 0 ≠ 0 := by
        intro h0'; apply hw; ext i; fin_cases i
        · exact h0'
        · exact hw1
      rw [heightFn_unitVec, hw1, zero_mul, add_zero] at h0
      have hcos : Real.cos θ = 0 := (mul_eq_zero.mp h0).resolve_left hw0
      simp only [zeroAngle, hw1, ↓reduceIte, Real.sin_sub_pi_div_two, hcos, neg_zero]
    · simp only [zeroAngle, hw1, ↓reduceIte]
      set α := Real.arctan (-w 0 / w 1)
      have hcos_pos : 0 < Real.cos α :=
        Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
      have htan : Real.sin α / Real.cos α = -w 0 / w 1 := by
        rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
      have hws : w 1 * Real.sin α = -w 0 * Real.cos α := by
        have h1 := (div_eq_div_iff (ne_of_gt hcos_pos) hw1).mp htan
        linarith
      have hmul : w 1 * Real.sin (θ - α) = 0 := by
        rw [Real.sin_sub]
        have hcoord : w 0 * Real.cos θ + w 1 * Real.sin θ = 0 := by
          rwa [heightFn_unitVec] at h0
        linear_combination Real.cos α * hcoord - Real.cos θ * hws
      exact (mul_eq_zero.mp hmul).resolve_left hw1
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
  have hθ : θ = zeroAngle w + (k : ℝ) * Real.pi := by linarith
  have hdiv : 2 * (k / 2) + k % 2 = k := Int.mul_ediv_add_emod k 2
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with hm | hm
  · left
    have hk_eq : (k : ℝ) * Real.pi = ((k / 2 : ℤ) : ℝ) * (2 * Real.pi) := by
      have hk2 : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : k = 2 * (k / 2))
      rw [hk2]; ring
    rw [hθ, hk_eq, wrapTwoPi_add_int_mul]
  · right
    have hk_eq : zeroAngle w + (k : ℝ) * Real.pi =
        (zeroAngle w + Real.pi) + ((k / 2 : ℤ) : ℝ) * (2 * Real.pi) := by
      have hk2 : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) + 1 := by
        exact_mod_cast (by omega : k = 2 * (k / 2) + 1)
      rw [hk2]; ring
    rw [hθ, hk_eq, wrapTwoPi_add_int_mul]

/-- Periodic critical-angle grid separating regular open intervals of span `≤ π / 4`. -/
structure CritGrid (K : Geometry.SimplicialComplex ℝ Plane) (center : Plane) where
  /-- Number of grid intervals per `2π` period (`M ≥ 8`). -/
  M : ℕ
  /-- At least 8 grid intervals (anchored at multiples of `π / 4`). -/
  hM : 8 ≤ M
  /-- Strictly increasing periodic grid of critical and anchor angles. -/
  crit : ℤ → ℝ
  /-- Exact `2π`-periodicity of `crit`. -/
  crit_periodic : ∀ i : ℤ, crit (i + M) = crit i + 2 * Real.pi
  /-- Strict monotonicity of `crit`. -/
  crit_strictMono : StrictMono crit
  /-- Each grid cell has width `≤ π / 4`. -/
  crit_step_le : ∀ i : ℤ, crit (i + 1) - crit i ≤ Real.pi / 4
  /-- Every interior angle in `(crit i, crit (i + 1))` is regular. -/
  reg_Ioo : ∀ i : ℤ, ∀ θ ∈ Set.Ioo (crit i) (crit (i + 1)), IsRegularAngle K center θ

/-- Midpoint of grid cell `i`. -/
noncomputable def CritGrid.mid {K : Geometry.SimplicialComplex ℝ Plane} {center : Plane}
    (g : CritGrid K center) (i : ℤ) : ℝ :=
  (g.crit i + g.crit (i + 1)) / 2

theorem CritGrid.crit_add_mul {K : Geometry.SimplicialComplex ℝ Plane} {center : Plane}
    (g : CritGrid K center) (i : ℤ) (q : ℤ) :
    g.crit (i + q * (g.M : ℤ)) = g.crit i + (q : ℝ) * (2 * Real.pi) := by
  induction q using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : i + ((n : ℤ) + 1) * (g.M : ℤ) = (i + (n : ℤ) * (g.M : ℤ)) + (g.M : ℤ) := by ring
    rw [h1, g.crit_periodic, ih]
    push_cast; ring
  | pred n ih =>
    have h1 : i + (-(n : ℤ) - 1) * (g.M : ℤ) + (g.M : ℤ) = i + (-(n : ℤ)) * (g.M : ℤ) := by ring
    have h2 := g.crit_periodic (i + (-(n : ℤ) - 1) * (g.M : ℤ))
    rw [h1, ih] at h2
    push_cast at h2 ⊢; linarith

theorem CritGrid.mid_add_mul {K : Geometry.SimplicialComplex ℝ Plane} {center : Plane}
    (g : CritGrid K center) (i : ℤ) (q : ℤ) :
    g.mid (i + q * (g.M : ℤ)) = g.mid i + (q : ℝ) * (2 * Real.pi) := by
  unfold CritGrid.mid
  rw [show i + q * (g.M : ℤ) + 1 = (i + 1) + q * (g.M : ℤ) by ring,
    g.crit_add_mul, g.crit_add_mul]
  ring

theorem CritGrid.mid_periodic {K : Geometry.SimplicialComplex ℝ Plane} {center : Plane}
    (g : CritGrid K center) (i : ℤ) :
    g.mid (i + g.M) = g.mid i + 2 * Real.pi := by
  have h := g.mid_add_mul i 1
  simpa using h

theorem CritGrid.crit_lt_mid {K : Geometry.SimplicialComplex ℝ Plane} {center : Plane}
    (g : CritGrid K center) (i : ℤ) : g.crit i < g.mid i := by
  unfold CritGrid.mid
  linarith [g.crit_strictMono (show i < i + 1 by omega)]

theorem CritGrid.mid_lt_crit {K : Geometry.SimplicialComplex ℝ Plane} {center : Plane}
    (g : CritGrid K center) (i : ℤ) : g.mid i < g.crit (i + 1) := by
  unfold CritGrid.mid
  linarith [g.crit_strictMono (show i < i + 1 by omega)]

theorem CritGrid.mid_strictMono {K : Geometry.SimplicialComplex ℝ Plane} {center : Plane}
    (g : CritGrid K center) : StrictMono g.mid :=
  strictMono_int_of_lt_succ fun i => (g.mid_lt_crit i).trans (g.crit_lt_mid (i + 1))

theorem CritGrid.mid_gap_lt {K : Geometry.SimplicialComplex ℝ Plane} {center : Plane}
    (g : CritGrid K center) (i : ℤ) : g.mid (i + 1) - g.mid i < Real.pi / 2 := by
  unfold CritGrid.mid
  have h1 := g.crit_step_le i
  have h2 := g.crit_step_le (i + 1)
  linarith [Real.pi_pos]

theorem CritGrid.mid_reg {K : Geometry.SimplicialComplex ℝ Plane} {center : Plane}
    (g : CritGrid K center) (i : ℤ) : IsRegularAngle K center (g.mid i) :=
  g.reg_Ioo i (g.mid i) ⟨g.crit_lt_mid i, g.mid_lt_crit i⟩

theorem CritGrid.exists_interval {K : Geometry.SimplicialComplex ℝ Plane} {center : Plane}
    (g : CritGrid K center) (θ : ℝ) : ∃ i : ℤ, g.crit i ≤ θ ∧ θ < g.crit (i + 1) := by
  classical
  let q : ℤ := ⌊(θ - g.crit 0) / (2 * Real.pi)⌋
  let θ' : ℝ := θ - (q : ℝ) * (2 * Real.pi)
  have hθ'_ge : g.crit 0 ≤ θ' := by
    have h := Int.floor_le ((θ - g.crit 0) / (2 * Real.pi))
    have h2 := mul_le_mul_of_nonneg_left h (le_of_lt two_pi_pos)
    rw [mul_div_cancel₀ _ (ne_of_gt two_pi_pos)] at h2
    simp only [θ', q]; linarith
  have hθ'_lt : θ' < g.crit (g.M : ℤ) := by
    have hper := g.crit_periodic 0
    simp only [zero_add] at hper
    rw [hper]
    have h := Int.lt_floor_add_one ((θ - g.crit 0) / (2 * Real.pi))
    have h2 := mul_lt_mul_of_pos_left h two_pi_pos
    rw [mul_div_cancel₀ _ (ne_of_gt two_pi_pos)] at h2
    simp only [θ', q]; linarith
  let S : Finset ℕ := (Finset.range g.M).filter fun j => g.crit (j : ℤ) ≤ θ'
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := g.hM; omega), by simpa using hθ'_ge⟩⟩
  let j := S.max' hS_ne
  have hj_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  have hj_lt : j < g.M := Finset.mem_range.mp hj_mem.1
  have hj_le : g.crit (j : ℤ) ≤ θ' := hj_mem.2
  have hj_upper : θ' < g.crit ((j : ℤ) + 1) := by
    by_contra hge; push Not at hge
    by_cases hjm : j + 1 < g.M
    · have hmem' : j + 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hjm, by push_cast; exact hge⟩
      have := Finset.le_max' S (j + 1) hmem'
      omega
    · have heq : (j : ℤ) + 1 = (g.M : ℤ) := by omega
      rw [heq] at hge; linarith
  refine ⟨(j : ℤ) + q * (g.M : ℤ), ?_, ?_⟩
  · rw [g.crit_add_mul]; simp only [θ'] at hj_le; linarith
  · rw [show (j : ℤ) + q * (g.M : ℤ) + 1 = ((j : ℤ) + 1) + q * (g.M : ℤ) by ring,
      g.crit_add_mul]
    simp only [θ'] at hj_upper; linarith

/-- Existence of a periodic critical-angle grid for any finite planar simplicial complex. -/
theorem exists_critGrid {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    (center : Plane) : Nonempty (CritGrid K center) := by
  classical
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  let _ := Fintype.ofFinite K.vertices
  let anchors : Finset ℝ := (Finset.univ : Finset (Fin 8)).image fun j => (j.1 : ℝ) * Real.pi / 4
  let pairSet : Finset ℝ :=
    ((Finset.univ : Finset (K.vertices × K.vertices)).filter fun p => p.1 ≠ p.2).biUnion fun p =>
      {wrapTwoPi (zeroAngle (p.1.1 - p.2.1)), wrapTwoPi (zeroAngle (p.1.1 - p.2.1) + Real.pi)}
  let centerSet : Finset ℝ :=
    ((Finset.univ : Finset K.vertices).filter fun v => v.1 ≠ center).biUnion fun v =>
      {wrapTwoPi (zeroAngle (v.1 - center)), wrapTwoPi (zeroAngle (v.1 - center) + Real.pi)}
  let base : Finset ℝ := anchors ∪ pairSet ∪ centerSet
  have hbase_mem : ∀ x ∈ base, 0 ≤ x ∧ x < 2 * Real.pi := by
    intro x hx
    rcases Finset.mem_union.mp hx with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
        have hj8 : (j.1 : ℝ) < 8 := by exact_mod_cast j.2
        exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp h2
        rcases Finset.mem_insert.mp hp with rfl | h2'
        · exact ⟨wrapTwoPi_nonneg _, wrapTwoPi_lt _⟩
        · rw [Finset.mem_singleton.mp h2']; exact ⟨wrapTwoPi_nonneg _, wrapTwoPi_lt _⟩
    · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h3
      rcases Finset.mem_insert.mp hv with rfl | h3'
      · exact ⟨wrapTwoPi_nonneg _, wrapTwoPi_lt _⟩
      · rw [Finset.mem_singleton.mp h3']; exact ⟨wrapTwoPi_nonneg _, wrapTwoPi_lt _⟩
  let L : List ℝ := base.sort (· ≤ ·)
  have hL_le : L.Pairwise (· ≤ ·) := base.pairwise_sort (· ≤ ·)
  have hL_nodup : L.Nodup := base.sort_nodup (· ≤ ·)
  have hL_lt : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → L[i]'hi < L[j]'hj := by
    intro i j hi hj hij
    have hle := List.pairwise_iff_getElem.mp hL_le i j hi hj hij
    have hne : L[i]'hi ≠ L[j]'hj := fun hEq => by
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hL_nodup)
        (show L[(⟨i, hi⟩ : Fin L.length)] = L[(⟨j, hj⟩ : Fin L.length)] from hEq))
      dsimp at this; omega
    exact lt_of_le_of_ne hle hne
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ base := fun x => Finset.mem_sort (· ≤ ·)
  have hanchors_sub : anchors ⊆ base :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hanchors_card : anchors.card = 8 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have h1 : (a.1 : ℝ) = (b.1 : ℝ) := by
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have := congrArg (fun t => t * 4 / Real.pi) hab
        field_simp [hpi] at this
        linarith
      exact Fin.ext (by exact_mod_cast h1)
  have hM : 8 ≤ L.length := by
    rw [Finset.length_sort, ← hanchors_card]
    exact Finset.card_le_card hanchors_sub
  have hM_pos : (0 : ℤ) < (L.length : ℤ) := by omega
  have h0_mem : (0 : ℝ) ∈ base := by
    refine hanchors_sub (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩)
    simp
  have hL0 : L[0]'(by omega) = 0 := by
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((hL_mem 0).mpr h0_mem)
    have hmem0 : L[0]'(by omega) ∈ L := List.getElem_mem (by omega)
    have h0_le : (0 : ℝ) ≤ L[0]'(by omega) := (hbase_mem _ ((hL_mem _).mp hmem0)).1
    by_cases hj0 : j = 0
    · subst hj0; exact hjeq
    · have hlt := hL_lt 0 j (by omega) hj (by omega)
      linarith
  let critFn : ℤ → ℝ := fun i =>
    have hlt : (i % (L.length : ℤ)).toNat < L.length := by
      have h := Int.emod_lt_of_pos i hM_pos; omega
    L[(i % (L.length : ℤ)).toNat]'hlt + ((i / (L.length : ℤ) : ℤ) : ℝ) * (2 * Real.pi)
  have hcrit_per : ∀ i : ℤ, critFn (i + L.length) = critFn i + 2 * Real.pi := by
    intro i
    have hdm := int_ediv_emod_unique (a := i + L.length) (m := L.length)
      (q := i / L.length + 1) (r := i % L.length) hM_pos
      (by linarith [Int.mul_ediv_add_emod i (L.length : ℤ)])
      (Int.emod_nonneg i (ne_of_gt hM_pos)) (Int.emod_lt_of_pos i hM_pos)
    simp only [critFn, hdm.1, hdm.2]
    push_cast; ring
  have hcrit_mono : StrictMono critFn := by
    refine strictMono_int_of_lt_succ fun i => ?_
    set r := i % (L.length : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg i (ne_of_gt hM_pos)
    have hr_lt : r < (L.length : ℤ) := Int.emod_lt_of_pos i hM_pos
    by_cases hlast : r + 1 < (L.length : ℤ)
    · have hdm := int_ediv_emod_unique (a := i + 1) (m := L.length)
        (q := i / L.length) (r := r + 1) hM_pos
        (by linarith [Int.mul_ediv_add_emod i (L.length : ℤ)]) (by omega) hlast
      simp only [critFn, hdm.1, hdm.2]
      have hlt_L := hL_lt r.toNat (r + 1).toNat (by omega) (by omega) (by omega)
      linarith
    · have hr_eq : r + 1 = (L.length : ℤ) := by omega
      have hdm := int_ediv_emod_unique (a := i + 1) (m := L.length)
        (q := i / L.length + 1) (r := 0) hM_pos
        (by linarith [Int.mul_ediv_add_emod i (L.length : ℤ)]) le_rfl hM_pos
      simp only [critFn, hdm.1, hdm.2, Int.toNat_zero, hL0]
      have hrmem : L[r.toNat]'(by omega) ∈ L := List.getElem_mem (by omega)
      have hlt2pi := (hbase_mem _ ((hL_mem _).mp hrmem)).2
      push_cast; linarith
  have hcrit_of_base : ∀ {x : ℝ}, x ∈ base → ∀ q : ℤ,
      ∃ j : ℤ, critFn j = x + (q : ℝ) * (2 * Real.pi) := by
    intro x hx q
    obtain ⟨m, hm, hmeq⟩ := List.mem_iff_getElem.mp ((hL_mem x).mpr hx)
    refine ⟨(m : ℤ) + q * (L.length : ℤ), ?_⟩
    have hdm := int_ediv_emod_unique (a := (m : ℤ) + q * (L.length : ℤ)) (m := L.length)
      (q := q) (r := (m : ℤ)) hM_pos (by ring) (by omega) (by omega)
    simp only [critFn, hdm.1, hdm.2, Int.toNat_natCast, hmeq]
  have hcrit_step : ∀ i : ℤ, critFn (i + 1) - critFn i ≤ Real.pi / 4 := by
    intro i
    have hpi4 : (0 : ℝ) < Real.pi / 4 := by positivity
    let k : ℤ := ⌊critFn i / (Real.pi / 4)⌋ + 1
    have hk_gt : critFn i < (k : ℝ) * (Real.pi / 4) := by
      have h := Int.lt_floor_add_one (critFn i / (Real.pi / 4))
      have h2 := mul_lt_mul_of_pos_right h hpi4
      rw [div_mul_cancel₀ _ (ne_of_gt hpi4)] at h2
      simp only [k]; push_cast; linarith
    have hk_le : (k : ℝ) * (Real.pi / 4) ≤ critFn i + Real.pi / 4 := by
      have h := Int.floor_le (critFn i / (Real.pi / 4))
      have h2 := mul_le_mul_of_nonneg_right h (le_of_lt hpi4)
      rw [div_mul_cancel₀ _ (ne_of_gt hpi4)] at h2
      simp only [k]; push_cast; linarith
    have hr8_lt : (k % 8).toNat < 8 := by
      have := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < 8); omega
    let r8 : Fin 8 := ⟨(k % 8).toNat, hr8_lt⟩
    have hr8_mem : (r8.1 : ℝ) * Real.pi / 4 ∈ base :=
      hanchors_sub (Finset.mem_image.mpr ⟨r8, Finset.mem_univ _, rfl⟩)
    obtain ⟨j, hj⟩ := hcrit_of_base hr8_mem (k / 8)
    have hkeq : critFn j = (k : ℝ) * (Real.pi / 4) := by
      rw [hj]
      have h1 : 8 * (k / 8) + k % 8 = k := Int.mul_ediv_add_emod k 8
      have h2 : (r8.1 : ℝ) = ((k % 8 : ℤ) : ℝ) := by
        have hnn : 0 ≤ k % 8 := Int.emod_nonneg k (by omega)
        simp only [r8]; exact_mod_cast Int.toNat_of_nonneg hnn
      rw [h2]
      have h3 : (k : ℝ) = 8 * ((k / 8 : ℤ) : ℝ) + ((k % 8 : ℤ) : ℝ) := by exact_mod_cast h1.symm
      rw [h3]; ring
    have hij : i < j := hcrit_mono.lt_iff_lt.mp (hkeq ▸ hk_gt)
    have hle_j : critFn (i + 1) ≤ critFn j := hcrit_mono.monotone (by omega)
    linarith
  have hreg : ∀ i : ℤ, ∀ θ ∈ Set.Ioo (critFn i) (critFn (i + 1)), IsRegularAngle K center θ := by
    intro i θ hθ
    have hnot_base : wrapTwoPi θ ∉ base := by
      intro hmem
      obtain ⟨j, hj⟩ := hcrit_of_base hmem ⌊θ / (2 * Real.pi)⌋
      have hθ_eq : critFn j = θ := by rw [hj]; unfold wrapTwoPi; ring
      have h1 : i < j := hcrit_mono.lt_iff_lt.mp (hθ_eq ▸ hθ.1)
      have h2 : j < i + 1 := hcrit_mono.lt_iff_lt.mp (hθ_eq ▸ hθ.2)
      omega
    rw [isRegularAngle_iff]
    refine ⟨?_, fun hnc v heq => ?_⟩
    · rw [isGenericAngle_iff]
      intro u v hne heq
      have hsub0 : heightFn (unitVec θ) (u.1 - v.1) = 0 := by rw [heightFn_sub, heq, sub_self]
      have hne_sub : u.1 - v.1 ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
      have hmem : wrapTwoPi θ ∈ pairSet := by
        refine Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, ?_⟩
        rcases wrapTwoPi_eq_of_heightFn_eq_zero hne_sub hsub0 with h | h <;> simp [h]
      exact hnot_base (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
    · have hne_c : v.1 ≠ center := fun h => hnc (h ▸ v.2)
      have hsub0 : heightFn (unitVec θ) (v.1 - center) = 0 := by rw [heightFn_sub, heq, sub_self]
      have hne_sub : v.1 - center ≠ 0 := sub_ne_zero.mpr hne_c
      have hmem : wrapTwoPi θ ∈ centerSet := by
        refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_c⟩, ?_⟩
        rcases wrapTwoPi_eq_of_heightFn_eq_zero hne_sub hsub0 with h | h <;> simp [h]
      exact hnot_base (Finset.mem_union_right _ hmem)
  exact ⟨⟨L.length, hM, critFn, hcrit_per, hcrit_mono, hcrit_step, hreg⟩⟩

/-! ## Periodic Transition Steps, Tracing, and Zero-Cycle Theorem -/

private noncomputable def shiftTransitionStep {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} {θ₁ θ₀ θ₂ : ℝ}
    (hgen₁ : IsGenericAngle K θ₁) (hgen₂ : IsGenericAngle K θ₂) (q : ℤ)
    (s : TransitionStep K hfin center θ₁ θ₀ θ₂) :
    TransitionStep K hfin center
      (θ₁ + (q : ℝ) * (2 * Real.pi)) (θ₀ + (q : ℝ) * (2 * Real.pi))
      (θ₂ + (q : ℝ) * (2 * Real.pi)) where
  next := s.next
  prev := s.prev
  next_mem := by
    dsimp only
    rw [genericOrder_add_int_mul_two_pi hfin hgen₁ q,
      genericOrder_add_int_mul_two_pi hfin hgen₂ q]
    exact s.next_mem
  prev_mem := by
    dsimp only
    rw [genericOrder_add_int_mul_two_pi hfin hgen₁ q,
      genericOrder_add_int_mul_two_pi hfin hgen₂ q]
    exact s.prev_mem
  prev_next := by
    dsimp only
    rw [genericOrder_add_int_mul_two_pi hfin hgen₁ q]
    exact s.prev_next
  next_prev := by
    dsimp only
    rw [genericOrder_add_int_mul_two_pi hfin hgen₂ q]
    exact s.next_prev
  cont_at := by
    dsimp only
    rw [genericOrder_add_int_mul_two_pi hfin hgen₁ q]
    intro p hp r hr
    rw [vertexPairCurve_add_int_mul_two_pi, vertexPairCurve_add_int_mul_two_pi]
    exact s.cont_at p hp r hr
  surviving_off_diag := by
    dsimp only
    rw [genericOrder_add_int_mul_two_pi hfin hgen₁ q]
    intro p hp r hr
    rw [unitVec_add_int_mul_two_pi]
    exact s.surviving_off_diag p hp r hr
  death_on_diag := by
    dsimp only
    rw [genericOrder_add_int_mul_two_pi hfin hgen₁ q]
    intro p hp hnone
    rw [unitVec_add_int_mul_two_pi]
    exact s.death_on_diag p hp hnone
  birth_on_diag := by
    dsimp only
    rw [genericOrder_add_int_mul_two_pi hfin hgen₂ q]
    intro r hr hnone
    rw [unitVec_add_int_mul_two_pi]
    exact s.birth_on_diag r hr hnone
  birth_unique := by
    dsimp only
    rw [genericOrder_add_int_mul_two_pi hfin hgen₂ q]
    exact s.birth_unique
  birth_local_min := by
    dsimp only
    rw [genericOrder_add_int_mul_two_pi hfin hgen₂ q]
    intro r hr hnone
    simp only [unitVec_add_int_mul_two_pi]
    exact s.birth_local_min r hr hnone
  state_mono := by
    dsimp only
    rw [genericOrder_add_int_mul_two_pi hfin hgen₁ q]
    intro p hp r hr hst
    rw [isRightState_add_int_mul_two_pi hfin center hgen₂ q r]
    rw [isRightState_add_int_mul_two_pi hfin center hgen₁ q p] at hst
    exact s.state_mono p hp r hr hst
  angle_mono := by
    dsimp only
    rw [genericOrder_add_int_mul_two_pi hfin hgen₁ q]
    intro p hp r hr hiff
    have hr_mem := s.next_mem p hp r hr
    rw [isRightState_add_int_mul_two_pi hfin center hgen₁ q p,
      isRightState_add_int_mul_two_pi hfin center hgen₂ q r] at hiff
    rw [pairAngle_add_int_mul_two_pi_of_mem hfin center hgen₂ q hr_mem,
      pairAngle_add_int_mul_two_pi_of_mem hfin center hgen₁ q hp]
    linarith [s.angle_mono p hp r hr hiff]
  switch_bounds := by
    dsimp only
    rw [genericOrder_add_int_mul_two_pi hfin hgen₁ q]
    intro p hp r hr hnr hst
    have hr_mem := s.next_mem p hp r hr
    rw [isRightState_add_int_mul_two_pi hfin center hgen₁ q p] at hnr
    rw [isRightState_add_int_mul_two_pi hfin center hgen₂ q r] at hst
    rw [pairAngle_add_int_mul_two_pi_of_mem hfin center hgen₁ q hp,
      pairAngle_add_int_mul_two_pi_of_mem hfin center hgen₂ q hr_mem]
    have hb := s.switch_bounds p hp r hr hnr hst
    constructor <;> linarith
  no_birth_and_death := by
    dsimp only
    rw [genericOrder_add_int_mul_two_pi hfin hgen₁ q,
      genericOrder_add_int_mul_two_pi hfin hgen₂ q]
    exact s.no_birth_and_death

/-- `g.M`-periodic family of `TransitionStep`s over a `CritGrid`. -/
structure PeriodicSteps (K : Geometry.SimplicialComplex ℝ Plane) (hfin : K.faces.Finite)
    (center : Plane) (g : CritGrid K center) where
  /-- Single-step transition across `g.crit (i + 1)`. -/
  step : ∀ i : ℤ, TransitionStep K hfin center (g.mid i) (g.crit (i + 1)) (g.mid (i + 1))
  /-- Exact `g.M`-periodicity of `next`. -/
  next_periodic : ∀ i : ℤ, (step (i + g.M)).next = (step i).next
  /-- Exact `g.M`-periodicity of `prev`. -/
  prev_periodic : ∀ i : ℤ, (step (i + g.M)).prev = (step i).prev

/-- Construct a `PeriodicSteps` family over any `CritGrid` for a finite star-shaped complex in
general position. -/
theorem exists_periodicSteps {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) (hgp : InGeneralPosition K)
    {center : Plane} (hcenter : center ∈ K.space) (hstar : StarConvex ℝ center K.space)
    (g : CritGrid K center) : Nonempty (PeriodicSteps K hfin center g) := by
  have hstep₀ : ∀ r : Fin g.M,
      Nonempty (TransitionStep K hfin center (g.mid r.1) (g.crit ((r.1 : ℤ) + 1))
        (g.mid ((r.1 : ℤ) + 1))) := fun r =>
    exists_starShaped_transitionStep hfin hgp hcenter hstar
      (g.mid_lt_crit r.1) (g.crit_lt_mid ((r.1 : ℤ) + 1)) (g.mid_gap_lt r.1)
      (fun θ hθ => g.reg_Ioo r.1 θ ⟨(g.crit_lt_mid r.1).trans_le hθ.1, hθ.2⟩)
      (fun θ hθ => g.reg_Ioo ((r.1 : ℤ) + 1) θ ⟨hθ.1, hθ.2.trans_lt (g.mid_lt_crit _)⟩)
  let s₀ : ∀ r : Fin g.M, TransitionStep K hfin center (g.mid r.1) (g.crit ((r.1 : ℤ) + 1))
      (g.mid ((r.1 : ℤ) + 1)) := fun r => Classical.choice (hstep₀ r)
  have hM_pos : (0 : ℤ) < (g.M : ℤ) := by have := g.hM; omega
  let stepFn : ∀ i : ℤ,
      TransitionStep K hfin center (g.mid i) (g.crit (i + 1)) (g.mid (i + 1)) := fun i =>
    let r : Fin g.M := ⟨(i % (g.M : ℤ)).toNat, by have := Int.emod_lt_of_pos i hM_pos; omega⟩
    let q : ℤ := i / (g.M : ℤ)
    have hr_eq : (r.1 : ℤ) + q * (g.M : ℤ) = i := by
      have hnn : 0 ≤ i % (g.M : ℤ) := Int.emod_nonneg i (ne_of_gt hM_pos)
      have h1 : ((i % (g.M : ℤ)).toNat : ℤ) = i % (g.M : ℤ) := Int.toNat_of_nonneg hnn
      have h2 := Int.mul_ediv_add_emod i (g.M : ℤ)
      simp only [r, q]; linarith
    have hm1 : g.mid r.1 + (q : ℝ) * (2 * Real.pi) = g.mid i := by
      rw [← g.mid_add_mul, hr_eq]
    have hc1 : g.crit ((r.1 : ℤ) + 1) + (q : ℝ) * (2 * Real.pi) = g.crit (i + 1) := by
      rw [← g.crit_add_mul, show (r.1 : ℤ) + 1 + q * (g.M : ℤ) = i + 1 by omega]
    have hm2 : g.mid ((r.1 : ℤ) + 1) + (q : ℝ) * (2 * Real.pi) = g.mid (i + 1) := by
      rw [← g.mid_add_mul, show (r.1 : ℤ) + 1 + q * (g.M : ℤ) = i + 1 by omega]
    hm1 ▸ hc1 ▸ hm2 ▸ shiftTransitionStep hfin (g.mid_reg r.1).isGeneric
      (g.mid_reg ((r.1 : ℤ) + 1)).isGeneric q (s₀ r)
  have hnext_eq : ∀ i : ℤ, (stepFn i).next =
      (s₀ ⟨(i % (g.M : ℤ)).toNat, by have := Int.emod_lt_of_pos i hM_pos; omega⟩).next := by
    intro i
    dsimp only [stepFn]
    have h1 : ∀ {a b c a' b' c' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c')
        (s : TransitionStep K hfin center a b c), (ha ▸ hb ▸ hc ▸ s).next = s.next := by
      rintro _ _ _ _ _ _ rfl rfl rfl _; rfl
    exact h1 _ _ _ _
  have hprev_eq : ∀ i : ℤ, (stepFn i).prev =
      (s₀ ⟨(i % (g.M : ℤ)).toNat, by have := Int.emod_lt_of_pos i hM_pos; omega⟩).prev := by
    intro i
    dsimp only [stepFn]
    have h1 : ∀ {a b c a' b' c' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c')
        (s : TransitionStep K hfin center a b c), (ha ▸ hb ▸ hc ▸ s).prev = s.prev := by
      rintro _ _ _ _ _ _ rfl rfl rfl _; rfl
    exact h1 _ _ _ _
  have hmod_per : ∀ i : ℤ, (i + (g.M : ℤ)) % (g.M : ℤ) = i % (g.M : ℤ) := fun i =>
    (int_ediv_emod_unique (a := i + g.M) (m := g.M) (q := i / g.M + 1) (r := i % g.M) hM_pos
      (by linarith [Int.mul_ediv_add_emod i (g.M : ℤ)])
      (Int.emod_nonneg i (ne_of_gt hM_pos)) (Int.emod_lt_of_pos i hM_pos)).2
  refine ⟨⟨stepFn, fun i => ?_, fun i => ?_⟩⟩
  · rw [hnext_eq, hnext_eq]
    exact congrArg (fun r => (s₀ r).next) (Fin.ext (congrArg Int.toNat (hmod_per i)))
  · rw [hprev_eq, hprev_eq]
    exact congrArg (fun r => (s₀ r).prev) (Fin.ext (congrArg Int.toNat (hmod_per i)))

/-- All finite persistence vertex pairs at the midpoint of grid cell `i`. -/
noncomputable def gridD {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} (g : CritGrid K center) (i : ℤ) : List (K.vertices × K.vertices) :=
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin (g.mid i))

theorem gridD_eq {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} (g : CritGrid K center) (i : ℤ) :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    gridD hfin g i = dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin (g.mid i)) := by
  rfl

theorem gridD_add_mul {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} (g : CritGrid K center) (i q : ℤ) :
    gridD hfin g (i + q * (g.M : ℤ)) = gridD hfin g i := by
  rw [gridD_eq, gridD_eq, g.mid_add_mul,
    genericOrder_add_int_mul_two_pi hfin (g.mid_reg i).isGeneric q]

theorem gridD_periodic {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} (g : CritGrid K center) (i : ℤ) :
    gridD hfin g (i + g.M) = gridD hfin g i := by
  have h := gridD_add_mul hfin g i 1; simpa using h

theorem gridD_nodup {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} (g : CritGrid K center) (i : ℤ) :
    (gridD hfin g i).Nodup := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  rw [gridD_eq]
  exact nodup_dgm0AllVertexPairs (oneSkeleton K) (genericOrder_sorted K hfin (g.mid i)).nodup

/-- Trace a vertex pair forward `t` grid cells starting from cell `i`. -/
noncomputable def traceFwd {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) (i : ℤ) (p : K.vertices × K.vertices) :
    ℕ → Option (K.vertices × K.vertices)
  | 0 => some p
  | t + 1 => (traceFwd ps i p t).bind fun p' => (ps.step (i + t)).next p'

/-- Trace a vertex pair backward `t` grid cells starting from cell `i`. -/
noncomputable def traceBwd {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) (i : ℤ) (p : K.vertices × K.vertices) :
    ℕ → Option (K.vertices × K.vertices)
  | 0 => some p
  | t + 1 => (traceBwd ps i p t).bind fun p' => (ps.step (i - t - 1)).prev p'

theorem traceFwd_zero {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) (i : ℤ) (p : K.vertices × K.vertices) :
    traceFwd ps i p 0 = some p := by rfl

theorem traceFwd_succ {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) (i : ℤ) (p : K.vertices × K.vertices) (t : ℕ) :
    traceFwd ps i p (t + 1) = (traceFwd ps i p t).bind fun p' => (ps.step (i + t)).next p' := by rfl

theorem traceBwd_zero {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) (i : ℤ) (p : K.vertices × K.vertices) :
    traceBwd ps i p 0 = some p := by rfl

theorem traceBwd_succ {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) (i : ℤ) (p : K.vertices × K.vertices) (t : ℕ) :
    traceBwd ps i p (t + 1) =
      (traceBwd ps i p t).bind fun p' => (ps.step (i - t - 1)).prev p' := by rfl

theorem traceFwd_mem {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {i : ℤ} {p : K.vertices × K.vertices}
    (hp : p ∈ gridD hfin g i) :
    ∀ {t : ℕ} {q}, traceFwd ps i p t = some q → q ∈ gridD hfin g (i + t) := by
  intro t
  induction t with
  | zero => intro q hq; rw [traceFwd_zero, Option.some.injEq] at hq; subst hq; simpa using hp
  | succ t ih =>
    intro q hq
    rw [traceFwd_succ, Option.bind_eq_some_iff] at hq
    obtain ⟨p', hp', hnext⟩ := hq
    have hmem' := ih hp'
    rw [gridD_eq] at hmem' ⊢
    have hmem'' := (ps.step (i + t)).next_mem p' hmem' q hnext
    simpa only [show i + (t : ℤ) + 1 = i + ((t + 1 : ℕ) : ℤ) by push_cast; ring] using hmem''

theorem traceBwd_mem {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {i : ℤ} {q : K.vertices × K.vertices}
    (hq : q ∈ gridD hfin g i) :
    ∀ {t : ℕ} {p}, traceBwd ps i q t = some p → p ∈ gridD hfin g (i - t) := by
  intro t
  induction t with
  | zero => intro p hp; rw [traceBwd_zero, Option.some.injEq] at hp; subst hp; simpa using hq
  | succ t ih =>
    intro p hp
    rw [traceBwd_succ, Option.bind_eq_some_iff] at hp
    obtain ⟨q', hq', hprev⟩ := hp
    have hmem' : q' ∈ gridD hfin g (i - (t : ℤ) - 1 + 1) := by
      simpa [sub_add_cancel] using ih hq'
    rw [gridD_eq] at hmem' ⊢
    have hmem'' := (ps.step (i - (t : ℤ) - 1)).prev_mem q' hmem' p hprev
    simpa only [show i - ((t + 1 : ℕ) : ℤ) = i - (t : ℤ) - 1 by push_cast; ring] using hmem''

theorem traceBwd_traceFwd {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {i : ℤ} {p : K.vertices × K.vertices}
    (hp : p ∈ gridD hfin g i) :
    ∀ {t : ℕ} {q}, traceFwd ps i p t = some q → traceBwd ps (i + t) q t = some p := by
  intro t
  induction t with
  | zero => intro q hq; rw [traceFwd_zero, Option.some.injEq] at hq; subst hq; rfl
  | succ t ih =>
    intro q hq
    rw [traceFwd_succ, Option.bind_eq_some_iff] at hq
    obtain ⟨p', hp', hnext⟩ := hq
    have hp'_mem := traceFwd_mem ps hp hp'
    rw [gridD_eq] at hp'_mem
    have hprev : (ps.step (i + (t : ℤ))).prev q = some p' :=
      (ps.step (i + (t : ℤ))).prev_next p' hp'_mem q hnext
    have hstep : ∀ s : ℕ, traceBwd ps (i + ((t + 1 : ℕ) : ℤ)) q (s + 1) =
        traceBwd ps (i + (t : ℤ)) p' s := by
      intro s
      induction s with
      | zero =>
        rw [traceBwd_succ, traceBwd_zero, Option.bind_some, traceBwd_zero]
        have heq : i + ((t + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1 = i + (t : ℤ) := by push_cast; ring
        rw [heq]; exact hprev
      | succ s ihs =>
        rw [traceBwd_succ, ihs, traceBwd_succ]
        have heq : i + ((t + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) - 1 =
            i + (t : ℤ) - (s : ℤ) - 1 := by push_cast; ring
        rw [heq]
    rw [hstep t]
    exact ih hp'

theorem traceFwd_traceBwd {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {i : ℤ} {q : K.vertices × K.vertices}
    (hq : q ∈ gridD hfin g i) :
    ∀ {t : ℕ} {p}, traceBwd ps i q t = some p → traceFwd ps (i - t) p t = some q := by
  intro t
  induction t with
  | zero => intro p hp; rw [traceBwd_zero, Option.some.injEq] at hp; subst hp; rfl
  | succ t ih =>
    intro p hp
    rw [traceBwd_succ, Option.bind_eq_some_iff] at hp
    obtain ⟨q', hq', hprev⟩ := hp
    have hq'_mem : q' ∈ gridD hfin g (i - (t : ℤ) - 1 + 1) := by
      simpa [sub_add_cancel] using traceBwd_mem ps hq hq'
    rw [gridD_eq] at hq'_mem
    have hnext : (ps.step (i - (t : ℤ) - 1)).next p = some q' :=
      (ps.step (i - (t : ℤ) - 1)).next_prev q' hq'_mem p hprev
    have hstep : ∀ s : ℕ, traceFwd ps (i - ((t + 1 : ℕ) : ℤ)) p (s + 1) =
        traceFwd ps (i - (t : ℤ)) q' s := by
      intro s
      induction s with
      | zero =>
        rw [traceFwd_succ, traceFwd_zero, Option.bind_some, traceFwd_zero]
        have heq : i - ((t + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = i - (t : ℤ) - 1 := by push_cast; ring
        rw [heq]; exact hnext
      | succ s ihs =>
        rw [traceFwd_succ, ihs, traceFwd_succ]
        have heq : i - ((t + 1 : ℕ) : ℤ) + ((s + 1 : ℕ) : ℤ) = i - (t : ℤ) + (s : ℤ) := by
          push_cast; ring
        rw [heq]
    rw [hstep t]
    exact ih hq'

theorem traceFwd_periodic {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) (i : ℤ) (p : K.vertices × K.vertices) (t : ℕ) :
    traceFwd ps (i + g.M) p t = traceFwd ps i p t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [traceFwd_succ, traceFwd_succ, ih,
      show i + (g.M : ℤ) + (t : ℤ) = (i + (t : ℤ)) + (g.M : ℤ) by ring, ps.next_periodic]

theorem traceFwd_add_mul {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) (i q : ℤ) (p : K.vertices × K.vertices) (t : ℕ) :
    traceFwd ps (i + q * (g.M : ℤ)) p t = traceFwd ps i p t := by
  induction q using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show i + ((n : ℤ) + 1) * (g.M : ℤ) = (i + (n : ℤ) * (g.M : ℤ)) + (g.M : ℤ) by ring,
      traceFwd_periodic, ih]
  | pred n ih =>
    have h1 := traceFwd_periodic ps (i + (-(n : ℤ) - 1) * (g.M : ℤ)) p t
    rw [show i + (-(n : ℤ) - 1) * (g.M : ℤ) + (g.M : ℤ) = i + (-(n : ℤ)) * (g.M : ℤ) by ring,
      ih] at h1
    exact h1.symm

theorem traceBwd_periodic {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) (i : ℤ) (p : K.vertices × K.vertices) (t : ℕ) :
    traceBwd ps (i + g.M) p t = traceBwd ps i p t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [traceBwd_succ, traceBwd_succ, ih,
      show i + (g.M : ℤ) - (t : ℤ) - 1 = (i - (t : ℤ) - 1) + (g.M : ℤ) by ring, ps.prev_periodic]

theorem traceBwd_add_mul {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) (i q : ℤ) (p : K.vertices × K.vertices) (t : ℕ) :
    traceBwd ps (i + q * (g.M : ℤ)) p t = traceBwd ps i p t := by
  induction q using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show i + ((n : ℤ) + 1) * (g.M : ℤ) = (i + (n : ℤ) * (g.M : ℤ)) + (g.M : ℤ) by ring,
      traceBwd_periodic, ih]
  | pred n ih =>
    have h1 := traceBwd_periodic ps (i + (-(n : ℤ) - 1) * (g.M : ℤ)) p t
    rw [show i + (-(n : ℤ) - 1) * (g.M : ℤ) + (g.M : ℤ) = i + (-(n : ℤ)) * (g.M : ℤ) by ring,
      ih] at h1
    exact h1.symm

theorem prev_add_mul {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) (i q : ℤ) :
    (ps.step (i + q * (g.M : ℤ))).prev = (ps.step i).prev := by
  induction q using Int.induction_on with
  | zero => rw [zero_mul, add_zero]
  | succ n ih =>
    rw [show i + ((n : ℤ) + 1) * (g.M : ℤ) = (i + (n : ℤ) * (g.M : ℤ)) + (g.M : ℤ) by ring,
      ps.prev_periodic, ih]
  | pred n ih =>
    have h1 := ps.prev_periodic (i + (-(n : ℤ) - 1) * (g.M : ℤ))
    rw [show i + (-(n : ℤ) - 1) * (g.M : ℤ) + (g.M : ℤ) = i + (-(n : ℤ)) * (g.M : ℤ) by ring,
      ih] at h1
    exact h1.symm

theorem traceFwd_none_of_le {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) (i : ℤ) (p : K.vertices × K.vertices) {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (hnone : traceFwd ps i p t₁ = none) :
    traceFwd ps i p t₂ = none := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := by omega
    subst h0; exact hnone
  | succ t₂ ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hnone
    · rw [traceFwd_succ, ih (by omega), Option.bind_none]

theorem traceBwd_none_of_le {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) (i : ℤ) (p : K.vertices × K.vertices) {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (hnone : traceBwd ps i p t₁ = none) :
    traceBwd ps i p t₂ = none := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := by omega
    subst h0; exact hnone
  | succ t₂ ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hnone
    · rw [traceBwd_succ, ih (by omega), Option.bind_none]

/-- **Zero-Cycle Theorem**: no persistence pair can survive an entire `2π` rotation (`g.M` grid
steps), proved directly from `state_mono`, `angle_mono`, and `switch_bounds`. -/
theorem traceFwd_M_eq_none {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) (i₀ : ℤ) {p₀ : K.vertices × K.vertices}
    (hp₀ : p₀ ∈ gridD hfin g i₀) :
    traceFwd ps i₀ p₀ g.M = none := by
  classical
  by_contra hne
  have hex_all : ∀ t ≤ g.M, ∃ pt, traceFwd ps i₀ p₀ t = some pt := by
    intro t ht
    cases htr : traceFwd ps i₀ p₀ t with
    | none => exact absurd (traceFwd_none_of_le ps i₀ p₀ ht htr) hne
    | some pt => exact ⟨pt, rfl⟩
  let pt : ℕ → K.vertices × K.vertices := fun t =>
    if ht : t ≤ g.M then Classical.choose (hex_all t ht) else p₀
  have hpt_eq : ∀ t (ht : t ≤ g.M), traceFwd ps i₀ p₀ t = some (pt t) := by
    intro t ht
    simp only [pt, ht, ↓reduceDIte]
    exact Classical.choose_spec (hex_all t ht)
  have hpt_mem : ∀ t (ht : t ≤ g.M), pt t ∈ gridD hfin g (i₀ + t) := fun t ht =>
    traceFwd_mem ps hp₀ (hpt_eq t ht)
  have hpt_next : ∀ t (ht : t < g.M), (ps.step (i₀ + t)).next (pt t) = some (pt (t + 1)) := by
    intro t ht
    have h1 := hpt_eq (t + 1) (by omega)
    rw [traceFwd_succ, hpt_eq t (by omega), Option.bind_some] at h1
    exact h1
  let R : ℕ → Prop := fun t => IsRightState K hfin center (g.mid (i₀ + t)) (pt t)
  let A : ℕ → ℝ := fun t => pairAngle K hfin center (g.mid (i₀ + t)) (pt t)
  have hR_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ g.M → R a → R b := by
    intro a b hab hb ha
    induction b with
    | zero =>
      have h0 : a = 0 := by omega
      subst h0; exact ha
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact ha
      · have hprev := ih (by omega) (by omega)
        have hmem_b := hpt_mem b (by omega); rw [gridD_eq] at hmem_b
        have hst := (ps.step (i₀ + b)).state_mono (pt b) hmem_b (pt (b + 1))
          (hpt_next b (by omega)) hprev
        simpa only [R, show i₀ + (b : ℤ) + 1 = i₀ + ((b + 1 : ℕ) : ℤ) by push_cast; ring] using hst
  have hA_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ g.M → (R a ↔ R b) → A b ≤ A a := by
    intro a b hab hb hiff
    induction b with
    | zero =>
      have h0 : a = 0 := by omega
      subst h0; exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hiff_b : R a ↔ R b :=
          ⟨fun ha => hR_mono (by omega) (by omega) ha,
            fun hb' => hiff.mpr (hR_mono (by omega) hb hb')⟩
        have hiff_step : R b ↔ R (b + 1) := hiff_b.symm.trans hiff
        have hstep_le : A (b + 1) ≤ A b := by
          have hmem_b := hpt_mem b (by omega); rw [gridD_eq] at hmem_b
          have hidx : i₀ + (b : ℤ) + 1 = i₀ + ((b + 1 : ℕ) : ℤ) := by push_cast; ring
          have h1 := (ps.step (i₀ + b)).angle_mono (pt b) hmem_b (pt (b + 1))
            (hpt_next b (by omega)) (by simpa only [R, hidx] using hiff_step)
          simpa only [A, hidx] using h1
        exact hstep_le.trans (ih (by omega) (by omega) hiff_b)
  have hA0_hi : A 0 < g.mid i₀ + 3 * Real.pi / 2 := by
    simpa only [A, Nat.cast_zero, add_zero] using
      (pairAngle_mem_Ioo K hfin center (g.mid i₀) (pt 0)).2
  have hAM_lo : g.mid i₀ + 5 * Real.pi / 2 < A g.M := by
    have h1 := (pairAngle_mem_Ioo K hfin center (g.mid (i₀ + g.M)) (pt g.M)).1
    have hper := g.mid_periodic i₀
    simp only [A]; linarith
  by_cases hRM : R 0 ↔ R g.M
  · have hle := hA_mono (Nat.zero_le g.M) le_rfl hRM
    linarith [Real.pi_pos]
  · have hnr0 : ¬R 0 := fun hr0 =>
      hRM ⟨fun _ => hR_mono (Nat.zero_le g.M) le_rfl hr0, fun _ => hr0⟩
    have hrM : R g.M := by
      by_contra hnrM; exact hRM ⟨fun h => absurd h hnr0, fun h => absurd h hnrM⟩
    have hex_sw : ∀ n : ℕ, n ≤ g.M → ¬R 0 → R n → ∃ t < n, ¬R t ∧ R (t + 1) := by
      intro n
      induction n with
      | zero => intro _ h0 h1; exact absurd h1 h0
      | succ n ih =>
        intro hn h0 hr1
        by_cases hrn : R n
        · obtain ⟨t, ht, h1, h2⟩ := ih (by omega) h0 hrn
          exact ⟨t, by omega, h1, h2⟩
        · exact ⟨n, by omega, hrn, hr1⟩
    obtain ⟨t, ht, hnrt, hrt1⟩ := hex_sw g.M le_rfl hnr0 hrM
    have hle1 : A t ≤ A 0 :=
      hA_mono (Nat.zero_le t) (by omega) ⟨fun h => absurd h hnr0, fun h => absurd h hnrt⟩
    have hle2 : A g.M ≤ A (t + 1) :=
      hA_mono (by omega) le_rfl ⟨fun _ => hrM, fun _ => hrt1⟩
    have hmem_t := hpt_mem t (by omega); rw [gridD_eq] at hmem_t
    have hidx : i₀ + (t : ℤ) + 1 = i₀ + ((t + 1 : ℕ) : ℤ) := by push_cast; ring
    have hsw := (ps.step (i₀ + t)).switch_bounds (pt t) hmem_t (pt (t + 1)) (hpt_next t ht) hnrt
      (by simpa only [R, hidx] using hrt1)
    have hsw1 : g.crit (i₀ + t + 1) + Real.pi / 2 < A t := hsw.1
    have hsw2 : A (t + 1) < g.crit (i₀ + t + 1) + 3 * Real.pi / 2 := by
      simpa only [A, hidx] using hsw.2
    linarith

/-- Backward Zero-Cycle Theorem: no persistence pair can be traced backward `g.M` grid steps. -/
theorem traceBwd_M_eq_none {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) (i₀ : ℤ) {q₀ : K.vertices × K.vertices}
    (hq₀ : q₀ ∈ gridD hfin g i₀) :
    traceBwd ps i₀ q₀ g.M = none := by
  cases h : traceBwd ps i₀ q₀ g.M with
  | none => rfl
  | some p =>
    have hmem := traceBwd_mem ps hq₀ h
    have hfwd := traceFwd_traceBwd ps hq₀ h
    rw [traceFwd_M_eq_none ps (i₀ - g.M) hmem] at hfwd
    cases hfwd

end Papers.arxiv_2505_04048

end
