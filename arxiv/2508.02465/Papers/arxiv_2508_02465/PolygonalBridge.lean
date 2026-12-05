module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Yang Shu, Zixiang Xu, "All
   rectangles exhibit canonical Ramsey property", arXiv:2508.02465,
   https://arxiv.org/abs/2508.02465. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EuclideanRamsey.Simplex

/-!
# Planar Polygonal Bridges $B_t(x, y)$

Formalization of the planar polygonal bridge configuration $B_t(x, y)$ from Section 2 of
Ge--Shu--Xu (`arXiv:2508.02465`), together with its explicit planar realization, cardinality,
shortest-path distance bounds, uniqueness of the span-$x$ endpoint pair at $t = \lceil x / y
\rceil$, and affine independence / Euclidean Ramseyness of the triangle case $B_2(a, b)$ when
$0 < a < 2b$. All results hold under standard Lean axioms.

## Main declarations

- `IsPolygonalBridge`, `isPolygonalBridge_def`, `isPolygonalBridge_iff`: predicate characterizing
  indexed planar configurations `v : Fin (t + 1) → EuclideanSpace ℝ (Fin 2)` with `t ≥ max 2
  ⌈x / y⌉₊`, consecutive steps of length `y > 0`, and endpoint span `x > 0`.
- `polygonalBridgePoint`, `polygonalBridge`: explicit zig-zag realization of $B_t(x, y)$ in `ℝ^2`.
- `isPolygonalBridge_polygonalBridgePoint`, `polygonalBridgePoint_injective`,
  `ncard_polygonalBridge`: verification that `polygonalBridgePoint t x y` realizes
  `IsPolygonalBridge t x y`, is injective, and has cardinality `t + 1`.
- `IsPolygonalBridge.dist_le_sub_mul`, `IsPolygonalBridge.dist_lt_of_ne_endpoints`,
  `IsPolygonalBridge.dist_eq_iff`: triangle-inequality distance bound and uniqueness of the
  endpoint pair at distance `x` when `m = ⌈x / y⌉₊`.
- `IsPolygonalBridge.triangle_affineIndependent`, `IsPolygonalBridge.triangle_isEuclideanRamsey`,
  `isEuclideanRamsey_polygonalBridge_two`: affine independence and Euclidean Ramseyness of
  $B_2(a, b)$ for $0 < a < 2b$.
-/

public section

namespace Papers.arxiv_2508_02465

open scoped RealInnerProductSpace

/-! ### 1. Planar Polygonal Bridge Predicate -/

section Predicate

/-- A configuration `v : Fin (t + 1) → EuclideanSpace ℝ (Fin 2)` forms a planar polygonal bridge
$B_t(x, y)$ when `0 < x`, `0 < y`, `max 2 ⌈x / y⌉₊ ≤ t`, consecutive points have distance `y`, and
the endpoints `v 0` and `v (Fin.last t)` have distance `x`. -/
def IsPolygonalBridge (t : ℕ) (x y : ℝ) (v : Fin (t + 1) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < x ∧ 0 < y ∧ max 2 ⌈x / y⌉₊ ≤ t ∧
    (∀ i : Fin t, dist (v i.castSucc) (v i.succ) = y) ∧
    dist (v 0) (v (Fin.last t)) = x

/-- Definitional unfolding of `IsPolygonalBridge`. -/
theorem isPolygonalBridge_def (t : ℕ) (x y : ℝ)
    (v : Fin (t + 1) → EuclideanSpace ℝ (Fin 2)) :
    IsPolygonalBridge t x y v =
      (0 < x ∧ 0 < y ∧ max 2 ⌈x / y⌉₊ ≤ t ∧
        (∀ i : Fin t, dist (v i.castSucc) (v i.succ) = y) ∧
        dist (v 0) (v (Fin.last t)) = x) := by rfl

/-- Equivalence characterization of `IsPolygonalBridge`. -/
@[grind =]
theorem isPolygonalBridge_iff {t : ℕ} {x y : ℝ}
    {v : Fin (t + 1) → EuclideanSpace ℝ (Fin 2)} :
    IsPolygonalBridge t x y v ↔
      0 < x ∧ 0 < y ∧ max 2 ⌈x / y⌉₊ ≤ t ∧
        (∀ i : Fin t, dist (v i.castSucc) (v i.succ) = y) ∧
        dist (v 0) (v (Fin.last t)) = x := by
  rw [isPolygonalBridge_def]

/-- Endpoint span positivity for a polygonal bridge. -/
theorem IsPolygonalBridge.pos_fst {t : ℕ} {x y : ℝ}
    {v : Fin (t + 1) → EuclideanSpace ℝ (Fin 2)} (hv : IsPolygonalBridge t x y v) : 0 < x := by
  rw [isPolygonalBridge_def] at hv; exact hv.1

/-- Step length positivity for a polygonal bridge. -/
theorem IsPolygonalBridge.pos_snd {t : ℕ} {x y : ℝ}
    {v : Fin (t + 1) → EuclideanSpace ℝ (Fin 2)} (hv : IsPolygonalBridge t x y v) : 0 < y := by
  rw [isPolygonalBridge_def] at hv; exact hv.2.1

/-- Lower bound `max 2 ⌈x / y⌉₊ ≤ t` for a polygonal bridge. -/
theorem IsPolygonalBridge.max_le {t : ℕ} {x y : ℝ}
    {v : Fin (t + 1) → EuclideanSpace ℝ (Fin 2)} (hv : IsPolygonalBridge t x y v) :
    max 2 ⌈x / y⌉₊ ≤ t := by
  rw [isPolygonalBridge_def] at hv; exact hv.2.2.1

/-- Every polygonal bridge has at least `2` steps. -/
theorem IsPolygonalBridge.two_le {t : ℕ} {x y : ℝ}
    {v : Fin (t + 1) → EuclideanSpace ℝ (Fin 2)} (hv : IsPolygonalBridge t x y v) : 2 ≤ t :=
  le_trans (le_max_left _ _) hv.max_le

/-- Every polygonal bridge satisfies `⌈x / y⌉₊ ≤ t`. -/
theorem IsPolygonalBridge.ceil_le {t : ℕ} {x y : ℝ}
    {v : Fin (t + 1) → EuclideanSpace ℝ (Fin 2)} (hv : IsPolygonalBridge t x y v) :
    ⌈x / y⌉₊ ≤ t :=
  le_trans (le_max_right _ _) hv.max_le

/-- Consecutive step distance in a polygonal bridge. -/
theorem IsPolygonalBridge.dist_step {t : ℕ} {x y : ℝ}
    {v : Fin (t + 1) → EuclideanSpace ℝ (Fin 2)} (hv : IsPolygonalBridge t x y v)
    (i : Fin t) : dist (v i.castSucc) (v i.succ) = y := by
  rw [isPolygonalBridge_def] at hv; exact hv.2.2.2.1 i

/-- Endpoint distance in a polygonal bridge. -/
theorem IsPolygonalBridge.dist_endpoints {t : ℕ} {x y : ℝ}
    {v : Fin (t + 1) → EuclideanSpace ℝ (Fin 2)} (hv : IsPolygonalBridge t x y v) :
    dist (v 0) (v (Fin.last t)) = x := by
  rw [isPolygonalBridge_def] at hv; exact hv.2.2.2.2

end Predicate

/-! ### 2. Explicit Planar Zig-Zag Realization -/

section Realization

private def mkE2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
private lemma mkE2_zero (a b : ℝ) : mkE2 a b 0 = a := rfl
private lemma mkE2_one (a b : ℝ) : mkE2 a b 1 = b := rfl

private lemma zero_eq_mkE2 : (0 : EuclideanSpace ℝ (Fin 2)) = mkE2 0 0 := by
  apply PiLp.ext; intro i; fin_cases i <;> rfl

private lemma mkE2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    mkE2 a₁ b₁ - mkE2 a₂ b₂ = mkE2 (a₁ - a₂) (b₁ - b₂) := by
  apply PiLp.ext; intro i; fin_cases i <;> rfl

private lemma mkE2_smul (c a b : ℝ) : c • mkE2 a b = mkE2 (c * a) (c * b) := by
  apply PiLp.ext; intro i; fin_cases i <;> rfl

private lemma mkE2_norm_sq (a b : ℝ) : ‖mkE2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl

private lemma mkE2_inner (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪mkE2 a₁ b₁, mkE2 a₂ b₂⟫ = a₁ * a₂ + b₁ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [mkE2, dotProduct, Fin.sum_univ_two]; ring

private lemma mkE2_dist (a₁ b₁ a₂ b₂ : ℝ) :
    dist (mkE2 a₁ b₁) (mkE2 a₂ b₂) = Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [dist_eq_norm, mkE2_sub, ← Real.sqrt_sq (norm_nonneg _), mkE2_norm_sq]

private noncomputable def zigZagVec (u n : EuclideanSpace ℝ (Fin 2)) (step h : ℝ)
    (j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  ((j : ℝ) * step) • u + (if Even j then (0 : ℝ) else h) • n

private lemma zigZagVec_zero (u n : EuclideanSpace ℝ (Fin 2)) (step h : ℝ) :
    zigZagVec u n step h 0 = 0 := by simp [zigZagVec]

private lemma zigZagVec_even (u n : EuclideanSpace ℝ (Fin 2)) (step h : ℝ)
    {m : ℕ} (hm : Even m) : zigZagVec u n step h m = ((m : ℝ) * step) • u := by
  simp [zigZagVec, hm]

private lemma dist_zigZagVec_succ {u n : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ ^ 2 = 1) (hn : ‖n‖ ^ 2 = 1) (hun : ⟪u, n⟫ = 0)
    {step h y : ℝ} (hy : 0 ≤ y) (hpyth : step ^ 2 + h ^ 2 = y ^ 2) (i : ℕ) :
    dist (zigZagVec u n step h i) (zigZagVec u n step h (i + 1)) = y := by
  let sgn : ℝ := (if Even (i + 1) then (0 : ℝ) else h) - (if Even i then (0 : ℝ) else h)
  have hsgn_sq : sgn ^ 2 = h ^ 2 := by
    by_cases hi : Even i
    · have hi1 : ¬ Even (i + 1) := by rw [Nat.not_even_iff_odd]; exact hi.add_one
      simp [sgn, hi, hi1]
    · have hi1 : Even (i + 1) := by
        obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hi; exact ⟨k + 1, by ring⟩
      simp [sgn, hi, hi1]
  have hdiff :
      zigZagVec u n step h (i + 1) - zigZagVec u n step h i = step • u + sgn • n := by
    dsimp [zigZagVec, sgn]
    have hcast : ((i + 1 : ℕ) : ℝ) * step - (i : ℝ) * step = step := by push_cast; ring
    rw [add_sub_add_comm, ← sub_smul, ← sub_smul, hcast]
  have hnorm_sq : ‖zigZagVec u n step h (i + 1) - zigZagVec u n step h i‖ ^ 2 = y ^ 2 := by
    rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, hun, mul_zero, mul_zero, mul_zero, add_zero, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hu, hn, mul_one, mul_one, hsgn_sq,
      hpyth]
  rw [dist_comm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hnorm_sq, Real.sqrt_sq hy]

private lemma dist_zigZagVec_succ_of_le {u n : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ ^ 2 = 1) (hn : ‖n‖ ^ 2 = 1) (hun : ⟪u, n⟫ = 0)
    {step y : ℝ} (hstep_nn : 0 ≤ step) (hstep_le : step ≤ y) (i : ℕ) :
    dist (zigZagVec u n step (Real.sqrt (y ^ 2 - step ^ 2)) i)
      (zigZagVec u n step (Real.sqrt (y ^ 2 - step ^ 2)) (i + 1)) = y := by
  have hy : 0 ≤ y := hstep_nn.trans hstep_le
  have hnn : 0 ≤ y ^ 2 - step ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hstep_le)
  exact dist_zigZagVec_succ hu hn hun hy (by rw [Real.sq_sqrt hnn]; ring) i

private lemma inner_zigZagVec_fst {u n : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ ^ 2 = 1) (hun : ⟪u, n⟫ = 0) (step h : ℝ) (j : ℕ) :
    ⟪zigZagVec u n step h j, u⟫ = (j : ℝ) * step := by
  have hnu : ⟪n, u⟫ = 0 := by rw [real_inner_comm]; exact hun
  rw [zigZagVec, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hu, hnu]
  ring

private lemma zigZagVec_inj {u n : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ ^ 2 = 1) (hun : ⟪u, n⟫ = 0) {step : ℝ} (hstep : 0 < step) (h : ℝ) :
    Function.Injective (zigZagVec u n step h) := by
  intro i j hij
  have hin := congrArg (⟪·, u⟫) hij
  rw [inner_zigZagVec_fst hu hun, inner_zigZagVec_fst hu hun] at hin
  exact Nat.cast_injective (mul_right_cancel₀ hstep.ne' hin)

/-- Explicit planar realization of the polygonal bridge $B_t(x, y)$ in `ℝ^2`.
For even `t`, it uses a symmetric `t`-step horizontal zig-zag from `(0, 0)` to `(x, 0)`.
For odd `t`, it chains a `(t - 1)`-step zig-zag from `(0, 0)` to `(x - y, 0)` (when `y < x`)
or to `(x, -y)` in the negative-`y` half-plane (when `x ≤ y`), followed by a final step to
`(x, 0)`. -/
noncomputable def polygonalBridgePoint (t : ℕ) (x y : ℝ) :
    Fin (t + 1) → EuclideanSpace ℝ (Fin 2) :=
  fun j ↦
    if Even t then
      let step := x / (t : ℝ)
      let h := Real.sqrt (y ^ 2 - step ^ 2)
      zigZagVec (mkE2 1 0) (mkE2 0 1) step h j.1
    else if j.1 = t then
      mkE2 x 0
    else if y < x then
      let step := (x - y) / ((t - 1 : ℕ) : ℝ)
      let h := Real.sqrt (y ^ 2 - step ^ 2)
      zigZagVec (mkE2 1 0) (mkE2 0 1) step h j.1
    else
      let d := Real.sqrt (x ^ 2 + y ^ 2)
      let u := (1 / d) • mkE2 x (-y)
      let n := (1 / d) • mkE2 (-y) (-x)
      let step := d / ((t - 1 : ℕ) : ℝ)
      let h := Real.sqrt (y ^ 2 - step ^ 2)
      zigZagVec u n step h j.1

/-- Point set of the explicit planar polygonal bridge $B_t(x, y)$ in `ℝ^2`. -/
noncomputable def polygonalBridge (t : ℕ) (x y : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range (polygonalBridgePoint t x y)

/-- Definitional unfolding of `polygonalBridge`. -/
theorem polygonalBridge_def (t : ℕ) (x y : ℝ) :
    polygonalBridge t x y = Set.range (polygonalBridgePoint t x y) := by rfl

/-- Membership characterization for `polygonalBridge`. -/
@[simp, grind =]
theorem mem_polygonalBridge_iff {t : ℕ} {x y : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ polygonalBridge t x y ↔ ∃ j : Fin (t + 1), polygonalBridgePoint t x y j = p := by
  rw [polygonalBridge_def]; rfl

/-- Every polygonal bridge point set is finite. -/
theorem polygonalBridge_finite (t : ℕ) (x y : ℝ) : (polygonalBridge t x y).Finite := by
  rw [polygonalBridge_def]; exact Set.finite_range _

private lemma odd_ge_two_props {t : ℕ} (ht2 : 2 ≤ t) (ht_odd : ¬ Even t) :
    Even (t - 1) ∧ 2 ≤ t - 1 := by
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp ht_odd
  have hk : 1 ≤ k := by omega
  refine ⟨⟨k, by omega⟩, by omega⟩

private lemma e1_norm_sq : ‖mkE2 1 0‖ ^ 2 = 1 := by rw [mkE2_norm_sq]; norm_num
private lemma e2_norm_sq : ‖mkE2 0 1‖ ^ 2 = 1 := by rw [mkE2_norm_sq]; norm_num
private lemma e1_e2_inner : ⟪mkE2 1 0, mkE2 0 1⟫ = 0 := by rw [mkE2_inner]; norm_num

private lemma frame_props {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let d := Real.sqrt (x ^ 2 + y ^ 2)
    let u := (1 / d) • mkE2 x (-y)
    let n := (1 / d) • mkE2 (-y) (-x)
    0 < d ∧ ‖u‖ ^ 2 = 1 ∧ ‖n‖ ^ 2 = 1 ∧ ⟪u, n⟫ = 0 := by
  dsimp
  have hxy_pos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hd_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hxy_pos
  have hd_sq : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hxy_pos.le
  refine ⟨hd_pos, ?_, ?_, ?_⟩
  · rw [mkE2_smul, mkE2_norm_sq]; field_simp [hd_pos.ne']; rw [hd_sq]
  · rw [mkE2_smul, mkE2_norm_sq]; field_simp [hd_pos.ne']; rw [hd_sq]; ring
  · rw [mkE2_smul, mkE2_smul, mkE2_inner]; ring

/-- The explicit configuration `polygonalBridgePoint t x y` satisfies `IsPolygonalBridge t x y`
whenever `0 < x`, `0 < y`, and `max 2 ⌈x / y⌉₊ ≤ t`. -/
theorem isPolygonalBridge_polygonalBridgePoint {t : ℕ} {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ht : max 2 ⌈x / y⌉₊ ≤ t) :
    IsPolygonalBridge t x y (polygonalBridgePoint t x y) := by
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hceil : ⌈x / y⌉₊ ≤ t := le_trans (le_max_right _ _) ht
  have hx_le : x ≤ (t : ℝ) * y := (div_le_iff₀ hy).mp (Nat.ceil_le.mp hceil)
  rw [isPolygonalBridge_def]
  refine ⟨hx, hy, ht, fun i ↦ ?_, ?_⟩
  · by_cases he : Even t
    · simp only [polygonalBridgePoint, he, ↓reduceIte, Fin.val_castSucc, Fin.val_succ]
      have hstep_le : x / (t : ℝ) ≤ y := by rw [div_le_iff₀ ht_pos]; linarith
      exact dist_zigZagVec_succ_of_le e1_norm_sq e2_norm_sq e1_e2_inner
        (div_nonneg hx.le ht_pos.le) hstep_le i.1
    · obtain ⟨he1, ht1_ge2⟩ := odd_ge_two_props ht2 he
      have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t - 1)
      have ht1_cast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      have ht1_ne : t - 1 ≠ t := by omega
      have ht1_add : t - 1 + 1 = t := by omega
      have hi_lt : i.1 < t := i.isLt
      by_cases hyx : y < x
      · have hstep_le : (x - y) / ((t - 1 : ℕ) : ℝ) ≤ y := by
          rw [div_le_iff₀ ht1_pos, ht1_cast]; linarith
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi_lt) with hi1_lt | hi1_eq
        · have hne1 : i.1 ≠ t := by omega
          have hne2 : i.1 + 1 ≠ t := by omega
          simp only [polygonalBridgePoint, he, ↓reduceIte, Fin.val_castSucc, Fin.val_succ,
            hne1, hne2, hyx]
          exact dist_zigZagVec_succ_of_le e1_norm_sq e2_norm_sq e1_e2_inner
            (div_nonneg (sub_nonneg.mpr hyx.le) ht1_pos.le) hstep_le i.1
        · have hi_eq : i.1 = t - 1 := by omega
          simp only [polygonalBridgePoint, he, ↓reduceIte, Fin.val_castSucc, Fin.val_succ,
            hi_eq, ht1_ne, ht1_add, hyx]
          rw [zigZagVec_even _ _ _ _ he1, mkE2_smul,
            show ((t - 1 : ℕ) : ℝ) * ((x - y) / ((t - 1 : ℕ) : ℝ)) = x - y by
              field_simp [ht1_pos.ne'],
            mul_one, mul_zero, mkE2_dist,
            show (x - y - x) ^ 2 + (0 - 0) ^ 2 = y ^ 2 by ring, Real.sqrt_sq hy.le]
      · let d := Real.sqrt (x ^ 2 + y ^ 2)
        have hxy_le' : x ≤ y := le_of_not_gt hyx
        obtain ⟨hd_pos, hu_norm, hn_norm, hun⟩ := frame_props hx hy
        have hd_le_2y : d ≤ 2 * y := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * y)]
          exact Real.sqrt_le_sqrt (by nlinarith)
        have h2_le_t1 : (2 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast ht1_ge2
        have hstep_le : d / ((t - 1 : ℕ) : ℝ) ≤ y := by rw [div_le_iff₀ ht1_pos]; nlinarith
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi_lt) with hi1_lt | hi1_eq
        · have hne1 : i.1 ≠ t := by omega
          have hne2 : i.1 + 1 ≠ t := by omega
          simp only [polygonalBridgePoint, he, ↓reduceIte, Fin.val_castSucc, Fin.val_succ,
            hne1, hne2, hyx]
          exact dist_zigZagVec_succ_of_le hu_norm hn_norm hun
            (div_nonneg hd_pos.le ht1_pos.le) hstep_le i.1
        · have hi_eq : i.1 = t - 1 := by omega
          simp only [polygonalBridgePoint, he, ↓reduceIte, Fin.val_castSucc, Fin.val_succ,
            hi_eq, ht1_ne, ht1_add, hyx]
          rw [zigZagVec_even _ _ _ _ he1, smul_smul]
          have hd_ne : d ≠ 0 := hd_pos.ne'
          rw [show ((t - 1 : ℕ) : ℝ) * (d / ((t - 1 : ℕ) : ℝ)) * (1 / d) = 1 by
              field_simp [ht1_pos.ne', hd_ne],
            one_smul, mkE2_dist, show (x - x) ^ 2 + (-y - 0) ^ 2 = y ^ 2 by ring,
            Real.sqrt_sq hy.le]
  · have h0_eq : polygonalBridgePoint t x y 0 = mkE2 0 0 := by
      have h0_ne : (0 : ℕ) ≠ t := by omega
      by_cases he : Even t <;> by_cases hyx : y < x <;>
        simp [polygonalBridgePoint, he, hyx, h0_ne, zigZagVec_zero, zero_eq_mkE2]
    have hlast_eq : polygonalBridgePoint t x y (Fin.last t) = mkE2 x 0 := by
      by_cases he : Even t
      · simp only [polygonalBridgePoint, he, ↓reduceIte, Fin.val_last]
        rw [zigZagVec_even _ _ _ _ he, mkE2_smul,
          show (t : ℝ) * (x / (t : ℝ)) = x by field_simp [ht_pos.ne'], mul_one, mul_zero]
      · simp only [polygonalBridgePoint, he, ↓reduceIte, Fin.val_last]
    rw [h0_eq, hlast_eq, mkE2_dist, show (0 - x) ^ 2 + (0 - 0) ^ 2 = x ^ 2 by ring,
      Real.sqrt_sq hx.le]

private lemma polygonalBridgePoint_odd_ne_last {t : ℕ} {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ht2 : 2 ≤ t) (he : ¬ Even t)
    {j : Fin (t + 1)} (hjt : j.1 ≠ t) :
    polygonalBridgePoint t x y j ≠ mkE2 x 0 := by
  intro hEq
  obtain ⟨_, _⟩ := odd_ge_two_props ht2 he
  have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t - 1)
  by_cases hyx : y < x
  · simp only [polygonalBridgePoint, he, ↓reduceIte, hjt, hyx] at hEq
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hEq
    simp only [zigZagVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkE2_zero,
      mul_one, mul_zero, add_zero] at h0
    have hle_j : (j.1 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by have := j.isLt; omega : j.1 ≤ t - 1)
    have hstep_pos : 0 < (x - y) / ((t - 1 : ℕ) : ℝ) := div_pos (sub_pos.mpr hyx) ht1_pos
    have hle : (j.1 : ℝ) * ((x - y) / ((t - 1 : ℕ) : ℝ)) ≤ x - y := by
      nlinarith [mul_le_mul_of_nonneg_right hle_j hstep_pos.le,
        show ((t - 1 : ℕ) : ℝ) * ((x - y) / ((t - 1 : ℕ) : ℝ)) = x - y by
          field_simp [ht1_pos.ne']]
    linarith
  · simp only [polygonalBridgePoint, he, ↓reduceIte, hjt, hyx] at hEq
    by_cases hj0 : j.1 = 0
    · rw [hj0, zigZagVec_zero] at hEq
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hEq
      simp only [PiLp.zero_apply, mkE2_zero] at h0; linarith
    · have hj1 : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ j.1)
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hEq
      have hd_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := (frame_props hx hy).1
      have hpos1 : 0 < (j.1 : ℝ) * (Real.sqrt (x ^ 2 + y ^ 2) / ((t - 1 : ℕ) : ℝ)) *
          ((1 / Real.sqrt (x ^ 2 + y ^ 2)) * y) := by positivity
      have hterm2 : (if Even j.1 then (0 : ℝ) else
          Real.sqrt (y ^ 2 - (Real.sqrt (x ^ 2 + y ^ 2) / ((t - 1 : ℕ) : ℝ)) ^ 2)) *
          ((1 / Real.sqrt (x ^ 2 + y ^ 2)) * (-x)) ≤ 0 := by
        split_ifs
        · simp
        · have : 0 ≤ Real.sqrt (y ^ 2 -
              (Real.sqrt (x ^ 2 + y ^ 2) / ((t - 1 : ℕ) : ℝ)) ^ 2) *
              ((1 / Real.sqrt (x ^ 2 + y ^ 2)) * x) := by positivity
          linarith
      simp only [zigZagVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkE2_one] at h1
      linarith

/-- Injectivity of `polygonalBridgePoint t x y` whenever `0 < x`, `0 < y`, and
`max 2 ⌈x / y⌉₊ ≤ t`. -/
theorem polygonalBridgePoint_injective {t : ℕ} {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ht : max 2 ⌈x / y⌉₊ ≤ t) :
    Function.Injective (polygonalBridgePoint t x y) := by
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  intro i j hij
  by_cases he : Even t
  · simp only [polygonalBridgePoint, he, ↓reduceIte] at hij
    exact Fin.ext (zigZagVec_inj e1_norm_sq e1_e2_inner (div_pos hx ht_pos) _ hij)
  · have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t - 1)
    by_cases h_it : i.1 = t <;> by_cases h_jt : j.1 = t
    · exact Fin.ext (h_it.trans h_jt.symm)
    · have hi_eq : polygonalBridgePoint t x y i = mkE2 x 0 := by
        simp [polygonalBridgePoint, he, h_it]
      exact False.elim (polygonalBridgePoint_odd_ne_last hx hy ht2 he h_jt (hij.symm.trans hi_eq))
    · have hj_eq : polygonalBridgePoint t x y j = mkE2 x 0 := by
        simp [polygonalBridgePoint, he, h_jt]
      exact False.elim (polygonalBridgePoint_odd_ne_last hx hy ht2 he h_it (hij.trans hj_eq))
    · by_cases hyx : y < x
      · simp only [polygonalBridgePoint, he, ↓reduceIte, h_it, h_jt, hyx] at hij
        exact Fin.ext (zigZagVec_inj e1_norm_sq e1_e2_inner
          (div_pos (sub_pos.mpr hyx) ht1_pos) _ hij)
      · simp only [polygonalBridgePoint, he, ↓reduceIte, h_it, h_jt, hyx] at hij
        obtain ⟨hd_pos, hu_norm, _, hun⟩ := frame_props hx hy
        exact Fin.ext (zigZagVec_inj hu_norm hun (div_pos hd_pos ht1_pos) _ hij)

/-- Cardinality of `polygonalBridge t x y` is `t + 1` whenever `0 < x`, `0 < y`, and
`max 2 ⌈x / y⌉₊ ≤ t`. -/
theorem ncard_polygonalBridge {t : ℕ} {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ht : max 2 ⌈x / y⌉₊ ≤ t) :
    (polygonalBridge t x y).ncard = t + 1 := by
  rw [polygonalBridge_def, Set.ncard_range_of_injective (polygonalBridgePoint_injective hx hy ht),
    Nat.card_fin]

end Realization

/-! ### 3. Shortest-Path Bounds and Endpoint Uniqueness -/

section DistanceBounds

/-- Triangle-inequality bound along a polygonal bridge: for `i ≤ j`, the distance `dist (v i)
(v j)` is at most `((j : ℕ) - (i : ℕ) : ℝ) * y`. -/
theorem IsPolygonalBridge.dist_le_sub_mul {t : ℕ} {x y : ℝ}
    {v : Fin (t + 1) → EuclideanSpace ℝ (Fin 2)} (hv : IsPolygonalBridge t x y v)
    {i j : Fin (t + 1)} (hij : i ≤ j) :
    dist (v i) (v j) ≤ ((j : ℕ) - (i : ℕ) : ℝ) * y := by
  have hind : ∀ d : ℕ, ∀ i j : Fin (t + 1), i ≤ j → (j : ℕ) - (i : ℕ) = d →
      dist (v i) (v j) ≤ (d : ℝ) * y := by
    intro d
    induction d with
    | zero =>
      intro i j hij hdiff
      obtain rfl : i = j := Fin.ext (by omega)
      simp
    | succ d ih =>
      intro i j hij hdiff
      let k : Fin t := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
      have hk_succ : k.succ = j := Fin.ext (by simp [k]; omega)
      have hik : i ≤ k.castSucc := Fin.le_def.mpr (by simp [k]; omega)
      have hkd : (k.castSucc : ℕ) - (i : ℕ) = d := by simp [k]; omega
      calc dist (v i) (v j)
          ≤ dist (v i) (v k.castSucc) + dist (v k.castSucc) (v j) := dist_triangle _ _ _
        _ = dist (v i) (v k.castSucc) + y := by rw [← hk_succ, hv.dist_step k]
        _ ≤ (d : ℝ) * y + y := by linarith [ih i k.castSucc hik hkd]
        _ = ((d + 1 : ℕ) : ℝ) * y := by push_cast; ring
  simpa [Nat.cast_sub hij] using hind ((j : ℕ) - (i : ℕ)) i j hij rfl

/-- When `m = ⌈x / y⌉₊`, every pair `i < j` other than `(0, Fin.last m)` has distance strictly
less than `x`. -/
theorem IsPolygonalBridge.dist_lt_of_ne_endpoints {m : ℕ} {x y : ℝ}
    {v : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)}
    (hv : IsPolygonalBridge m x y v) (hm : m = ⌈x / y⌉₊)
    {i j : Fin (m + 1)} (hij : i < j) (hnot : ¬(i = 0 ∧ j = Fin.last m)) :
    dist (v i) (v j) < x := by
  have hm2 : 2 ≤ m := hv.two_le
  have hdiff_le : (j : ℕ) - (i : ℕ) ≤ m - 1 := by
    have hnot' : (i : ℕ) ≠ 0 ∨ (j : ℕ) ≠ m := by
      by_contra hcon; push Not at hcon; exact hnot ⟨Fin.ext hcon.1, Fin.ext hcon.2⟩
    have hj_le : (j : ℕ) ≤ m := Nat.le_of_lt_succ j.isLt
    omega
  have hceil_lt : (m : ℝ) < x / y + 1 := by
    simpa [hm] using Nat.ceil_lt_add_one (div_pos hv.pos_fst hv.pos_snd).le
  have hsub_lt : ((m - 1 : ℕ) : ℝ) < x / y := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have hdiff_R : ((j : ℕ) - (i : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
    have h1 : (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hdiff_le
    rwa [Nat.cast_sub hij.le] at h1
  calc dist (v i) (v j)
      ≤ ((j : ℕ) - (i : ℕ) : ℝ) * y := hv.dist_le_sub_mul hij.le
    _ ≤ ((m - 1 : ℕ) : ℝ) * y := mul_le_mul_of_nonneg_right hdiff_R hv.pos_snd.le
    _ < (x / y) * y := mul_lt_mul_of_pos_right hsub_lt hv.pos_snd
    _ = x := div_mul_cancel₀ x hv.pos_snd.ne'

/-- When `m = ⌈x / y⌉₊`, the unique ordered pair `i < j` at distance `x` is `(0, Fin.last m)`. -/
theorem IsPolygonalBridge.dist_eq_iff {m : ℕ} {x y : ℝ}
    {v : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)}
    (hv : IsPolygonalBridge m x y v) (hm : m = ⌈x / y⌉₊)
    {i j : Fin (m + 1)} (hij : i < j) :
    dist (v i) (v j) = x ↔ i = 0 ∧ j = Fin.last m := by
  constructor
  · intro hdist
    by_contra hnot
    exact (hv.dist_lt_of_ne_endpoints hm hij hnot).ne hdist
  · rintro ⟨rfl, rfl⟩
    exact hv.dist_endpoints

end DistanceBounds

/-! ### 4. Triangle Simplex Affine Independence and Ramsey Property -/

section Triangle

/-- Any triangle bridge `B_2(a, b)` with `a < 2 * b` is affinely independent, proved via the
`2 × 2` Gram determinant `‖v 1 - v 0‖^2 ‖v 2 - v 0‖^2 - ⟪v 1 - v 0, v 2 - v 0⟫^2 =
a^2 (b^2 - a^2 / 4) > 0`. -/
theorem IsPolygonalBridge.triangle_affineIndependent {a b : ℝ}
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsPolygonalBridge 2 a b v) (hab : a < 2 * b) :
    AffineIndependent ℝ v := by
  have ha : 0 < a := hv.pos_fst
  have hb : 0 < b := hv.pos_snd
  set u₁ : EuclideanSpace ℝ (Fin 2) := v 1 - v 0
  set u₂ : EuclideanSpace ℝ (Fin 2) := v 2 - v 0
  have hu₁ : ‖u₁‖ ^ 2 = b ^ 2 := by
    have h0 : dist (v 0) (v 1) = b := by simpa using hv.dist_step 0
    rw [← h0, dist_comm, dist_eq_norm]
  have hu₁₂ : ‖u₁ - u₂‖ ^ 2 = b ^ 2 := by
    have h1 : dist (v 1) (v 2) = b := by simpa using hv.dist_step 1
    rw [show u₁ - u₂ = v 1 - v 2 by simp [u₁, u₂], ← dist_eq_norm, h1]
  have hu₂ : ‖u₂‖ ^ 2 = a ^ 2 := by
    have h2 : dist (v 0) (v 2) = a := by simpa using hv.dist_endpoints
    rw [← h2, dist_comm, dist_eq_norm]
  have hinner : ⟪u₁, u₂⟫ = a ^ 2 / 2 := by
    have hnorm := norm_sub_sq_real u₁ u₂; rw [hu₁₂, hu₁, hu₂] at hnorm; linarith
  have hdet_pos : 0 < ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ ^ 2 := by
    have hdet : ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ ^ 2 =
        a ^ 2 * ((b - a / 2) * (b + a / 2)) := by rw [hu₁, hu₂, hinner]; ring
    rw [hdet]
    have h1 : 0 < b - a / 2 := by linarith
    have h2 : 0 < b + a / 2 := by linarith
    positivity
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0, Fintype.linearIndependent_iff]
  intro g hg i
  have h1 : (⟨1, by decide⟩ : {x : Fin 3 // x ≠ 0}) ≠ ⟨2, by decide⟩ := by decide
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  have hsum : ∑ x : {x : Fin 3 // x ≠ 0}, g x • (v x -ᵥ v 0) =
      g ⟨1, by decide⟩ • u₁ + g ⟨2, by decide⟩ • u₂ := by
    rw [huniv, Finset.sum_pair h1]; rfl
  rw [hsum] at hg
  set c₁ : ℝ := g ⟨1, by decide⟩
  set c₂ : ℝ := g ⟨2, by decide⟩
  have heq₁ : c₁ * ‖u₁‖ ^ 2 + c₂ * ⟪u₁, u₂⟫ = 0 := by
    have hdot := congrArg (⟪·, u₁⟫) hg
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_zero_left,
      real_inner_self_eq_norm_sq] at hdot
    rw [real_inner_comm] at hdot
    simpa [c₁, c₂] using hdot
  have heq₂ : c₁ * ⟪u₁, u₂⟫ + c₂ * ‖u₂‖ ^ 2 = 0 := by
    have hdot := congrArg (⟪·, u₂⟫) hg
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_zero_left,
      real_inner_self_eq_norm_sq] at hdot
    simpa [c₁, c₂] using hdot
  have hc₁ : c₁ = 0 :=
    (mul_eq_zero.mp (by nlinarith : c₁ * (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ ^ 2) = 0)).resolve_right
      hdet_pos.ne'
  have hc₂ : c₂ = 0 :=
    (mul_eq_zero.mp (by nlinarith : c₂ * (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ ^ 2) = 0)).resolve_right
      hdet_pos.ne'
  rcases i with ⟨k, hk⟩
  fin_cases k
  · exact False.elim (hk rfl)
  · exact hc₁
  · exact hc₂

/-- Every triangle bridge `B_2(a, b)` with `a < 2 * b` is Euclidean Ramsey. -/
theorem IsPolygonalBridge.triangle_isEuclideanRamsey {a b : ℝ}
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsPolygonalBridge 2 a b v) (hab : a < 2 * b) :
    (Set.range v).IsEuclideanRamsey :=
  EuclideanGeometry.isEuclideanRamsey_range_of_affineIndependent
    (hv.triangle_affineIndependent hab)

/-- The canonical planar triangle bridge `polygonalBridge 2 a b` is Euclidean Ramsey whenever
`0 < a`, `0 < b`, and `a < 2 * b`. -/
theorem isEuclideanRamsey_polygonalBridge_two {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a < 2 * b) :
    (polygonalBridge 2 a b).IsEuclideanRamsey := by
  have hceil : ⌈a / b⌉₊ ≤ 2 := Nat.ceil_le.mpr (by
    exact_mod_cast (div_le_iff₀ hb).mpr (by linarith))
  have ht : max 2 ⌈a / b⌉₊ ≤ 2 := max_le le_rfl hceil
  rw [polygonalBridge_def]
  exact (isPolygonalBridge_polygonalBridgePoint ha hb ht).triangle_isEuclideanRamsey hab

end Triangle

end Papers.arxiv_2508_02465
