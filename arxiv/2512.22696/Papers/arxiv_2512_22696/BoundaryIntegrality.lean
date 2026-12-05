module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan X Zhang, "Tiling Triangles With $2\pi/3$
   Angles", arXiv:2512.22696, https://arxiv.org/abs/2512.22696v4. Original paper copyright (c)
   2026 Yan X Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2512_22696.Defs

/-!
# `Papers.arxiv_2512_22696.BoundaryIntegrality`: Boundary-Edge Integrality for Triangle Tilings

This module proves boundary-edge integrality for planar triangle tilings by integer-sided tiles:
whenever `TilesInto T.closedInterior N a b c` holds for a planar triangle `T` and positive integer
side lengths `(a, b, c)`, every edge length `dist (T.points i) (T.points j)` (`i ≠ j`) of `T` is a
positive natural number (`exists_nat_dist_edge_of_tilesInto`).

This supports **Lemma 5 (`\label{lem:squarefree-2}`, `main.tex:396–404`)** and
**Conjecture 4 (`main.tex:406–408`)** of Yan X Zhang, *Tiling Triangles With $2\pi/3$ Angles*
(`arXiv:2512.22696v4`).
-/

public section

namespace Papers.arxiv_2512_22696

open MeasureTheory EuclideanGeometry Affine

private lemma sum_fin3_eq {M : Type*} [AddCommGroup M] {i j k : Fin 3}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (f : Fin 3 → M) :
    ∑ m : Fin 3, f m = f i + f j + f k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> abel

private lemma not_collinear_triangle (t : Affine.Triangle ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (c : ℝ) :
    t.points k - t.points i ≠ c • (t.points j - t.points i) := by
  intro h
  let w : Fin 3 → ℝ := fun m ↦ if m = k then 1 else if m = j then -c else c - 1
  have hw_sum : ∑ m : Fin 3, w m = 0 := by
    rw [sum_fin3_eq hij hki hkj]
    simp only [w, ite_true, ite_false, hki.symm, hij, hkj.symm]
    ring
  have hw_comb : ∑ m : Fin 3, w m • t.points m = 0 := by
    rw [sum_fin3_eq hij hki hkj]
    simp only [w, ite_true, ite_false, hki.symm, hij, hkj.symm]
    have h' : (c - 1) • t.points i + (-c) • t.points j + (1 : ℝ) • t.points k =
        (t.points k - t.points i) - c • (t.points j - t.points i) := by module
    rw [h', h, sub_self]
  have hwk : w k = 0 :=
    affineIndependent_iff.mp t.independent Finset.univ w hw_sum hw_comb k (Finset.mem_univ k)
  simp [w] at hwk

private lemma mem_closedInterior_iff_exists_weights (t : Affine.Triangle ℝ Plane) (x : Plane) :
    x ∈ t.closedInterior ↔
      ∃ w : Fin 3 → ℝ, (∀ m, 0 ≤ w m) ∧ (∑ m : Fin 3, w m = 1) ∧
        ∑ m : Fin 3, w m • t.points m = x := by
  constructor
  · intro hx
    let S : Set Plane :=
      {y | ∃ w : Fin 3 → ℝ, (∀ m, 0 ≤ w m) ∧ (∑ m : Fin 3, w m = 1) ∧
        ∑ m : Fin 3, w m • t.points m = y}
    have hconv : Convex ℝ S := by
      rintro y ⟨w₁, hw₁_nn, hw₁_sum, rfl⟩ z ⟨w₂, hw₂_nn, hw₂_sum, rfl⟩ a b ha hb hab
      refine ⟨fun m ↦ a * w₁ m + b * w₂ m, fun m ↦ add_nonneg (mul_nonneg ha (hw₁_nn m))
        (mul_nonneg hb (hw₂_nn m)), ?_, ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁_sum, hw₂_sum, mul_one, hab]
      · simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    have hsub : Set.range t.points ⊆ S := by
      rintro _ ⟨m₀, rfl⟩
      refine ⟨fun m ↦ if m = m₀ then 1 else 0, fun m ↦ by dsimp; split_ifs <;> norm_num, ?_, ?_⟩
      · simp
      · simp
    rw [← t.convexHull_eq_closedInterior] at hx
    exact convexHull_min hsub hconv hx
  · rintro ⟨w, hw_nn, hw_sum, rfl⟩
    rw [← t.convexHull_eq_closedInterior]
    exact (convex_convexHull ℝ (Set.range t.points)).sum_mem
      (fun m _ ↦ hw_nn m) hw_sum (fun m _ ↦ subset_convexHull ℝ _ ⟨m, rfl⟩)

private lemma exists_nat_dist_of_hasSideLengths {t : Affine.Triangle ℝ Plane} {a b c : ℕ}
    (hside : HasSideLengths t (a : ℝ) (b : ℝ) (c : ℝ)) {m₁ m₂ : Fin 3} (hne : m₁ ≠ m₂) :
    ∃ n : ℕ, dist (t.points m₁) (t.points m₂) = (n : ℝ) := by
  rcases hasSideLengths_iff.mp hside with ⟨σ, h12, h20, h01⟩
  have h1 : t.points m₁ = t.points (σ (σ.symm m₁)) := by simp
  have h2 : t.points m₂ = t.points (σ (σ.symm m₂)) := by simp
  have hne' : σ.symm m₁ ≠ σ.symm m₂ := fun h ↦ hne (σ.symm.injective h)
  rw [h1, h2]
  generalize σ.symm m₁ = u at hne' ⊢
  generalize σ.symm m₂ = v at hne' ⊢
  fin_cases u <;> fin_cases v
  · exact (hne' rfl).elim
  · exact ⟨c, h01⟩
  · exact ⟨b, by rw [dist_comm]; exact h20⟩
  · exact ⟨c, by rw [dist_comm]; exact h01⟩
  · exact (hne' rfl).elim
  · exact ⟨a, h12⟩
  · exact ⟨b, h20⟩
  · exact ⟨a, by rw [dist_comm]; exact h12⟩
  · exact (hne' rfl).elim

private lemma frame_reconstruct (p x : Plane) (u₀ u₁ sgn : ℝ)
    (hu : u₀ ^ 2 + u₁ ^ 2 = 1) (hsgn : sgn ^ 2 = 1) :
    x = p + (u₀ * (x 0 - p 0) + u₁ * (x 1 - p 1)) • !₂[u₀, u₁] +
      ((sgn * (-u₁)) * (x 0 - p 0) + (sgn * u₀) * (x 1 - p 1)) • !₂[sgn * (-u₁), sgn * u₀] := by
  ext m
  fin_cases m
  · change x 0 = p 0 + (u₀ * (x 0 - p 0) + u₁ * (x 1 - p 1)) * u₀ +
      ((sgn * (-u₁)) * (x 0 - p 0) + (sgn * u₀) * (x 1 - p 1)) * (sgn * (-u₁))
    linear_combination (-(x 0 - p 0)) * hu - (u₁ ^ 2 * (x 0 - p 0) - u₀ * u₁ * (x 1 - p 1)) * hsgn
  · change x 1 = p 1 + (u₀ * (x 0 - p 0) + u₁ * (x 1 - p 1)) * u₁ +
      ((sgn * (-u₁)) * (x 0 - p 0) + (sgn * u₀) * (x 1 - p 1)) * (sgn * u₀)
    linear_combination (-(x 1 - p 1)) * hu - (u₀ ^ 2 * (x 1 - p 1) - u₀ * u₁ * (x 0 - p 0)) * hsgn

private lemma frame_dist_sq (p x y : Plane) (u₀ u₁ sgn : ℝ)
    (hu : u₀ ^ 2 + u₁ ^ 2 = 1) (hsgn : sgn ^ 2 = 1) :
    dist x y ^ 2 =
      ((u₀ * (x 0 - p 0) + u₁ * (x 1 - p 1)) - (u₀ * (y 0 - p 0) + u₁ * (y 1 - p 1))) ^ 2 +
      (((sgn * (-u₁)) * (x 0 - p 0) + (sgn * u₀) * (x 1 - p 1)) -
        ((sgn * (-u₁)) * (y 0 - p 0) + (sgn * u₀) * (y 1 - p 1))) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  linear_combination
    (-((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) * hu -
    ((u₁ * (x 0 - y 0) - u₀ * (x 1 - y 1)) ^ 2) * hsgn

private lemma continuous_plane_coord (i : Fin 2) : Continuous (fun x : Plane ↦ x i) := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
  have hle : dist (y i) (x i) ≤ dist y x := by
    have hsq : dist (y i) (x i) ^ 2 ≤ dist y x ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> dsimp <;>
        nlinarith [sq_nonneg (dist (y 0) (x 0)), sq_nonneg (dist (y 1) (x 1))]
    nlinarith [dist_nonneg (x := y i) (y := x i), dist_nonneg (x := y) (y := x)]
  exact lt_of_le_of_lt hle hy

private lemma affine_coord_sum {ι : Type*} [Fintype ι] (a₀ a₁ : ℝ) (p : Plane)
    (w : ι → ℝ) (q : ι → Plane) (hw : ∑ m, w m = 1) :
    a₀ * ((∑ m, w m • q m) 0 - p 0) + a₁ * ((∑ m, w m • q m) 1 - p 1) =
      ∑ m, w m * (a₀ * (q m 0 - p 0) + a₁ * (q m 1 - p 1)) := by
  have h0 : (∑ m, w m • q m) 0 = ∑ m, w m * q m 0 := by
    change (WithLp.ofLp (∑ m, w m • q m)) 0 = _
    simp [Finset.sum_apply]
  have h1 : (∑ m, w m • q m) 1 = ∑ m, w m * q m 1 := by
    change (WithLp.ofLp (∑ m, w m • q m)) 1 = _
    simp [Finset.sum_apply]
  rw [h0, h1]
  have hsum : ∑ m, w m * (a₀ * (q m 0 - p 0) + a₁ * (q m 1 - p 1)) =
      a₀ * (∑ m, w m * q m 0) - a₀ * p 0 * (∑ m, w m) +
      (a₁ * (∑ m, w m * q m 1) - a₁ * p 1 * (∑ m, w m)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
  rw [hsum, hw]; ring

private lemma interior_lift_of_edge (p : Plane) (u₀ u₁ sgn : ℝ)
    (hu : u₀ ^ 2 + u₁ ^ 2 = 1) (hsgn : sgn ^ 2 = 1)
    {t : Affine.Triangle ℝ Plane} {m₀ m₁ m₂ : Fin 3}
    (hm₁₂ : m₁ ≠ m₂) (hm₀₁ : m₀ ≠ m₁) (hm₀₂ : m₀ ≠ m₂)
    (hφ₀ : 0 < (sgn * (-u₁)) * (t.points m₀ 0 - p 0) + (sgn * u₀) * (t.points m₀ 1 - p 1))
    (hφ₁ : (sgn * (-u₁)) * (t.points m₁ 0 - p 0) + (sgn * u₀) * (t.points m₁ 1 - p 1) = 0)
    (hφ₂ : (sgn * (-u₁)) * (t.points m₂ 0 - p 0) + (sgn * u₀) * (t.points m₂ 1 - p 1) = 0)
    (hlt : u₀ * (t.points m₁ 0 - p 0) + u₁ * (t.points m₁ 1 - p 1) <
      u₀ * (t.points m₂ 0 - p 0) + u₁ * (t.points m₂ 1 - p 1)) :
    ∀ τ ∈ Set.Ioo (u₀ * (t.points m₁ 0 - p 0) + u₁ * (t.points m₁ 1 - p 1))
        (u₀ * (t.points m₂ 0 - p 0) + u₁ * (t.points m₂ 1 - p 1)),
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        p + τ • !₂[u₀, u₁] + ε • !₂[sgn * (-u₁), sgn * u₀] ∈ interior t.closedInterior := by
  let ψ : Plane → ℝ := fun x ↦ u₀ * (x 0 - p 0) + u₁ * (x 1 - p 1)
  let φ : Plane → ℝ := fun x ↦ (sgn * (-u₁)) * (x 0 - p 0) + (sgn * u₀) * (x 1 - p 1)
  let t₀ : ℝ := ψ (t.points m₀)
  let l : ℝ := ψ (t.points m₁)
  let r' : ℝ := ψ (t.points m₂)
  let h₀ : ℝ := φ (t.points m₀)
  have hh₀ : 0 < h₀ := hφ₀
  have hrl_pos : 0 < r' - l := sub_pos.mpr hlt
  let w₀ : Plane → ℝ := fun z ↦ φ z / h₀
  let w₁ : Plane → ℝ := fun z ↦ ((r' - ψ z) - w₀ z * (r' - t₀)) / (r' - l)
  let w₂ : Plane → ℝ := fun z ↦ ((ψ z - l) - w₀ z * (t₀ - l)) / (r' - l)
  have hcont_ψ : Continuous ψ :=
    (continuous_const.mul ((continuous_plane_coord 0).sub continuous_const)).add
      (continuous_const.mul ((continuous_plane_coord 1).sub continuous_const))
  have hcont_φ : Continuous φ :=
    (continuous_const.mul ((continuous_plane_coord 0).sub continuous_const)).add
      (continuous_const.mul ((continuous_plane_coord 1).sub continuous_const))
  have hcont_w₀ : Continuous w₀ := hcont_φ.div_const h₀
  have hcont_w₁ : Continuous w₁ :=
    ((continuous_const.sub hcont_ψ).sub (hcont_w₀.mul continuous_const)).div_const (r' - l)
  have hcont_w₂ : Continuous w₂ :=
    ((hcont_ψ.sub continuous_const).sub (hcont_w₀.mul continuous_const)).div_const (r' - l)
  let U : Set Plane := {z | 0 < w₀ z ∧ 0 < w₁ z ∧ 0 < w₂ z}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const hcont_w₀).inter
      ((isOpen_lt continuous_const hcont_w₁).inter (isOpen_lt continuous_const hcont_w₂))
  have hU_sub : U ⊆ t.closedInterior := by
    intro z ⟨hz0, hz1, hz2⟩
    rw [mem_closedInterior_iff_exists_weights]
    let wf : Fin 3 → ℝ := fun m ↦ if m = m₀ then w₀ z else if m = m₁ then w₁ z else w₂ z
    have hwf_sum : ∑ m : Fin 3, wf m = 1 := by
      rw [sum_fin3_eq hm₀₁ hm₀₂.symm hm₁₂.symm]
      simp only [wf, ite_true, ite_false, hm₀₁.symm, hm₀₂.symm, hm₁₂.symm]
      dsimp [w₁, w₂]; field_simp [hrl_pos.ne']; ring
    refine ⟨wf, fun m ↦ ?_, hwf_sum, ?_⟩
    · dsimp [wf]; split_ifs <;> linarith
    · let y := ∑ m : Fin 3, wf m • t.points m
      change y = z
      have hψ_y : ψ y = ψ z := by
        dsimp [y, ψ]
        rw [affine_coord_sum u₀ u₁ p wf t.points hwf_sum,
          sum_fin3_eq hm₀₁ hm₀₂.symm hm₁₂.symm]
        simp only [wf, ite_true, ite_false, hm₀₁.symm, hm₀₂.symm, hm₁₂.symm]
        change w₀ z * t₀ + w₁ z * l + w₂ z * r' = ψ z
        dsimp [w₁, w₂]; field_simp [hrl_pos.ne']; ring
      have hφ_y : φ y = φ z := by
        dsimp [y, φ]
        rw [affine_coord_sum (sgn * (-u₁)) (sgn * u₀) p wf t.points hwf_sum,
          sum_fin3_eq hm₀₁ hm₀₂.symm hm₁₂.symm]
        simp only [wf, ite_true, ite_false, hm₀₁.symm, hm₀₂.symm, hm₁₂.symm]
        change w₀ z * h₀ + w₁ z * φ (t.points m₁) + w₂ z * φ (t.points m₂) = φ z
        change φ (t.points m₁) = 0 at hφ₁
        change φ (t.points m₂) = 0 at hφ₂
        rw [hφ₁, hφ₂]; dsimp [w₀]; field_simp [hh₀.ne']; ring
      rw [frame_reconstruct p y u₀ u₁ sgn hu hsgn, frame_reconstruct p z u₀ u₁ sgn hu hsgn]
      dsimp [ψ, φ] at hψ_y hφ_y
      rw [hψ_y, hφ_y]
  have hU_int : U ⊆ interior t.closedInterior := interior_maximal hU_sub hU_open
  intro τ ⟨hτl, hτr⟩
  let ε₀ : ℝ :=
    min ((r' - τ) * h₀ / (|r' - t₀| + 1)) ((τ - l) * h₀ / (|t₀ - l| + 1))
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]
    refine lt_min (div_pos (mul_pos (sub_pos.mpr hτr) hh₀) (by positivity))
      (div_pos (mul_pos (sub_pos.mpr hτl) hh₀) (by positivity))
  refine ⟨ε₀, hε₀_pos, fun ε ⟨hε0, hεlt⟩ ↦ hU_int ?_⟩
  let z : Plane := p + τ • !₂[u₀, u₁] + ε • !₂[sgn * (-u₁), sgn * u₀]
  have hψ_z : ψ z = τ := by
    change u₀ * (p 0 + τ * u₀ + ε * (sgn * (-u₁)) - p 0) +
      u₁ * (p 1 + τ * u₁ + ε * (sgn * u₀) - p 1) = τ
    linear_combination τ * hu
  have hφ_z : φ z = ε := by
    change (sgn * (-u₁)) * (p 0 + τ * u₀ + ε * (sgn * (-u₁)) - p 0) +
      (sgn * u₀) * (p 1 + τ * u₁ + ε * (sgn * u₀) - p 1) = ε
    linear_combination (ε * sgn ^ 2) * hu + ε * hsgn
  refine ⟨?_, ?_, ?_⟩
  · change 0 < φ z / h₀; rw [hφ_z]; exact div_pos hε0 hh₀
  · change 0 < ((r' - ψ z) - (φ z / h₀) * (r' - t₀)) / (r' - l)
    rw [hψ_z, hφ_z]
    refine div_pos ?_ hrl_pos
    have h1 : ε < (r' - τ) * h₀ / (|r' - t₀| + 1) :=
      lt_of_lt_of_le hεlt (min_le_left _ _)
    have h2 : ε * (|r' - t₀| + 1) < (r' - τ) * h₀ :=
      (lt_div_iff₀ (by positivity)).mp h1
    have h3 : (ε / h₀) * (r' - t₀) ≤ (ε / h₀) * (|r' - t₀| + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hε0.le hh₀.le)
      linarith [le_abs_self (r' - t₀)]
    have h4 : (ε / h₀) * (|r' - t₀| + 1) < r' - τ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hh₀]; exact h2
    linarith
  · change 0 < ((ψ z - l) - (φ z / h₀) * (t₀ - l)) / (r' - l)
    rw [hψ_z, hφ_z]
    refine div_pos ?_ hrl_pos
    have h1 : ε < (τ - l) * h₀ / (|t₀ - l| + 1) :=
      lt_of_lt_of_le hεlt (min_le_right _ _)
    have h2 : ε * (|t₀ - l| + 1) < (τ - l) * h₀ :=
      (lt_div_iff₀ (by positivity)).mp h1
    have h3 : (ε / h₀) * (t₀ - l) ≤ (ε / h₀) * (|t₀ - l| + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hε0.le hh₀.le)
      linarith [le_abs_self (t₀ - l)]
    have h4 : (ε / h₀) * (|t₀ - l| + 1) < τ - l := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hh₀]; exact h2
    linarith

private lemma boundary_card_two_spec (p : Plane) (u₀ u₁ sgn : ℝ)
    (hu : u₀ ^ 2 + u₁ ^ 2 = 1) (hsgn : sgn ^ 2 = 1)
    {t : Affine.Triangle ℝ Plane} {a b c : ℕ}
    (hside : HasSideLengths t (a : ℝ) (b : ℝ) (c : ℝ))
    (hφ_nn : ∀ m : Fin 3,
      0 ≤ (sgn * (-u₁)) * (t.points m 0 - p 0) + (sgn * u₀) * (t.points m 1 - p 1))
    (hcard2 : (Finset.univ.filter (fun m : Fin 3 ↦
      (sgn * (-u₁)) * (t.points m 0 - p 0) + (sgn * u₀) * (t.points m 1 - p 1) = 0)).card = 2) :
    let ψ : Plane → ℝ := fun x ↦ u₀ * (x 0 - p 0) + u₁ * (x 1 - p 1)
    let φ : Plane → ℝ := fun x ↦
      (sgn * (-u₁)) * (x 0 - p 0) + (sgn * u₀) * (x 1 - p 1)
    ∃ l r' : ℝ, l < r' ∧
      ψ '' (t.closedInterior ∩ {x | φ x = 0}) = Set.Icc l r' ∧
      (∃ n : ℕ, r' - l = (n : ℝ)) ∧
      ∀ τ ∈ Set.Ioo l r', ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        p + τ • !₂[u₀, u₁] + ε • !₂[sgn * (-u₁), sgn * u₀] ∈ interior t.closedInterior := by
  intro ψ φ
  let Z : Finset (Fin 3) := Finset.univ.filter (fun m : Fin 3 ↦ φ (t.points m) = 0)
  have hZ_card : Z.card = 2 := hcard2
  obtain ⟨m₁', m₂', hm₁₂', hZ_eq⟩ := Finset.card_eq_two.mp hZ_card
  have hsdiff_card : (Finset.univ \ Z).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hZ_card]
  obtain ⟨m₀, hsdiff_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hm₀_not_Z : m₀ ∉ Z := by
    have : m₀ ∈ Finset.univ \ Z := hsdiff_eq ▸ Finset.mem_singleton_self m₀
    exact (Finset.mem_sdiff.mp this).2
  have hφ₀_pos : 0 < φ (t.points m₀) := by
    refine lt_of_le_of_ne (hφ_nn m₀) (fun heq ↦ hm₀_not_Z ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, heq.symm⟩
  have hφ₁' : φ (t.points m₁') = 0 := by
    have : m₁' ∈ Z := hZ_eq ▸ Finset.mem_insert_self m₁' {m₂'}
    exact (Finset.mem_filter.mp this).2
  have hφ₂' : φ (t.points m₂') = 0 := by
    have : m₂' ∈ Z := hZ_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂')
    exact (Finset.mem_filter.mp this).2
  have hψ_ne' : ψ (t.points m₁') ≠ ψ (t.points m₂') := by
    intro heq
    have hsq := frame_dist_sq p (t.points m₁') (t.points m₂') u₀ u₁ sgn hu hsgn
    have h0 : dist (t.points m₁') (t.points m₂') ^ 2 = 0 := by
      dsimp [ψ, φ] at heq hφ₁' hφ₂'; rw [hsq, heq, hφ₁', hφ₂']; ring
    have hd0 : dist (t.points m₁') (t.points m₂') = 0 := sq_eq_zero_iff.mp h0
    exact t.independent.injective.ne hm₁₂' (dist_eq_zero.mp hd0)
  have hord : ∃ m₁ m₂ : Fin 3, m₁ ≠ m₂ ∧ m₀ ≠ m₁ ∧ m₀ ≠ m₂ ∧
      φ (t.points m₁) = 0 ∧ φ (t.points m₂) = 0 ∧ ψ (t.points m₁) < ψ (t.points m₂) := by
    have hm₀₁' : m₀ ≠ m₁' := fun h ↦ hm₀_not_Z (h ▸ hZ_eq ▸ Finset.mem_insert_self m₁' {m₂'})
    have hm₀₂' : m₀ ≠ m₂' := fun h ↦ hm₀_not_Z
      (h ▸ hZ_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂'))
    rcases lt_or_gt_of_ne hψ_ne' with hlt | hgt
    · exact ⟨m₁', m₂', hm₁₂', hm₀₁', hm₀₂', hφ₁', hφ₂', hlt⟩
    · exact ⟨m₂', m₁', hm₁₂'.symm, hm₀₂', hm₀₁', hφ₂', hφ₁', hgt⟩
  obtain ⟨m₁, m₂, hm₁₂, hm₀₁, hm₀₂, hφ₁, hφ₂, hlt⟩ := hord
  let l := ψ (t.points m₁); let r' := ψ (t.points m₂)
  let h₀ := φ (t.points m₀)
  have hlr' : l < r' := hlt
  refine ⟨l, r', hlr', ?_, ?_,
    interior_lift_of_edge p u₀ u₁ sgn hu hsgn hm₁₂ hm₀₁ hm₀₂ hφ₀_pos hφ₁ hφ₂ hlt⟩
  · ext s
    constructor
    · rintro ⟨x, ⟨hx_mem, hx_φ⟩, rfl⟩
      obtain ⟨w, hw_nn, hw_sum, rfl⟩ := (mem_closedInterior_iff_exists_weights t x).mp hx_mem
      change φ (∑ m : Fin 3, w m • t.points m) = 0 at hx_φ
      have hφ_x : φ (∑ m : Fin 3, w m • t.points m) =
          w m₀ * h₀ + w m₁ * 0 + w m₂ * 0 := by
        dsimp [φ, h₀]
        rw [affine_coord_sum (sgn * (-u₁)) (sgn * u₀) p w t.points hw_sum,
          sum_fin3_eq hm₀₁ hm₀₂.symm hm₁₂.symm]
        dsimp [φ] at hφ₁ hφ₂; rw [hφ₁, hφ₂]
      have hwm₀ : w m₀ = 0 := by
        have : w m₀ * h₀ = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hφ₀_pos.ne'
      have hsum12 : w m₁ + w m₂ = 1 := by
        have := sum_fin3_eq hm₀₁ hm₀₂.symm hm₁₂.symm w; linarith
      have hψ_x : ψ (∑ m : Fin 3, w m • t.points m) = w m₁ * l + w m₂ * r' := by
        dsimp [ψ, l, r']
        rw [affine_coord_sum u₀ u₁ p w t.points hw_sum,
          sum_fin3_eq hm₀₁ hm₀₂.symm hm₁₂.symm, hwm₀, zero_mul, zero_add]
      rw [hψ_x]
      have h1 : 0 ≤ w m₂ * (r' - l) := mul_nonneg (hw_nn m₂) (sub_nonneg.mpr hlr'.le)
      have h2 : 0 ≤ w m₁ * (r' - l) := mul_nonneg (hw_nn m₁) (sub_nonneg.mpr hlr'.le)
      have heq1 : w m₁ * l + w m₂ * r' - l = w m₂ * (r' - l) := by
        linear_combination l * hsum12
      have heq2 : r' - (w m₁ * l + w m₂ * r') = w m₁ * (r' - l) := by
        linear_combination -r' * hsum12
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hsl, hsr⟩
      let lam : ℝ := (s - l) / (r' - l)
      have hrl_pos : 0 < r' - l := sub_pos.mpr hlr'
      have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hsl) hrl_pos.le
      have hlam1 : lam ≤ 1 := (div_le_one hrl_pos).mpr (by linarith)
      let x : Plane := (1 - lam) • t.points m₁ + lam • t.points m₂
      have hx_mem : x ∈ t.closedInterior := by
        have hconv : Convex ℝ t.closedInterior :=
          t.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _
        have h1 : t.points m₁ ∈ t.closedInterior :=
          t.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨m₁, rfl⟩
        have h2 : t.points m₂ ∈ t.closedInterior :=
          t.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨m₂, rfl⟩
        exact hconv h1 h2 (by linarith) hlam0 (by ring)
      have hx_φ : φ x = 0 := by
        change (sgn * (-u₁)) * ((1 - lam) * t.points m₁ 0 + lam * t.points m₂ 0 - p 0) +
          (sgn * u₀) * ((1 - lam) * t.points m₁ 1 + lam * t.points m₂ 1 - p 1) = 0
        dsimp [φ] at hφ₁ hφ₂
        linear_combination (1 - lam) * hφ₁ + lam * hφ₂
      have hx_ψ : ψ x = s := by
        change u₀ * ((1 - lam) * t.points m₁ 0 + lam * t.points m₂ 0 - p 0) +
          u₁ * ((1 - lam) * t.points m₁ 1 + lam * t.points m₂ 1 - p 1) = s
        have hlin : u₀ * ((1 - lam) * t.points m₁ 0 + lam * t.points m₂ 0 - p 0) +
            u₁ * ((1 - lam) * t.points m₁ 1 + lam * t.points m₂ 1 - p 1) =
            (1 - lam) * l + lam * r' := by dsimp [l, r', ψ]; ring
        rw [hlin]; dsimp [lam]; field_simp [hrl_pos.ne']; ring
      exact ⟨x, ⟨hx_mem, hx_φ⟩, hx_ψ⟩
  · obtain ⟨n, hn⟩ := exists_nat_dist_of_hasSideLengths hside hm₁₂
    have hsq := frame_dist_sq p (t.points m₁) (t.points m₂) u₀ u₁ sgn hu hsgn
    have hd_sq : dist (t.points m₁) (t.points m₂) ^ 2 = (r' - l) ^ 2 := by
      dsimp [l, r', ψ, φ] at hφ₁ hφ₂ ⊢; rw [hsq, hφ₁, hφ₂]; ring
    have hr_eq : r' - l = dist (t.points m₁) (t.points m₂) :=
      (sq_eq_sq₀ (sub_pos.mpr hlr').le dist_nonneg).mp hd_sq.symm
    exact ⟨n, hr_eq.trans hn⟩

/-- **Boundary-edge integrality for integer-sided triangle tilings**:
if a triangle $T$ in `Plane` tiles into $N$ copies of an integer-sided triangle $(a, b, c)$, then
every side of $T$ has positive integer length (as a sum of side lengths of tiles lying along that
boundary edge). -/
theorem exists_nat_dist_edge_of_tilesInto {T : Affine.Triangle ℝ Plane} {N a b c : ℕ}
    (htile : TilesInto T.closedInterior N (a : ℝ) (b : ℝ) (c : ℝ))
    {i j : Fin 3} (hij : i ≠ j) :
    ∃ L : ℕ, 0 < L ∧ dist (T.points i) (T.points j) = (L : ℝ) := by
  classical
  rcases tilesInto_iff.mp htile with ⟨D, hD, _, hside⟩
  have hk_ex : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by fin_cases i <;> fin_cases j <;> decide
  obtain ⟨k, hki, hkj⟩ := hk_ex
  let p := T.points i; let q := T.points j; let r := T.points k
  let L_real := dist p q
  have hL_pos : 0 < L_real := dist_pos.mpr (T.independent.injective.ne hij)
  let u₀ : ℝ := (q 0 - p 0) / L_real
  let u₁ : ℝ := (q 1 - p 1) / L_real
  have hu_sq : u₀ ^ 2 + u₁ ^ 2 = 1 := by
    have hdist : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 = L_real ^ 2 := by
      have h := EuclideanSpace.dist_sq_eq q p
      rw [Fin.sum_univ_two] at h
      simp only [Real.dist_eq, sq_abs] at h
      rw [← h, dist_comm]
    dsimp [u₀, u₁]; field_simp [hL_pos.ne']; exact hdist
  let d₀ : ℝ := (-u₁) * (r 0 - p 0) + u₀ * (r 1 - p 1)
  have hd₀_ne : d₀ ≠ 0 := by
    intro hd0
    let cc : ℝ := (u₀ * (r 0 - p 0) + u₁ * (r 1 - p 1)) / L_real
    apply not_collinear_triangle T hij hki hkj cc
    ext m; fin_cases m
    · change r 0 - p 0 = cc * (q 0 - p 0)
      have hq0 : q 0 - p 0 = L_real * u₀ := by dsimp [u₀]; field_simp [hL_pos.ne']
      rw [hq0]; dsimp [cc]
      have h1 : (u₀ * (r 0 - p 0) + u₁ * (r 1 - p 1)) / L_real * (L_real * u₀) =
          u₀ ^ 2 * (r 0 - p 0) + u₀ * u₁ * (r 1 - p 1) := by field_simp [hL_pos.ne']
      rw [h1]; dsimp [d₀] at hd0
      linear_combination -(r 0 - p 0) * hu_sq - u₁ * hd0
    · change r 1 - p 1 = cc * (q 1 - p 1)
      have hq1 : q 1 - p 1 = L_real * u₁ := by dsimp [u₁]; field_simp [hL_pos.ne']
      rw [hq1]; dsimp [cc]
      have h1 : (u₀ * (r 0 - p 0) + u₁ * (r 1 - p 1)) / L_real * (L_real * u₁) =
          u₀ * u₁ * (r 0 - p 0) + u₁ ^ 2 * (r 1 - p 1) := by field_simp [hL_pos.ne']
      rw [h1]; dsimp [d₀] at hd0
      linear_combination -(r 1 - p 1) * hu_sq + u₀ * hd0
  let sgn : ℝ := if 0 < d₀ then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_d₀ : 0 < sgn * d₀ := by
    dsimp [sgn]; split_ifs with h
    · linarith
    · have : d₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hd₀_ne; linarith
  let ψ : Plane → ℝ := fun x ↦ u₀ * (x 0 - p 0) + u₁ * (x 1 - p 1)
  let φ : Plane → ℝ := fun x ↦ (sgn * (-u₁)) * (x 0 - p 0) + (sgn * u₀) * (x 1 - p 1)
  have hφ_p : φ p = 0 := by dsimp [φ]; ring
  have hφ_q : φ q = 0 := by
    dsimp [φ, u₀, u₁]; field_simp [hL_pos.ne']; ring
  have hφ_r : 0 < φ r := by
    have : φ r = sgn * d₀ := by dsimp [φ, d₀]; ring
    rw [this]; exact hsgn_d₀
  have hψ_p : ψ p = 0 := by dsimp [ψ]; ring
  have hψ_q : ψ q = L_real := by
    dsimp [ψ]
    have hq0 : q 0 - p 0 = L_real * u₀ := by dsimp [u₀]; field_simp [hL_pos.ne']
    have hq1 : q 1 - p 1 = L_real * u₁ := by dsimp [u₁]; field_simp [hL_pos.ne']
    rw [hq0, hq1]; linear_combination L_real * hu_sq
  have hT_φ_nn : ∀ x ∈ T.closedInterior, 0 ≤ φ x := by
    intro x hx
    obtain ⟨w, hw_nn, hw_sum, rfl⟩ := (mem_closedInterior_iff_exists_weights T x).mp hx
    dsimp [φ]
    rw [affine_coord_sum (sgn * (-u₁)) (sgn * u₀) p w T.points hw_sum,
      sum_fin3_eq hij hki hkj]
    change w i * φ p + w j * φ q + w k * φ r ≥ 0
    rw [hφ_p, hφ_q]
    nlinarith [hw_nn k, hφ_r]
  have hT_edge : ψ '' (T.closedInterior ∩ {x | φ x = 0}) = Set.Icc 0 L_real := by
    ext s
    constructor
    · rintro ⟨x, ⟨hx_mem, hx_φ⟩, rfl⟩
      obtain ⟨w, hw_nn, hw_sum, rfl⟩ := (mem_closedInterior_iff_exists_weights T x).mp hx_mem
      have hφ_x : φ (∑ m : Fin 3, w m • T.points m) = w k * φ r := by
        dsimp [φ]
        rw [affine_coord_sum (sgn * (-u₁)) (sgn * u₀) p w T.points hw_sum,
          sum_fin3_eq hij hki hkj]
        change w i * φ p + w j * φ q + w k * φ r = _
        rw [hφ_p, hφ_q]; ring
      have hwk : w k = 0 :=
        (mul_eq_zero.mp (hφ_x.symm.trans hx_φ)).resolve_right hφ_r.ne'
      have hsum_ij : w i + w j = 1 := by
        have := sum_fin3_eq hij hki hkj w; linarith
      have hψ_x : ψ (∑ m : Fin 3, w m • T.points m) = w j * L_real := by
        dsimp [ψ]
        rw [affine_coord_sum u₀ u₁ p w T.points hw_sum, sum_fin3_eq hij hki hkj]
        change w i * ψ p + w j * ψ q + w k * ψ r = _
        rw [hψ_p, hψ_q, hwk]; ring
      rw [hψ_x]
      exact ⟨mul_nonneg (hw_nn j) hL_pos.le, by nlinarith [hw_nn i, hL_pos]⟩
    · rintro ⟨hs0, hsL⟩
      let lam : ℝ := s / L_real
      have hlam0 : 0 ≤ lam := div_nonneg hs0 hL_pos.le
      have hlam1 : lam ≤ 1 := (div_le_one hL_pos).mpr hsL
      let x : Plane := (1 - lam) • p + lam • q
      have hx_mem : x ∈ T.closedInterior := by
        have hconv : Convex ℝ T.closedInterior :=
          T.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _
        have hp_m : p ∈ T.closedInterior :=
          T.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨i, rfl⟩
        have hq_m : q ∈ T.closedInterior :=
          T.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨j, rfl⟩
        exact hconv hp_m hq_m (by linarith) hlam0 (by ring)
      have hx_φ : φ x = 0 := by
        change (sgn * (-u₁)) * ((1 - lam) * p 0 + lam * q 0 - p 0) +
          (sgn * u₀) * ((1 - lam) * p 1 + lam * q 1 - p 1) = 0
        dsimp [φ] at hφ_q
        linear_combination lam * hφ_q
      have hx_ψ : ψ x = s := by
        change u₀ * ((1 - lam) * p 0 + lam * q 0 - p 0) +
          u₁ * ((1 - lam) * p 1 + lam * q 1 - p 1) = s
        have hlin : u₀ * ((1 - lam) * p 0 + lam * q 0 - p 0) +
            u₁ * ((1 - lam) * p 1 + lam * q 1 - p 1) = lam * ψ q := by dsimp [ψ]; ring
        rw [hlin, hψ_q]; dsimp [lam]; field_simp [hL_pos.ne']
      exact ⟨x, ⟨hx_mem, hx_φ⟩, hx_ψ⟩
  let Z : Affine.Triangle ℝ Plane → Finset (Fin 3) :=
    fun t ↦ Finset.univ.filter (fun m : Fin 3 ↦ φ (t.points m) = 0)
  have ht_φ_nn : ∀ t ∈ D, ∀ m : Fin 3, 0 ≤ φ (t.points m) := fun t ht m ↦
    hT_φ_nn (t.points m) (hD.subset_of_mem ht
      (t.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨m, rfl⟩))
  have hcard_ne3 : ∀ t ∈ D, (Z t).card ≠ 3 := by
    intro t _ h3
    have hZ_univ : Z t = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h3])
    have hφ_all : ∀ m : Fin 3, φ (t.points m) = 0 := fun m ↦ by
      have hmem : m ∈ Z t := hZ_univ ▸ Finset.mem_univ m
      exact (Finset.mem_filter.mp hmem).2
    have hψ10 : ψ (t.points 1) ≠ ψ (t.points 0) := by
      intro heq
      have hsq := frame_dist_sq p (t.points 1) (t.points 0) u₀ u₁ sgn hu_sq hsgn_sq
      have hd0 : dist (t.points 1) (t.points 0) ^ 2 = 0 := by
        dsimp [ψ, φ] at heq hφ_all; rw [hsq, heq, hφ_all 1, hφ_all 0]; ring
      exact t.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0)
        (dist_eq_zero.mp (sq_eq_zero_iff.mp hd0))
    let cc : ℝ := (ψ (t.points 2) - ψ (t.points 0)) / (ψ (t.points 1) - ψ (t.points 0))
    apply not_collinear_triangle t (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 1) cc
    have hr : ∀ m : Fin 3, t.points m = p + ψ (t.points m) • !₂[u₀, u₁] := fun m ↦ by
      have hrec := frame_reconstruct p (t.points m) u₀ u₁ sgn hu_sq hsgn_sq
      have h0 := hφ_all m; dsimp [ψ, φ] at h0 ⊢
      rw [h0, zero_smul, add_zero] at hrec; exact hrec
    rw [hr 0, hr 1, hr 2]
    have hne_sub : ψ (t.points 1) - ψ (t.points 0) ≠ 0 := sub_ne_zero.mpr hψ10
    have hcc : cc * (ψ (t.points 1) - ψ (t.points 0)) = ψ (t.points 2) - ψ (t.points 0) :=
      div_mul_cancel₀ _ hne_sub
    ext m; fin_cases m
    · change (p 0 + ψ (t.points 2) * u₀) - (p 0 + ψ (t.points 0) * u₀) =
        cc * ((p 0 + ψ (t.points 1) * u₀) - (p 0 + ψ (t.points 0) * u₀))
      linear_combination -u₀ * hcc
    · change (p 1 + ψ (t.points 2) * u₁) - (p 1 + ψ (t.points 0) * u₁) =
        cc * ((p 1 + ψ (t.points 1) * u₁) - (p 1 + ψ (t.points 0) * u₁))
      linear_combination -u₁ * hcc
  let D₂ : Finset (Affine.Triangle ℝ Plane) := D.filter (fun t ↦ (Z t).card = 2)
  let D₁ : Finset (Affine.Triangle ℝ Plane) := D.filter (fun t ↦ (Z t).card = 1)
  have hD₂_spec : ∀ t ∈ D₂, ∃ l r' : ℝ, l < r' ∧
      ψ '' (t.closedInterior ∩ {x | φ x = 0}) = Set.Icc l r' ∧
      (∃ n : ℕ, r' - l = (n : ℝ)) ∧
      ∀ τ ∈ Set.Ioo l r', ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        p + τ • !₂[u₀, u₁] + ε • !₂[sgn * (-u₁), sgn * u₀] ∈ interior t.closedInterior := by
    intro t ht
    obtain ⟨htD, hcard2⟩ := Finset.mem_filter.mp ht
    exact boundary_card_two_spec p u₀ u₁ sgn hu_sq hsgn_sq (hside t htD) (ht_φ_nn t htD) hcard2
  let l : Affine.Triangle ℝ Plane → ℝ :=
    fun t ↦ if h : t ∈ D₂ then (hD₂_spec t h).choose else 0
  let r' : Affine.Triangle ℝ Plane → ℝ :=
    fun t ↦ if h : t ∈ D₂ then (hD₂_spec t h).choose_spec.choose else 0
  have hlr : ∀ t ∈ D₂, l t < r' t := fun t ht ↦ by
    simp only [l, r', ht, ↓reduceDIte]; exact (hD₂_spec t ht).choose_spec.choose_spec.1
  have himg : ∀ t ∈ D₂, ψ '' (t.closedInterior ∩ {x | φ x = 0}) = Set.Icc (l t) (r' t) :=
    fun t ht ↦ by
      simp only [l, r', ht, ↓reduceDIte]; exact (hD₂_spec t ht).choose_spec.choose_spec.2.1
  have hnat : ∀ t ∈ D₂, ∃ n : ℕ, r' t - l t = (n : ℝ) := fun t ht ↦ by
    simp only [l, r', ht, ↓reduceDIte]; exact (hD₂_spec t ht).choose_spec.choose_spec.2.2.1
  have hlift : ∀ t ∈ D₂, ∀ τ ∈ Set.Ioo (l t) (r' t), ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        p + τ • !₂[u₀, u₁] + ε • !₂[sgn * (-u₁), sgn * u₀] ∈ interior t.closedInterior :=
    fun t ht ↦ by
      simp only [l, r', ht, ↓reduceDIte]; exact (hD₂_spec t ht).choose_spec.choose_spec.2.2.2
  have hD₁_spec : ∀ t ∈ D₁, ∃ s₀ : ℝ, ψ '' (t.closedInterior ∩ {x | φ x = 0}) ⊆ {s₀} := by
    intro t ht
    obtain ⟨htD, hcard1⟩ := Finset.mem_filter.mp ht
    obtain ⟨m₀, hZ1⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨ψ (t.points m₀), ?_⟩
    rintro s ⟨x, ⟨hx_mem, hx_φ⟩, rfl⟩
    obtain ⟨w, hw_nn, hw_sum, rfl⟩ := (mem_closedInterior_iff_exists_weights t x).mp hx_mem
    have hφ_sum : ∑ m : Fin 3, w m * φ (t.points m) = 0 := by
      have := affine_coord_sum (sgn * (-u₁)) (sgn * u₀) p w t.points hw_sum
      dsimp [φ] at hx_φ ⊢; linarith
    have hzero : ∀ m : Fin 3, m ≠ m₀ → w m = 0 := by
      intro m hm
      have hterm : w m * φ (t.points m) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun m' _ ↦
          mul_nonneg (hw_nn m') (ht_φ_nn t htD m')).mp hφ_sum m (Finset.mem_univ m)
      have hφ_ne : φ (t.points m) ≠ 0 := by
        intro h0
        have : m ∈ Z t := Finset.mem_filter.mpr ⟨Finset.mem_univ m, h0⟩
        rw [hZ1, Finset.mem_singleton] at this
        exact hm this
      exact (mul_eq_zero.mp hterm).resolve_right hφ_ne
    have hwm₀ : w m₀ = 1 := by
      rw [← hw_sum]
      exact (Finset.sum_eq_single m₀ (fun m _ hm ↦ hzero m hm)
        (fun h ↦ (h (Finset.mem_univ m₀)).elim)).symm
    have hψ_x : ψ (∑ m : Fin 3, w m • t.points m) = ψ (t.points m₀) := by
      dsimp [ψ]
      rw [affine_coord_sum u₀ u₁ p w t.points hw_sum,
        Finset.sum_eq_single m₀ (fun m _ hm ↦ by rw [hzero m hm, zero_mul])
          (fun h ↦ (h (Finset.mem_univ m₀)).elim), hwm₀, one_mul]
    exact Set.mem_singleton_iff.mpr hψ_x
  let s₁ : Affine.Triangle ℝ Plane → ℝ :=
    fun t ↦ if h : t ∈ D₁ then (hD₁_spec t h).choose else 0
  let F : Set ℝ := ⋃ t ∈ D₁, {s₁ t}
  have hF_null : volume F = 0 :=
    (D₁.finite_toSet.biUnion fun _ _ ↦ Set.finite_singleton _).measure_zero volume
  have hdisj_Ioo : (D₂ : Set (Affine.Triangle ℝ Plane)).PairwiseDisjoint
      (fun t ↦ Set.Ioo (l t) (r' t)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    refine Set.disjoint_left.mpr fun τ hτ₁ hτ₂ ↦ ?_
    obtain ⟨ε₁, hε₁, hlift₁⟩ := hlift t₁ ht₁ τ hτ₁
    obtain ⟨ε₂, hε₂, hlift₂⟩ := hlift t₂ ht₂ τ hτ₂
    let ε := min ε₁ ε₂ / 2
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have h1 : p + τ • !₂[u₀, u₁] + ε • !₂[sgn * (-u₁), sgn * u₀] ∈ interior t₁.closedInterior :=
      hlift₁ ε ⟨hε_pos, lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_left _ _)⟩
    have h2 : p + τ • !₂[u₀, u₁] + ε • !₂[sgn * (-u₁), sgn * u₀] ∈ interior t₂.closedInterior :=
      hlift₂ ε ⟨hε_pos, lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_right _ _)⟩
    exact Set.disjoint_left.mp
      (hD.1 (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1 hne) h1 h2
  have hsub_lower : (⋃ t ∈ D₂, Set.Ioo (l t) (r' t)) ⊆ Set.Icc 0 L_real := by
    refine Set.iUnion₂_subset fun t ht ↦ ?_
    calc Set.Ioo (l t) (r' t) ⊆ Set.Icc (l t) (r' t) := Set.Ioo_subset_Icc_self
      _ = ψ '' (t.closedInterior ∩ {x | φ x = 0}) := (himg t ht).symm
      _ ⊆ ψ '' (T.closedInterior ∩ {x | φ x = 0}) :=
        Set.image_mono (Set.inter_subset_inter_left _
          (hD.subset_of_mem (Finset.mem_filter.mp ht).1))
      _ = Set.Icc 0 L_real := hT_edge
  have hsub_upper : Set.Icc 0 L_real ⊆ (⋃ t ∈ D₂, Set.Icc (l t) (r' t)) ∪ F := by
    intro s hs
    rw [← hT_edge] at hs
    obtain ⟨x, ⟨hxT, hx_φ⟩, rfl⟩ := hs
    rw [← hD.2, Set.mem_iUnion₂] at hxT
    obtain ⟨t, htD, hxt⟩ := hxT
    have hle3 : (Z t).card ≤ 3 := by
      calc (Z t).card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ _
        _ = 3 := by decide
    have hne3 := hcard_ne3 t htD
    rcases (by omega : (Z t).card = 0 ∨ (Z t).card = 1 ∨ (Z t).card = 2) with h0 | h1 | h2
    · exfalso
      obtain ⟨w, hw_nn, hw_sum, rfl⟩ := (mem_closedInterior_iff_exists_weights t x).mp hxt
      change φ (∑ m : Fin 3, w m • t.points m) = 0 at hx_φ
      have hφ_pos : ∀ m : Fin 3, 0 < φ (t.points m) := fun m ↦
        lt_of_le_of_ne (ht_φ_nn t htD m) (fun heq ↦ by
          have hmem : m ∈ Z t := Finset.mem_filter.mpr ⟨Finset.mem_univ m, heq.symm⟩
          rw [Finset.card_eq_zero.mp h0] at hmem; exact Finset.notMem_empty m hmem)
      have hφ_x : 0 < φ (∑ m : Fin 3, w m • t.points m) := by
        dsimp [φ]
        rw [affine_coord_sum (sgn * (-u₁)) (sgn * u₀) p w t.points hw_sum]
        have hex : ∃ m : Fin 3, 0 < w m := by
          by_contra hall; push Not at hall
          have : ∑ m : Fin 3, w m ≤ 0 := Finset.sum_nonpos fun m _ ↦ hall m
          linarith
        obtain ⟨m₀, hm₀⟩ := hex
        exact Finset.sum_pos' (fun m _ ↦ mul_nonneg (hw_nn m) (hφ_pos m).le)
          ⟨m₀, Finset.mem_univ m₀, mul_pos hm₀ (hφ_pos m₀)⟩
      linarith
    · refine Or.inr ?_
      have ht1 : t ∈ D₁ := Finset.mem_filter.mpr ⟨htD, h1⟩
      have hmem : ψ x ∈ ({s₁ t} : Set ℝ) := by
        have hspec := (hD₁_spec t ht1).choose_spec
        simp only [s₁, ht1, ↓reduceDIte]
        exact hspec ⟨x, ⟨hxt, hx_φ⟩, rfl⟩
      exact Set.mem_biUnion ht1 hmem
    · refine Or.inl ?_
      have ht2 : t ∈ D₂ := Finset.mem_filter.mpr ⟨htD, h2⟩
      exact Set.mem_biUnion ht2 (himg t ht2 ▸ ⟨x, ⟨hxt, hx_φ⟩, rfl⟩)
  have hmeas_le : ∑ t ∈ D₂, ENNReal.ofReal (r' t - l t) ≤ ENNReal.ofReal L_real := by
    calc ∑ t ∈ D₂, ENNReal.ofReal (r' t - l t)
        = ∑ t ∈ D₂, volume (Set.Ioo (l t) (r' t)) :=
          Finset.sum_congr rfl fun t _ ↦ Real.volume_Ioo.symm
      _ = volume (⋃ t ∈ D₂, Set.Ioo (l t) (r' t)) :=
          (measure_biUnion_finset hdisj_Ioo fun _ _ ↦ measurableSet_Ioo).symm
      _ ≤ volume (Set.Icc 0 L_real) := measure_mono hsub_lower
      _ = ENNReal.ofReal L_real := by rw [Real.volume_Icc, sub_zero]
  have hmeas_ge : ENNReal.ofReal L_real ≤ ∑ t ∈ D₂, ENNReal.ofReal (r' t - l t) := by
    calc ENNReal.ofReal L_real
        = volume (Set.Icc 0 L_real) := by rw [Real.volume_Icc, sub_zero]
      _ ≤ volume ((⋃ t ∈ D₂, Set.Icc (l t) (r' t)) ∪ F) := measure_mono hsub_upper
      _ ≤ volume (⋃ t ∈ D₂, Set.Icc (l t) (r' t)) + volume F := measure_union_le _ _
      _ = volume (⋃ t ∈ D₂, Set.Icc (l t) (r' t)) := by rw [hF_null, add_zero]
      _ ≤ ∑ t ∈ D₂, volume (Set.Icc (l t) (r' t)) := measure_biUnion_finset_le D₂ _
      _ = ∑ t ∈ D₂, ENNReal.ofReal (r' t - l t) :=
          Finset.sum_congr rfl fun t _ ↦ Real.volume_Icc
  have hmeas_eq : ENNReal.ofReal (∑ t ∈ D₂, (r' t - l t)) = ENNReal.ofReal L_real := by
    rw [ENNReal.ofReal_sum_of_nonneg fun t ht ↦ sub_nonneg.mpr (hlr t ht).le]
    exact le_antisymm hmeas_le hmeas_ge
  have hsum_real : ∑ t ∈ D₂, (r' t - l t) = L_real :=
    (ENNReal.ofReal_eq_ofReal_iff
      (Finset.sum_nonneg fun t ht ↦ sub_nonneg.mpr (hlr t ht).le) hL_pos.le).mp hmeas_eq
  let n_of : Affine.Triangle ℝ Plane → ℕ :=
    fun t ↦ if h : t ∈ D₂ then (hnat t h).choose else 0
  let L : ℕ := ∑ t ∈ D₂, n_of t
  have hL_eq : L_real = (L : ℝ) := by
    rw [← hsum_real]
    dsimp [L]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [n_of, ht, ↓reduceDIte]; exact (hnat t ht).choose_spec
  have hL_nat_pos : 0 < L := Nat.cast_pos.mp (hL_eq ▸ hL_pos)
  exact ⟨L, hL_nat_pos, hL_eq⟩

end Papers.arxiv_2512_22696
