module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan X Zhang, "Tiling Triangles with $2π/3$
   Angles", arXiv:2512.22696, https://arxiv.org/abs/2512.22696v4. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22696.Dissection

/-!
# Section 2: Preliminaries, Frobenius Number, Parallelograms, and Ideal Trapezoids

This module formalizes Section 2 (`\label{sec:prelims}`,
`main.tex:87–212`) of Yan X Zhang, *Tiling Triangles With $2\pi/3$ Angles*
(`arXiv:2512.22696v4`):

* **Convex quadrilaterals (`parallelogram60`, `idealTrapezoid`)**: genuine planar convex hulls in
  `EuclideanSpace ℝ (Fin 2)` with Euclidean side lengths, interior angles ($\pi/3$ and $2\pi/3$),
  2-triangle diagonal dissections, and exact Lebesgue areas `measureReal_parallelogram60` and
  `measureReal_idealTrapezoid`.
* **Notation clarification for Section 2.2 (`main.tex:114` vs `main.tex:117, 208`)**:
  `idealTrapezoid_longer_parallel_side_eq_add` and `tileSetup_a_sq_add_b_sq_gt_ab` — in an ideal
  trapezoid $ABCD$ with $AB \parallel CD$ and $\angle DAB = \angle ABC = \pi/3$, the parallel and
  lateral sides satisfy $|AB| = |CD| + |AD|$; since $a^2 + b^2 > ab$ for all $a, b > 0$, the
  parameters $x = a^2 + b^2$ and $y = ab$ of Lemma 1 (`main.tex:117`) denote the shorter parallel
  side $x = |CD|$ and lateral side $y = |AD| = |BC| = |AB| - |CD|$ (as explicitly stated in the
  proof of Proposition 3 on `main.tex:208`, `y = |AD| = kab`, and labeled in Figures 2, 4, and 6).
* **Lemma 1 (`\label{lem:trapezoid-1}`, `main.tex:116–118`)**: `tilesInto_idealTrapezoid_basic` —
  the ideal trapezoid with $x = a^2 + b^2$ and $y = ab$ tiles into $2a^2 + 2b^2 + ab$ copies of
  $(a, b, c)$.
* **Proposition 2 (`\label{prop:frobenius-2}`, `main.tex:175–178`)**:
  `exists_nat_comb_of_frobenius` — if $\gcd(a, b) = 1$ and $x > ab - a - b$, then
  $x \in a\mathbb{N}_0 + b\mathbb{N}_0$.
* **Lemma 2 (`\label{lem:parallelogram-1}`, `main.tex:180–182`)**: `tilesInto_parallelogram60` —
  a parallelogram with angles $(2\pi/3, \pi/3, 2\pi/3, \pi/3)$ and side lengths $y = ab$ and
  $x > ab - a - b$ tiles into $2x$ copies of $(a, b, c)$.
* **Proposition 3 (`\label{prop:trapezoid-2}`, `main.tex:195–197`, proof `main.tex:207–211`)**:
  `tilesInto_idealTrapezoid` — an ideal trapezoid with $x > c^2 - a - b$ and $(ab) \mid y$ tiles
  into $(a, b, c)$.
-/

public section

open MeasureTheory Module Set EuclideanGeometry
open scoped EuclideanGeometry Real Matrix

namespace Papers.arxiv_2512_22696

/-! ### Section 1: 4-Vertex Convex Hull Diagonal Decomposition -/

/-- If four points $A, B, C, D$ in `Plane` satisfy a positive diagonal crossing relation
$\alpha A + \beta C = \gamma B + \delta D$ with $\alpha, \beta \ge 0$, $\gamma, \delta > 0$, and
$\alpha + \beta = \gamma + \delta$, then
$\mathrm{convexHull}\,\mathbb{R}\,\{A, B, C, D\} =
\mathrm{convexHull}\,\mathbb{R}\,\{A, B, C\} \cup \mathrm{convexHull}\,\mathbb{R}\,\{A, C, D\}$. -/
theorem convexHull_four_eq_union {A B C D : Plane} {α β γ δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 < γ) (hδ : 0 < δ) (hsum : α + β = γ + δ)
    (hcross : α • A + β • C = γ • B + δ • D) :
    convexHull ℝ ({A, B, C, D} : Set Plane) =
      convexHull ℝ ({A, B, C} : Set Plane) ∪ convexHull ℝ ({A, C, D} : Set Plane) := by
  refine Subset.antisymm ?_ (union_subset
    (convexHull_mono (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp))
    (convexHull_mono (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp)))
  have hsub : ({A, B, C, D} : Set Plane) ⊆ Set.range ![A, B, C, D] := by
    rintro x (rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  intro p hp
  have hp' : p ∈ convexHull ℝ (Set.range ![A, B, C, D]) := convexHull_mono hsub hp
  rw [convexHull_range_eq_exists_affineCombination] at hp'
  obtain ⟨s, w, hw_nn, hw_sum, rfl⟩ := hp'
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
  let u : Fin 4 → ℝ := fun i ↦ if i ∈ s then w i else 0
  have hu_nn : ∀ i : Fin 4, 0 ≤ u i := fun i ↦ by
    dsimp [u]; split_ifs with hi; exacts [hw_nn i hi, le_refl 0]
  have hu_sum : u 0 + u 1 + u 2 + u 3 = 1 := by
    have h1 : ∑ i : Fin 4, u i = ∑ i ∈ s, w i := by
      dsimp [u]; rw [← Finset.sum_filter, Finset.filter_univ_mem]
    rw [Fin.sum_univ_four] at h1; linarith
  have hu_comb : ∑ i ∈ s, w i • (![A, B, C, D] : Fin 4 → Plane) i =
      u 0 • A + u 1 • B + u 2 • C + u 3 • D := by
    have h1 : ∑ i : Fin 4, u i • (![A, B, C, D] : Fin 4 → Plane) i =
        ∑ i ∈ s, w i • (![A, B, C, D] : Fin 4 → Plane) i := by
      dsimp [u]
      simp only [ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_univ_mem]
    rw [← h1, Fin.sum_univ_four]; rfl
  rw [hu_comb]
  rcases le_total (u 3 / δ) (u 1 / γ) with hle | hle
  · left
    let t := u 3 / δ
    have ht_nn : 0 ≤ t := div_nonneg (hu_nn 3) hδ.le
    have h1_ge : 0 ≤ u 1 - t * γ := by
      have := (le_div_iff₀ hγ).mp hle; linarith
    have hpt : u 0 • A + u 1 • B + u 2 • C + u 3 • D =
        ∑ i : Fin 3, (![u 0 + t * α, u 1 - t * γ, u 2 + t * β] : Fin 3 → ℝ) i •
          (![A, B, C] : Fin 3 → Plane) i := by
      rw [Fin.sum_univ_three]
      change u 0 • A + u 1 • B + u 2 • C + u 3 • D =
        (u 0 + t * α) • A + (u 1 - t * γ) • B + (u 2 + t * β) • C
      have hD : u 3 • D = t • (δ • D) := by
        dsimp [t]; rw [smul_smul, div_mul_cancel₀ _ hδ.ne']
      have hδD : δ • D = α • A + β • C - γ • B := eq_sub_of_add_eq' hcross.symm
      rw [hD, hδD]; module
    rw [hpt]
    refine (convex_convexHull ℝ {A, B, C}).sum_mem (fun i _ ↦ ?_) ?_
      (fun i _ ↦ subset_convexHull ℝ {A, B, C} (by fin_cases i <;> simp))
    · fin_cases i
      · exact add_nonneg (hu_nn 0) (mul_nonneg ht_nn hα)
      · exact h1_ge
      · exact add_nonneg (hu_nn 2) (mul_nonneg ht_nn hβ)
    · rw [Fin.sum_univ_three]
      change (u 0 + t * α) + (u 1 - t * γ) + (u 2 + t * β) = 1
      have hδ_eq : t * δ = u 3 := div_mul_cancel₀ _ hδ.ne'
      have hts : t * (α + β) = t * (γ + δ) := by rw [hsum]
      linarith
  · right
    let t := u 1 / γ
    have ht_nn : 0 ≤ t := div_nonneg (hu_nn 1) hγ.le
    have h3_ge : 0 ≤ u 3 - t * δ := by
      have := (le_div_iff₀ hδ).mp hle; linarith
    have hpt : u 0 • A + u 1 • B + u 2 • C + u 3 • D =
        ∑ i : Fin 3, (![u 0 + t * α, u 2 + t * β, u 3 - t * δ] : Fin 3 → ℝ) i •
          (![A, C, D] : Fin 3 → Plane) i := by
      rw [Fin.sum_univ_three]
      change u 0 • A + u 1 • B + u 2 • C + u 3 • D =
        (u 0 + t * α) • A + (u 2 + t * β) • C + (u 3 - t * δ) • D
      have hB : u 1 • B = t • (γ • B) := by
        dsimp [t]; rw [smul_smul, div_mul_cancel₀ _ hγ.ne']
      have hγB : γ • B = α • A + β • C - δ • D := eq_sub_of_add_eq hcross.symm
      rw [hB, hγB]; module
    rw [hpt]
    refine (convex_convexHull ℝ {A, C, D}).sum_mem (fun i _ ↦ ?_) ?_
      (fun i _ ↦ subset_convexHull ℝ {A, C, D} (by fin_cases i <;> simp))
    · fin_cases i
      · exact add_nonneg (hu_nn 0) (mul_nonneg ht_nn hα)
      · exact add_nonneg (hu_nn 2) (mul_nonneg ht_nn hβ)
      · exact h3_ge
    · rw [Fin.sum_univ_three]
      change (u 0 + t * α) + (u 2 + t * β) + (u 3 - t * δ) = 1
      have hγ_eq : t * γ = u 1 := div_mul_cancel₀ _ hγ.ne'
      have hts : t * (α + β) = t * (γ + δ) := by rw [hsum]
      linarith

private lemma closedInterior_obliqueTriangle_eq (ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ : ℝ)
    (h : (ξ₁ - ξ₀) * (η₂ - η₀) - (η₁ - η₀) * (ξ₂ - ξ₀) ≠ 0) :
    (obliqueTriangle ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ h).closedInterior =
      convexHull ℝ ({oblique ξ₀ η₀, oblique ξ₁ η₁, oblique ξ₂ η₂} : Set Plane) := by
  rw [← (obliqueTriangle ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ h).convexHull_eq_closedInterior]
  congr 1
  ext p
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hp ↦ ?_⟩
  · fin_cases i
    · exact Or.inl (by simpa using hi.symm)
    · exact Or.inr (Or.inl (by simpa using hi.symm))
    · exact Or.inr (Or.inr (by simpa using hi.symm))
  · rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩

/-! ### Section 2: $(2\pi/3, \pi/3)$-Parallelograms and Ideal Trapezoids in `Plane` -/

/-- A planar parallelogram $ABCD$ with angles $(\pi/3, 2\pi/3, \pi/3, 2\pi/3)$ (or clockwise
$(2\pi/3, \pi/3, 2\pi/3, \pi/3)$ as in Lemma 2, `main.tex:180–182`)
and side lengths $x$ and $y$, anchored at `oblique ξ₀ η₀`. -/
noncomputable def parallelogram60 (ξ₀ η₀ x y : ℝ) : Set Plane :=
  convexHull ℝ
    ({oblique ξ₀ η₀, oblique (ξ₀ + x) η₀, oblique (ξ₀ + x) (η₀ + y), oblique ξ₀ (η₀ + y)} :
      Set Plane)

theorem parallelogram60_def (ξ₀ η₀ x y : ℝ) :
    parallelogram60 ξ₀ η₀ x y =
      convexHull ℝ
        ({oblique ξ₀ η₀, oblique (ξ₀ + x) η₀, oblique (ξ₀ + x) (η₀ + y), oblique ξ₀ (η₀ + y)} :
          Set Plane) := by rfl

theorem convex_parallelogram60 (ξ₀ η₀ x y : ℝ) : Convex ℝ (parallelogram60 ξ₀ η₀ x y) :=
  convex_convexHull ℝ _

theorem isCompact_parallelogram60 (ξ₀ η₀ x y : ℝ) : IsCompact (parallelogram60 ξ₀ η₀ x y) := by
  rw [parallelogram60_def]
  exact ((Set.finite_singleton _).insert _ |>.insert _ |>.insert _).isCompact_convexHull (𝕜 := ℝ)

theorem isClosed_parallelogram60 (ξ₀ η₀ x y : ℝ) : IsClosed (parallelogram60 ξ₀ η₀ x y) :=
  (isCompact_parallelogram60 ξ₀ η₀ x y).isClosed

theorem isBounded_parallelogram60 (ξ₀ η₀ x y : ℝ) :
    Bornology.IsBounded (parallelogram60 ξ₀ η₀ x y) :=
  (isCompact_parallelogram60 ξ₀ η₀ x y).isBounded

/-- Any point `oblique ξ η` with `ξ₀ ≤ ξ ≤ ξ₀ + x` and `η₀ ≤ η ≤ η₀ + y` ($x, y > 0$) belongs to
`parallelogram60 ξ₀ η₀ x y`. -/
theorem oblique_mem_parallelogram60 {ξ₀ η₀ x y ξ η : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hξ₀ : ξ₀ ≤ ξ) (hξ₁ : ξ ≤ ξ₀ + x) (hη₀ : η₀ ≤ η) (hη₁ : η ≤ η₀ + y) :
    oblique ξ η ∈ parallelogram60 ξ₀ η₀ x y := by
  let α := (ξ - ξ₀) / x
  let β := (η - η₀) / y
  have hα₀ : 0 ≤ α := div_nonneg (by linarith) hx.le
  have hα₁ : α ≤ 1 := (div_le_one hx).mpr (by linarith)
  have hβ₀ : 0 ≤ β := div_nonneg (by linarith) hy.le
  have hβ₁ : β ≤ 1 := (div_le_one hy).mpr (by linarith)
  let A := oblique ξ₀ η₀
  let B := oblique (ξ₀ + x) η₀
  let C := oblique (ξ₀ + x) (η₀ + y)
  let D := oblique ξ₀ (η₀ + y)
  let w : Fin 4 → ℝ := ![(1 - α) * (1 - β), α * (1 - β), α * β, (1 - α) * β]
  have hpt : oblique ξ η = ∑ i : Fin 4, w i • (![A, B, C, D] : Fin 4 → Plane) i := by
    rw [Fin.sum_univ_four]
    change oblique ξ η =
      ((1 - α) * (1 - β)) • A + (α * (1 - β)) • B + (α * β) • C + ((1 - α) * β) • D
    have hαx : α * x = ξ - ξ₀ := div_mul_cancel₀ _ hx.ne'
    have hβy : β * y = η - η₀ := div_mul_cancel₀ _ hy.ne'
    dsimp only [A, B, C, D]
    simp only [← oblique_smul, ← oblique_add]
    congr 1
    · linear_combination -1 * hαx
    · linear_combination -1 * hβy
  rw [hpt, parallelogram60_def]
  refine (convex_convexHull ℝ {A, B, C, D}).sum_mem (fun i _ ↦ ?_) ?_
    (fun i _ ↦ subset_convexHull ℝ {A, B, C, D} (by fin_cases i <;> simp [A, B, C, D]))
  · fin_cases i <;> dsimp [w] <;>
      exact mul_nonneg (by linarith) (by linarith)
  · rw [Fin.sum_univ_four]; dsimp [w]; ring

/-- Exact planar Lebesgue area of `parallelogram60 ξ₀ η₀ x y` ($x, y > 0$):
$\mathrm{volume.real} = \frac{\sqrt{3}}{2} x y$. -/
theorem measureReal_parallelogram60 (ξ₀ η₀ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    volume.real (parallelogram60 ξ₀ η₀ x y) = Real.sqrt 3 / 2 * (x * y) := by
  classical
  have hdet₁ : (ξ₀ + x - ξ₀) * (η₀ + y - η₀) - (η₀ - η₀) * (ξ₀ + x - ξ₀) ≠ 0 := by nlinarith
  have hdet₂ : (ξ₀ + x - ξ₀) * (η₀ + y - η₀) - (η₀ + y - η₀) * (ξ₀ - ξ₀) ≠ 0 := by nlinarith
  let t₁ := obliqueTriangle ξ₀ η₀ (ξ₀ + x) η₀ (ξ₀ + x) (η₀ + y) hdet₁
  let t₂ := obliqueTriangle ξ₀ η₀ (ξ₀ + x) (η₀ + y) ξ₀ (η₀ + y) hdet₂
  have hdisj : Disjoint (interior t₁.closedInterior) (interior t₂.closedInterior) := by
    refine Affine.Triangle.disjoint_interior_of_affineMap_le_of_le t₁ t₂
      (obliqueForm (-y) x) (-y * ξ₀ + x * η₀) (fun r ↦ ?_) ⟨1, ?_⟩ (fun r ↦ ?_)
    · fin_cases r <;> simp [t₁] <;> nlinarith
    · simp [t₁]; nlinarith
    · fin_cases r <;> simp [t₂] <;> nlinarith
  have hne : t₁ ≠ t₂ := fun heq ↦ by
    have hd := hdisj
    rw [heq, disjoint_self, ← t₂.convexHull_eq_closedInterior] at hd
    exact t₂.nonempty_interior_convexHull.ne_empty hd
  have hcov : (⋃ t ∈ ({t₁, t₂} : Finset (Affine.Triangle ℝ Plane)), t.closedInterior) =
      parallelogram60 ξ₀ η₀ x y := by
    rw [Finset.set_biUnion_insert, Finset.set_biUnion_singleton,
      closedInterior_obliqueTriangle_eq, closedInterior_obliqueTriangle_eq, parallelogram60_def]
    refine (convexHull_four_eq_union zero_le_one zero_le_one one_pos one_pos rfl ?_).symm
    simp only [← oblique_smul, ← oblique_add]
    congr 1; ring
  have hD : IsTriangleDissection (parallelogram60 ξ₀ η₀ x y) {t₁, t₂} := by
    refine ⟨fun u hu v hv huv ↦ ?_, hcov⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu' <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hv'
    · exact (huv rfl).elim
    · rw [Finset.mem_singleton.mp hv']; exact hdisj
    · rw [Finset.mem_singleton.mp hu']; exact hdisj.symm
    · exact (huv ((Finset.mem_singleton.mp hu').trans (Finset.mem_singleton.mp hv').symm)).elim
  rw [← hD.sum_volume_eq_measureReal, Finset.sum_pair hne,
    volume_obliqueTriangle, volume_obliqueTriangle]
  have hxy : 0 < x * y := mul_pos hx hy
  have h1 : (ξ₀ + x - ξ₀) * (η₀ + y - η₀) - (η₀ - η₀) * (ξ₀ + x - ξ₀) = x * y := by ring
  have h2 : (ξ₀ + x - ξ₀) * (η₀ + y - η₀) - (η₀ + y - η₀) * (ξ₀ - ξ₀) = x * y := by ring
  rw [h1, h2, abs_of_pos hxy]
  ring

/-- An **ideal trapezoid** $ABCD$ in `Plane` (`\label{sec:trapezoids}`, `main.tex:114`) with
shorter parallel side $|CD| = x$, lateral sides $|AD| = |BC| = y$, longer parallel side
$|AB| = x + y$, and base angles $\angle DAB = \angle ABC = \pi/3$, anchored at `oblique ξ₀ η₀`. -/
noncomputable def idealTrapezoid (ξ₀ η₀ x y : ℝ) : Set Plane :=
  convexHull ℝ
    ({oblique ξ₀ η₀, oblique (ξ₀ + x + y) η₀, oblique (ξ₀ + x) (η₀ + y), oblique ξ₀ (η₀ + y)} :
      Set Plane)

theorem idealTrapezoid_def (ξ₀ η₀ x y : ℝ) :
    idealTrapezoid ξ₀ η₀ x y =
      convexHull ℝ
        ({oblique ξ₀ η₀, oblique (ξ₀ + x + y) η₀, oblique (ξ₀ + x) (η₀ + y),
          oblique ξ₀ (η₀ + y)} : Set Plane) := by rfl

theorem convex_idealTrapezoid (ξ₀ η₀ x y : ℝ) : Convex ℝ (idealTrapezoid ξ₀ η₀ x y) :=
  convex_convexHull ℝ _

theorem isCompact_idealTrapezoid (ξ₀ η₀ x y : ℝ) : IsCompact (idealTrapezoid ξ₀ η₀ x y) := by
  rw [idealTrapezoid_def]
  exact ((Set.finite_singleton _).insert _ |>.insert _ |>.insert _).isCompact_convexHull (𝕜 := ℝ)

theorem isClosed_idealTrapezoid (ξ₀ η₀ x y : ℝ) : IsClosed (idealTrapezoid ξ₀ η₀ x y) :=
  (isCompact_idealTrapezoid ξ₀ η₀ x y).isClosed

theorem isBounded_idealTrapezoid (ξ₀ η₀ x y : ℝ) :
    Bornology.IsBounded (idealTrapezoid ξ₀ η₀ x y) :=
  (isCompact_idealTrapezoid ξ₀ η₀ x y).isBounded

/-- Euclidean geometry of the four vertices $A, B, C, D$ of `idealTrapezoid ξ₀ η₀ x y` ($x, y > 0$):
$|CD| = x$, $|AD| = |BC| = y$, $|AB| = x + y$, and base angles $\angle DAB = \angle ABC = \pi/3$.
This also records the Section 2.2 notation clarification (`main.tex:114` vs `main.tex:117, 208`):
since $|AB| = |CD| + |AD| = x + y$, $x = |CD|$ is the shorter parallel side and
$y = |AD| = |BC| = |AB| - |CD|$ is the lateral side. -/
theorem idealTrapezoid_longer_parallel_side_eq_add (ξ₀ η₀ : ℝ) {x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) :
    let A := oblique ξ₀ η₀
    let B := oblique (ξ₀ + x + y) η₀
    let C := oblique (ξ₀ + x) (η₀ + y)
    let D := oblique ξ₀ (η₀ + y)
    dist C D = x ∧ dist A D = y ∧ dist B C = y ∧ dist A B = x + y ∧
      ∠ D A B = Real.pi / 3 ∧ ∠ A B C = Real.pi / 3 := by
  intro A B C D
  have hCD : dist C D = x := dist_oblique_eq_of_sq hx.le (by ring)
  have hAD : dist A D = y := dist_oblique_eq_of_sq hy.le (by ring)
  have hBC : dist B C = y := dist_oblique_eq_of_sq hy.le (by ring)
  have hAB : dist A B = x + y := dist_oblique_eq_of_sq (by positivity) (by ring)
  have hDB : dist D B = Real.sqrt ((x + y) ^ 2 - (x + y) * y + y ^ 2) := by
    refine dist_oblique_eq_of_sq (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  have hAC : dist A C = Real.sqrt (x ^ 2 + x * y + y ^ 2) := by
    refine dist_oblique_eq_of_sq (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (by positivity)]
    ring
  refine ⟨hCD, hAD, hBC, hAB, ?_, ?_⟩
  · refine angle_eq_of_dist_sq (by rw [dist_comm, hAD]) (by rw [dist_comm, hAB]) hDB hy
      (by positivity) (by positivity) (by linarith [Real.pi_pos]) ?_
    rw [Real.cos_pi_div_three, Real.sq_sqrt (by nlinarith)]
    ring
  · refine angle_eq_of_dist_sq hAB (by rw [dist_comm, hBC]) hAC (by positivity) hy
      (by positivity) (by linarith [Real.pi_pos]) ?_
    rw [Real.cos_pi_div_three, Real.sq_sqrt (by positivity)]
    ring

/-- For any positive integers $a, b$, $a^2 + b^2 > ab$, confirming that in Lemma 1
(`x = a^2 + b^2`, `y = ab`, `main.tex:117`), $x > y$, so $y = ab$ denotes the lateral side
$|AD| = |BC|$ (as stated in the proof of Proposition 3 on `main.tex:208`, `y = |AD| = kab`) rather
than the longer parallel side $|AB| = x + y = c^2$. -/
theorem tileSetup_a_sq_add_b_sq_gt_ab (R : TileSetup) :
    R.a * R.b < R.a ^ 2 + R.b ^ 2 := by
  nlinarith [R.ha, R.hb]

/-- Any point `oblique ξ η` with `η₀ ≤ η ≤ η₀ + y`, `ξ₀ ≤ ξ`, and `ξ + (η - η₀) ≤ ξ₀ + x + y`
($x, y > 0$) belongs to `idealTrapezoid ξ₀ η₀ x y`. -/
theorem oblique_mem_idealTrapezoid {ξ₀ η₀ x y ξ η : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hη₀ : η₀ ≤ η) (hη₁ : η ≤ η₀ + y) (hξ₀ : ξ₀ ≤ ξ)
    (hξ₁ : ξ + (η - η₀) ≤ ξ₀ + x + y) :
    oblique ξ η ∈ idealTrapezoid ξ₀ η₀ x y := by
  let β := (η - η₀) / y
  have hβ₀ : 0 ≤ β := div_nonneg (by linarith) hy.le
  have hβ₁ : β ≤ 1 := (div_le_one hy).mpr (by linarith)
  have hβy : β * y = η - η₀ := div_mul_cancel₀ _ hy.ne'
  let L := x + (1 - β) * y
  have hL_eq : L = x + y - (η - η₀) := by dsimp [L]; linarith
  have hL_pos : 0 < L := by rw [hL_eq]; linarith
  let α := (ξ - ξ₀) / L
  have hα₀ : 0 ≤ α := div_nonneg (by linarith) hL_pos.le
  have hα₁ : α ≤ 1 := (div_le_one hL_pos).mpr (by rw [hL_eq]; linarith)
  have hαL : α * L = ξ - ξ₀ := div_mul_cancel₀ _ hL_pos.ne'
  let A := oblique ξ₀ η₀
  let B := oblique (ξ₀ + x + y) η₀
  let C := oblique (ξ₀ + x) (η₀ + y)
  let D := oblique ξ₀ (η₀ + y)
  let w : Fin 4 → ℝ := ![(1 - α) * (1 - β), α * (1 - β), α * β, (1 - α) * β]
  have hpt : oblique ξ η = ∑ i : Fin 4, w i • (![A, B, C, D] : Fin 4 → Plane) i := by
    rw [Fin.sum_univ_four]
    change oblique ξ η =
      ((1 - α) * (1 - β)) • A + (α * (1 - β)) • B + (α * β) • C + ((1 - α) * β) • D
    have hαx : α * (x + (1 - β) * y) = ξ - ξ₀ := hαL
    dsimp only [A, B, C, D]
    simp only [← oblique_smul, ← oblique_add]
    congr 1
    · linear_combination -1 * hαx
    · linear_combination -1 * hβy
  rw [hpt, idealTrapezoid_def]
  refine (convex_convexHull ℝ {A, B, C, D}).sum_mem (fun i _ ↦ ?_) ?_
    (fun i _ ↦ subset_convexHull ℝ {A, B, C, D} (by fin_cases i <;> simp [A, B, C, D]))
  · fin_cases i <;> dsimp [w] <;>
      exact mul_nonneg (by linarith) (by linarith)
  · rw [Fin.sum_univ_four]; dsimp [w]; ring

/-- Exact planar Lebesgue area of `idealTrapezoid ξ₀ η₀ x y` ($x, y > 0$):
$\mathrm{volume.real} = \frac{\sqrt{3}}{4} (2 x y + y^2)$. -/
theorem measureReal_idealTrapezoid (ξ₀ η₀ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    volume.real (idealTrapezoid ξ₀ η₀ x y) = Real.sqrt 3 / 4 * (2 * x * y + y ^ 2) := by
  classical
  have hdet₁ : (ξ₀ + x + y - ξ₀) * (η₀ + y - η₀) - (η₀ - η₀) * (ξ₀ + x - ξ₀) ≠ 0 := by nlinarith
  have hdet₂ : (ξ₀ + x - ξ₀) * (η₀ + y - η₀) - (η₀ + y - η₀) * (ξ₀ - ξ₀) ≠ 0 := by nlinarith
  let t₁ := obliqueTriangle ξ₀ η₀ (ξ₀ + x + y) η₀ (ξ₀ + x) (η₀ + y) hdet₁
  let t₂ := obliqueTriangle ξ₀ η₀ (ξ₀ + x) (η₀ + y) ξ₀ (η₀ + y) hdet₂
  have hdisj : Disjoint (interior t₁.closedInterior) (interior t₂.closedInterior) := by
    refine Affine.Triangle.disjoint_interior_of_affineMap_le_of_le t₁ t₂
      (obliqueForm (-y) x) (-y * ξ₀ + x * η₀) (fun r ↦ ?_) ⟨1, ?_⟩ (fun r ↦ ?_)
    · fin_cases r <;> simp [t₁] <;> nlinarith
    · simp [t₁]; nlinarith
    · fin_cases r <;> simp [t₂] <;> nlinarith
  have hne : t₁ ≠ t₂ := fun heq ↦ by
    have hd := hdisj
    rw [heq, disjoint_self, ← t₂.convexHull_eq_closedInterior] at hd
    exact t₂.nonempty_interior_convexHull.ne_empty hd
  have hcov : (⋃ t ∈ ({t₁, t₂} : Finset (Affine.Triangle ℝ Plane)), t.closedInterior) =
      idealTrapezoid ξ₀ η₀ x y := by
    rw [Finset.set_biUnion_insert, Finset.set_biUnion_singleton,
      closedInterior_obliqueTriangle_eq, closedInterior_obliqueTriangle_eq, idealTrapezoid_def]
    refine (convexHull_four_eq_union (α := x) (β := x + y) (γ := x) (δ := x + y)
      hx.le (by positivity) hx (by positivity) rfl ?_).symm
    simp only [← oblique_smul, ← oblique_add]
    congr 1; ring
  have hD : IsTriangleDissection (idealTrapezoid ξ₀ η₀ x y) {t₁, t₂} := by
    refine ⟨fun u hu v hv huv ↦ ?_, hcov⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu' <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hv'
    · exact (huv rfl).elim
    · rw [Finset.mem_singleton.mp hv']; exact hdisj
    · rw [Finset.mem_singleton.mp hu']; exact hdisj.symm
    · exact (huv ((Finset.mem_singleton.mp hu').trans (Finset.mem_singleton.mp hv').symm)).elim
  rw [← hD.sum_volume_eq_measureReal, Finset.sum_pair hne,
    volume_obliqueTriangle, volume_obliqueTriangle]
  have h1 : (ξ₀ + x + y - ξ₀) * (η₀ + y - η₀) - (η₀ - η₀) * (ξ₀ + x - ξ₀) = (x + y) * y := by
    ring
  have h2 : (ξ₀ + x - ξ₀) * (η₀ + y - η₀) - (η₀ + y - η₀) * (ξ₀ - ξ₀) = x * y := by ring
  rw [h1, h2, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  ring

/-! ### Section 3: Lemma 1 — Basic Ideal Trapezoid Tiling -/

/-- **Lemma 1 (`\label{lem:trapezoid-1}`, `main.tex:116–118`)**:
Let $ABCD$ be an ideal trapezoid with $x = a^2 + b^2$ and $y = ab$. Then $ABCD$ can be tiled by
$(a, b, c)$ into $a^2 + b^2 + c^2 = 2a^2 + 2b^2 + ab$ congruent copies of $(a, b, c)$. -/
theorem tilesInto_idealTrapezoid_basic (R : TileSetup) (ξ₀ η₀ : ℝ) :
    TilesInto (idealTrapezoid ξ₀ η₀ ((R.a : ℝ) ^ 2 + (R.b : ℝ) ^ 2) ((R.a : ℝ) * (R.b : ℝ)))
      (2 * R.a ^ 2 + 2 * R.b ^ 2 + R.a * R.b) R.a R.b R.c := by
  have ha := R.a_pos_real; have hb := R.b_pos_real; have hc := R.c_pos_real
  have hlaw := R.law_of_cosines_real
  have hx : (0 : ℝ) < (R.a : ℝ) ^ 2 + (R.b : ℝ) ^ 2 := by positivity
  have hy : (0 : ℝ) < (R.a : ℝ) * (R.b : ℝ) := by positivity
  let x := (R.a : ℝ) ^ 2 + (R.b : ℝ) ^ 2
  let y := (R.a : ℝ) * (R.b : ℝ)
  have hdet₁ :
      (ξ₀ + (R.a : ℝ) ^ 2 - ξ₀) * (η₀ + y - η₀) -
        (η₀ + y - η₀) * (ξ₀ - ξ₀) ≠ 0 := by
    have : (ξ₀ + (R.a : ℝ) ^ 2 - ξ₀) * (η₀ + y - η₀) -
        (η₀ + y - η₀) * (ξ₀ - ξ₀) = (R.a : ℝ) ^ 2 * y := by ring
    rw [this]; positivity
  have hdet₂ :
      (ξ₀ - (ξ₀ + (R.c : ℝ) ^ 2)) * (η₀ + y - η₀) -
        (η₀ - η₀) * (ξ₀ + (R.a : ℝ) ^ 2 - (ξ₀ + (R.c : ℝ) ^ 2)) ≠ 0 := by
    have : (ξ₀ - (ξ₀ + (R.c : ℝ) ^ 2)) * (η₀ + y - η₀) -
        (η₀ - η₀) * (ξ₀ + (R.a : ℝ) ^ 2 - (ξ₀ + (R.c : ℝ) ^ 2)) = -((R.c : ℝ) ^ 2 * y) := by
      ring
    rw [this]; exact neg_ne_zero.mpr (by positivity)
  have hdet₃ :
      (ξ₀ + (R.c : ℝ) ^ 2 - (ξ₀ + (R.a : ℝ) ^ 2)) * (η₀ + y - (η₀ + y)) -
        (η₀ - (η₀ + y)) * (ξ₀ + x - (ξ₀ + (R.a : ℝ) ^ 2)) ≠ 0 := by
    have : (ξ₀ + (R.c : ℝ) ^ 2 - (ξ₀ + (R.a : ℝ) ^ 2)) * (η₀ + y - (η₀ + y)) -
        (η₀ - (η₀ + y)) * (ξ₀ + x - (ξ₀ + (R.a : ℝ) ^ 2)) = (R.b : ℝ) ^ 2 * y := by
      dsimp [x]; ring
    rw [this]; positivity
  let t₁ := obliqueTriangle ξ₀ η₀ (ξ₀ + (R.a : ℝ) ^ 2) (η₀ + y) ξ₀ (η₀ + y) hdet₁
  let t₂ := obliqueTriangle (ξ₀ + (R.c : ℝ) ^ 2) η₀ ξ₀ η₀ (ξ₀ + (R.a : ℝ) ^ 2) (η₀ + y) hdet₂
  let t₃ := obliqueTriangle (ξ₀ + (R.a : ℝ) ^ 2) (η₀ + y) (ξ₀ + (R.c : ℝ) ^ 2) η₀
    (ξ₀ + x) (η₀ + y) hdet₃
  have ht₁_side : HasSideLengths t₁ (R.a * R.a) (R.a * R.b) (R.a * R.c) := by
    refine HasSideLengths.of_id ?_ ?_ ?_ <;>
      simp only [t₁, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity) (by ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [y]; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [y]; rw [mul_pow, hlaw]; ring)
  have ht₂_side : HasSideLengths t₂ (R.c * R.a) (R.c * R.b) (R.c * R.c) := by
    refine HasSideLengths.of_id ?_ ?_ ?_ <;>
      simp only [t₂, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [y]; rw [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [y]; rw [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by ring)
  have ht₃_side : HasSideLengths t₃ (R.b * R.a) (R.b * R.b) (R.b * R.c) := by
    refine HasSideLengths.of_id ?_ ?_ ?_ <;>
      simp only [t₃, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [x, y]; rw [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [x]; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [y]; rw [mul_pow, hlaw]; ring)
  have htile₁ := tilesInto_scaled_triangle t₁ R.ha ht₁_side
  have htile₂ := tilesInto_scaled_triangle t₂ R.hc ht₂_side
  have htile₃ := tilesInto_scaled_triangle t₃ R.hb ht₃_side
  have hN_eq : R.a ^ 2 + R.c ^ 2 + R.b ^ 2 = 2 * R.a ^ 2 + 2 * R.b ^ 2 + R.a * R.b := by
    have := R.law_of_cosines; omega
  have ha2 : (0 : ℝ) < (R.a : ℝ) ^ 2 := by positivity
  have hb2 : (0 : ℝ) < (R.b : ℝ) ^ 2 := by positivity
  have hc2 : (0 : ℝ) < (R.c : ℝ) ^ 2 := by positivity
  have hb3 : (0 : ℝ) < (R.b : ℝ) ^ 3 := by positivity
  have ha2b : (0 : ℝ) < (R.a : ℝ) ^ 2 * R.b := by positivity
  have hab2 : (0 : ℝ) < (R.a : ℝ) * (R.b : ℝ) ^ 2 := by positivity
  have hbc2 : (0 : ℝ) < (R.b : ℝ) * (R.c : ℝ) ^ 2 := by positivity
  have hac2 : (0 : ℝ) < (R.a : ℝ) * (R.c : ℝ) ^ 2 := by positivity
  have h_eb : (R.a : ℝ) * (R.c : ℝ) ^ 2 =
      (R.a : ℝ) ^ 3 + (R.a : ℝ) * (R.b : ℝ) ^ 2 + (R.a : ℝ) ^ 2 * R.b := by
    linear_combination (R.a : ℝ) * hlaw
  rw [← hN_eq]
  refine tilesInto_of_ternary_partition
    (convex_idealTrapezoid ξ₀ η₀ x y) (isClosed_idealTrapezoid ξ₀ η₀ x y)
    (isBounded_idealTrapezoid ξ₀ η₀ x y)
    (fun s hs ↦ hs.volume_eq_of_two_pi_div_three ha hb hlaw)
    (by have := R.ha; positivity) ?_ ?_ ?_ ?_ ?_ ?_ htile₁ htile₂ htile₃ ?_
  · rw [← t₁.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_idealTrapezoid ξ₀ η₀ x y)
    rintro _ ⟨r, rfl⟩; fin_cases r <;>
      simp only [t₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, obliqueTriangle_points_zero,
        obliqueTriangle_points_one, obliqueTriangle_points_two] <;>
      refine oblique_mem_idealTrapezoid hx hy ?_ ?_ ?_ ?_ <;> linarith
  · rw [← t₂.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_idealTrapezoid ξ₀ η₀ x y)
    rintro _ ⟨r, rfl⟩; fin_cases r <;>
      simp only [t₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, obliqueTriangle_points_zero,
        obliqueTriangle_points_one, obliqueTriangle_points_two] <;>
      refine oblique_mem_idealTrapezoid hx hy ?_ ?_ ?_ ?_ <;> linarith
  · rw [← t₃.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_idealTrapezoid ξ₀ η₀ x y)
    rintro _ ⟨r, rfl⟩; fin_cases r <;>
      simp only [t₃, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, obliqueTriangle_points_zero,
        obliqueTriangle_points_one, obliqueTriangle_points_two] <;>
      refine oblique_mem_idealTrapezoid hx hy ?_ ?_ ?_ ?_ <;> linarith
  · refine Affine.Triangle.disjoint_interior_of_affineMap_le_of_le t₁ t₂
      (obliqueForm R.b (-R.a)) (R.b * ξ₀ - R.a * η₀) (fun r ↦ ?_) ⟨2, ?_⟩ (fun r ↦ ?_)
    · fin_cases r <;> simp [t₁, y] <;> linarith
    · simp [t₁, y]; linarith
    · fin_cases r <;> simp [t₂, y] <;> linarith
  · refine Affine.Triangle.disjoint_interior_of_affineMap_le_of_le t₁ t₃
      (obliqueForm R.b (-R.a)) (R.b * ξ₀ - R.a * η₀) (fun r ↦ ?_) ⟨2, ?_⟩ (fun r ↦ ?_)
    · fin_cases r <;> simp [t₁, y] <;> linarith
    · simp [t₁, y]; linarith
    · fin_cases r <;> simp [t₃, x, y] <;> linarith
  · refine Affine.Triangle.disjoint_interior_of_affineMap_le_of_le t₂ t₃
      (obliqueForm R.a (R.a + R.b)) (R.a * (ξ₀ + R.c ^ 2) + (R.a + R.b) * η₀)
      (fun r ↦ ?_) ⟨1, ?_⟩ (fun r ↦ ?_)
    · fin_cases r <;> simp [t₂, y] <;> linarith
    · simp [t₂]; linarith
    · fin_cases r <;> simp [t₃, x, y] <;> linarith
  · rw [measureReal_idealTrapezoid ξ₀ η₀ hx hy]
    push_cast
    rw [hlaw]; ring

/-! ### Section 4: Proposition 2 — Frobenius Number of 2 Elements -/

/-- **Proposition 2 (`\label{prop:frobenius-2}`, `main.tex:175–178`)**:
If $\gcd(a, b) = 1$ ($a, b > 0$) and $x > ab - a - b$, then $x \in a\mathbb{N}_0 + b\mathbb{N}_0$;
that is, $x = u a + v b$ for some nonnegative integers $u, v \in \mathbb{N}$. -/
theorem exists_nat_comb_of_frobenius {a b x : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (hx : (a : ℤ) * b - a - b < (x : ℤ)) :
    ∃ u v : ℕ, x = u * a + v * b := by
  have ha_z : (0 : ℤ) < a := Nat.cast_pos.mpr ha
  have hb_z : (0 : ℤ) < b := Nat.cast_pos.mpr hb
  have hbez : ((Nat.gcd a b : ℕ) : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b :=
    Nat.gcd_eq_gcd_ab a b
  rw [hcop, Nat.cast_one] at hbez
  let u₀ : ℤ := ((x : ℤ) * Nat.gcdA a b) % (b : ℤ)
  have hu₀_nn : 0 ≤ u₀ := Int.emod_nonneg _ hb_z.ne'
  have hu₀_lt : u₀ < b := Int.emod_lt_of_pos _ hb_z
  have hu₀_div : u₀ + (b : ℤ) * (((x : ℤ) * Nat.gcdA a b) / (b : ℤ)) = (x : ℤ) * Nat.gcdA a b :=
    Int.emod_add_mul_ediv _ _
  have hdvd : (b : ℤ) ∣ (x : ℤ) - u₀ * (a : ℤ) :=
    ⟨(x : ℤ) * Nat.gcdB a b + (a : ℤ) * (((x : ℤ) * Nat.gcdA a b) / (b : ℤ)), by
      linear_combination (x : ℤ) * hbez - (a : ℤ) * hu₀_div⟩
  obtain ⟨v₀, hv₀⟩ := hdvd
  have hv₀_ge : -1 < v₀ := by
    by_contra hle
    push Not at hle
    have h1 : (x : ℤ) - u₀ * a ≤ -(b : ℤ) := by nlinarith
    have h2 : u₀ ≤ (b : ℤ) - 1 := by omega
    have h3 : u₀ * (a : ℤ) ≤ ((b : ℤ) - 1) * a := mul_le_mul_of_nonneg_right h2 ha_z.le
    linarith
  have hv₀_nn : 0 ≤ v₀ := by omega
  refine ⟨u₀.toNat, v₀.toNat, ?_⟩
  have h_eq : (x : ℤ) = (u₀.toNat : ℤ) * a + (v₀.toNat : ℤ) * b := by
    rw [Int.toNat_of_nonneg hu₀_nn, Int.toNat_of_nonneg hv₀_nn]
    linarith
  exact_mod_cast h_eq

/-! ### Section 5: Lemma 2 — Parallelogram Tilings -/

private lemma measureReal_eq_of_tilesInto {S : Set Plane} {N : ℕ} {a b c : ℝ}
    (hvol_tile : ∀ t : Affine.Triangle ℝ Plane,
      HasSideLengths t a b c → t.volume = Real.sqrt 3 / 4 * (a * b))
    (h : TilesInto S N a b c) :
    volume.real S = (N : ℝ) * (Real.sqrt 3 / 4 * (a * b)) := by
  rcases tilesInto_iff.mp h with ⟨D, hD, hcard, hside⟩
  rw [← hD.sum_volume_eq_measureReal,
    Finset.sum_congr rfl (fun t ht ↦ hvol_tile t (hside t ht)),
    Finset.sum_const, hcard, nsmul_eq_mul]

/-- A $(2\pi/3, \pi/3)$-parallelogram can be glued horizontally: if `parallelogram60 ξ₀ η₀ x₁ y`
and `parallelogram60 (ξ₀ + x₁) η₀ x₂ y` tile into `N₁` and `N₂` copies of `(a, b, c)`, then
`parallelogram60 ξ₀ η₀ (x₁ + x₂) y` tiles into `N₁ + N₂` copies of `(a, b, c)`. -/
theorem tilesInto_parallelogram60_add_left {ξ₀ η₀ x₁ x₂ y a b c : ℝ} {N₁ N₂ : ℕ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hy : 0 < y)
    (hvol_tile : ∀ t : Affine.Triangle ℝ Plane,
      HasSideLengths t a b c → t.volume = Real.sqrt 3 / 4 * (a * b))
    (hN_pos : 0 < N₁ + N₂)
    (h₁ : TilesInto (parallelogram60 ξ₀ η₀ x₁ y) N₁ a b c)
    (h₂ : TilesInto (parallelogram60 (ξ₀ + x₁) η₀ x₂ y) N₂ a b c) :
    TilesInto (parallelogram60 ξ₀ η₀ (x₁ + x₂) y) (N₁ + N₂) a b c := by
  have hx12 : 0 < x₁ + x₂ := add_pos hx₁ hx₂
  have hvol₁ := measureReal_eq_of_tilesInto hvol_tile h₁
  have hvol₂ := measureReal_eq_of_tilesInto hvol_tile h₂
  refine tilesInto_of_binary_partition
    (convex_parallelogram60 ξ₀ η₀ (x₁ + x₂) y) (isClosed_parallelogram60 ξ₀ η₀ (x₁ + x₂) y)
    (isBounded_parallelogram60 ξ₀ η₀ (x₁ + x₂) y) hvol_tile hN_pos ?_ ?_ ?_ h₁ h₂ ?_
  · refine convexHull_min ?_ (convex_parallelogram60 ξ₀ η₀ (x₁ + x₂) y)
    rintro _ (rfl | rfl | rfl | rfl) <;>
      refine oblique_mem_parallelogram60 hx12 hy ?_ ?_ ?_ ?_ <;> linarith
  · refine convexHull_min ?_ (convex_parallelogram60 ξ₀ η₀ (x₁ + x₂) y)
    rintro _ (rfl | rfl | rfl | rfl) <;>
      refine oblique_mem_parallelogram60 hx12 hy ?_ ?_ ?_ ?_ <;> linarith
  · refine disjoint_interior_convexHull_of_affineMap_le_of_le (obliqueForm 1 0) (ξ₀ + x₁)
      ?_ ⟨oblique ξ₀ η₀, by simp, by simp; linarith⟩ ?_
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp <;> linarith
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp <;> linarith
  · rw [measureReal_parallelogram60 ξ₀ η₀ hx12 hy, Nat.cast_add, add_mul (N₁ : ℝ) (N₂ : ℝ),
      ← hvol₁, ← hvol₂, measureReal_parallelogram60 ξ₀ η₀ hx₁ hy,
      measureReal_parallelogram60 (ξ₀ + x₁) η₀ hx₂ hy]
    ring

/-- A $(2\pi/3, \pi/3)$-parallelogram can be glued vertically: if `parallelogram60 ξ₀ η₀ x y₁`
and `parallelogram60 ξ₀ (η₀ + y₁) x y₂` tile into `N₁` and `N₂` copies of `(a, b, c)`, then
`parallelogram60 ξ₀ η₀ x (y₁ + y₂)` tiles into `N₁ + N₂` copies of `(a, b, c)`. -/
theorem tilesInto_parallelogram60_add_right {ξ₀ η₀ x y₁ y₂ a b c : ℝ} {N₁ N₂ : ℕ}
    (hx : 0 < x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hvol_tile : ∀ t : Affine.Triangle ℝ Plane,
      HasSideLengths t a b c → t.volume = Real.sqrt 3 / 4 * (a * b))
    (hN_pos : 0 < N₁ + N₂)
    (h₁ : TilesInto (parallelogram60 ξ₀ η₀ x y₁) N₁ a b c)
    (h₂ : TilesInto (parallelogram60 ξ₀ (η₀ + y₁) x y₂) N₂ a b c) :
    TilesInto (parallelogram60 ξ₀ η₀ x (y₁ + y₂)) (N₁ + N₂) a b c := by
  have hy12 : 0 < y₁ + y₂ := add_pos hy₁ hy₂
  have hvol₁ := measureReal_eq_of_tilesInto hvol_tile h₁
  have hvol₂ := measureReal_eq_of_tilesInto hvol_tile h₂
  refine tilesInto_of_binary_partition
    (convex_parallelogram60 ξ₀ η₀ x (y₁ + y₂)) (isClosed_parallelogram60 ξ₀ η₀ x (y₁ + y₂))
    (isBounded_parallelogram60 ξ₀ η₀ x (y₁ + y₂)) hvol_tile hN_pos ?_ ?_ ?_ h₁ h₂ ?_
  · refine convexHull_min ?_ (convex_parallelogram60 ξ₀ η₀ x (y₁ + y₂))
    rintro _ (rfl | rfl | rfl | rfl) <;>
      refine oblique_mem_parallelogram60 hx hy12 ?_ ?_ ?_ ?_ <;> linarith
  · refine convexHull_min ?_ (convex_parallelogram60 ξ₀ η₀ x (y₁ + y₂))
    rintro _ (rfl | rfl | rfl | rfl) <;>
      refine oblique_mem_parallelogram60 hx hy12 ?_ ?_ ?_ ?_ <;> linarith
  · refine disjoint_interior_convexHull_of_affineMap_le_of_le (obliqueForm 0 1) (η₀ + y₁)
      ?_ ⟨oblique ξ₀ η₀, by simp, by simp; linarith⟩ ?_
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp <;> linarith
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp <;> linarith
  · rw [measureReal_parallelogram60 ξ₀ η₀ hx hy12, Nat.cast_add, add_mul (N₁ : ℝ) (N₂ : ℝ),
      ← hvol₁, ← hvol₂, measureReal_parallelogram60 ξ₀ η₀ hx hy₁,
      measureReal_parallelogram60 ξ₀ (η₀ + y₁) hx hy₂]
    ring

/-- The fundamental $(a, b)$-parallelogram `parallelogram60 ξ₀ η₀ a b` tiles into $2$ copies of
$(a, b, c)$ along its diagonal of length $c$. -/
theorem tilesInto_parallelogram60_unit {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlaw : c ^ 2 = a ^ 2 + b ^ 2 + a * b) (ξ₀ η₀ : ℝ) :
    TilesInto (parallelogram60 ξ₀ η₀ a b) 2 a b c := by
  have hdet₁ :
      (ξ₀ - (ξ₀ + a)) * (η₀ - (η₀ + b)) - (η₀ - (η₀ + b)) * (ξ₀ + a - (ξ₀ + a)) ≠ 0 := by
    have : (ξ₀ - (ξ₀ + a)) * (η₀ - (η₀ + b)) - (η₀ - (η₀ + b)) * (ξ₀ + a - (ξ₀ + a)) = a * b := by
      ring
    rw [this]; positivity
  have hdet₂ : (ξ₀ + a - ξ₀) * (η₀ + b - η₀) - (η₀ + b - η₀) * (ξ₀ - ξ₀) ≠ 0 := by
    have : (ξ₀ + a - ξ₀) * (η₀ + b - η₀) - (η₀ + b - η₀) * (ξ₀ - ξ₀) = a * b := by ring
    rw [this]; positivity
  let t₁ := obliqueTriangle (ξ₀ + a) (η₀ + b) ξ₀ η₀ (ξ₀ + a) η₀ hdet₁
  let t₂ := obliqueTriangle ξ₀ η₀ (ξ₀ + a) (η₀ + b) ξ₀ (η₀ + b) hdet₂
  have ht₁ : HasSideLengths t₁ ((1 : ℕ) * a) ((1 : ℕ) * b) ((1 : ℕ) * c) := by
    refine HasSideLengths.of_id ?_ ?_ ?_ <;>
      simp only [t₁, Nat.cast_one, one_mul, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq ha.le (by ring)
    · exact dist_oblique_eq_of_sq hb.le (by ring)
    · exact dist_oblique_eq_of_sq hc.le (by linarith)
  have ht₂ : HasSideLengths t₂ ((1 : ℕ) * a) ((1 : ℕ) * b) ((1 : ℕ) * c) := by
    refine HasSideLengths.of_id ?_ ?_ ?_ <;>
      simp only [t₂, Nat.cast_one, one_mul, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq ha.le (by ring)
    · exact dist_oblique_eq_of_sq hb.le (by ring)
    · exact dist_oblique_eq_of_sq hc.le (by linarith)
  have htile₁ : TilesInto t₁.closedInterior 1 a b c :=
    tilesInto_scaled_triangle t₁ one_pos ht₁
  have htile₂ : TilesInto t₂.closedInterior 1 a b c :=
    tilesInto_scaled_triangle t₂ one_pos ht₂
  refine tilesInto_of_binary_partition
    (convex_parallelogram60 ξ₀ η₀ a b) (isClosed_parallelogram60 ξ₀ η₀ a b)
    (isBounded_parallelogram60 ξ₀ η₀ a b)
    (fun s hs ↦ hs.volume_eq_of_two_pi_div_three ha hb hlaw)
    (by decide) ?_ ?_ ?_ htile₁ htile₂ ?_
  · rw [← t₁.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_parallelogram60 ξ₀ η₀ a b)
    rintro _ ⟨r, rfl⟩; fin_cases r <;>
      simp only [t₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, obliqueTriangle_points_zero,
        obliqueTriangle_points_one, obliqueTriangle_points_two] <;>
      refine oblique_mem_parallelogram60 ha hb ?_ ?_ ?_ ?_ <;> linarith
  · rw [← t₂.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_parallelogram60 ξ₀ η₀ a b)
    rintro _ ⟨r, rfl⟩; fin_cases r <;>
      simp only [t₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, obliqueTriangle_points_zero,
        obliqueTriangle_points_one, obliqueTriangle_points_two] <;>
      refine oblique_mem_parallelogram60 ha hb ?_ ?_ ?_ ?_ <;> linarith
  · refine Affine.Triangle.disjoint_interior_of_affineMap_le_of_le t₁ t₂
      (obliqueForm (-b) a) (-b * ξ₀ + a * η₀) (fun r ↦ ?_) ⟨2, ?_⟩ (fun r ↦ ?_)
    · fin_cases r <;> simp [t₁] <;> nlinarith
    · simp [t₁]; nlinarith
    · fin_cases r <;> simp [t₂] <;> nlinarith
  · rw [measureReal_parallelogram60 ξ₀ η₀ ha hb]; push_cast; ring

/-- Any $(k a, l b)$-parallelogram `parallelogram60 ξ₀ η₀ (k * a) (l * b)` ($k, l \ge 1$) tiles
into $2 k l$ copies of $(a, b, c)$. -/
theorem tilesInto_parallelogram60_mul {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlaw : c ^ 2 = a ^ 2 + b ^ 2 + a * b) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (ξ₀ η₀ : ℝ) :
    TilesInto (parallelogram60 ξ₀ η₀ (k * a) (l * b)) (2 * k * l) a b c := by
  have hrow : ∀ (m : ℕ), 0 < m → ∀ ξ η : ℝ,
      TilesInto (parallelogram60 ξ η (m * a) b) (2 * m) a b c := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      intro ξ η
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · simpa only [Nat.zero_add, Nat.cast_one, one_mul, Nat.mul_one] using
          tilesInto_parallelogram60_unit ha hb hc hlaw ξ η
      · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.mul_add, Nat.mul_one]
        exact tilesInto_parallelogram60_add_left (by positivity) ha hb
          (fun s hs ↦ hs.volume_eq_of_two_pi_div_three ha hb hlaw) (by omega)
          (ih hm_pos ξ η) (tilesInto_parallelogram60_unit ha hb hc hlaw (ξ + m * a) η)
  induction l generalizing η₀ with
  | zero => omega
  | succ l ihl =>
    rcases eq_or_lt_of_le (Nat.zero_le l) with rfl | hl_pos
    · simpa only [Nat.zero_add, Nat.cast_one, one_mul, Nat.mul_one] using hrow k hk ξ₀ η₀
    · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.mul_add, Nat.mul_one]
      exact tilesInto_parallelogram60_add_right (by positivity) (by positivity) hb
        (fun s hs ↦ hs.volume_eq_of_two_pi_div_three ha hb hlaw) (by positivity)
        (ihl hl_pos η₀) (hrow k hk ξ₀ (η₀ + l * b))

/-- Symmetrically, any $(k b, l a)$-parallelogram `parallelogram60 ξ₀ η₀ (k * b) (l * a)`
($k, l \ge 1$) tiles into $2 k l$ copies of $(a, b, c)$. -/
theorem tilesInto_parallelogram60_mul_swap {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlaw : c ^ 2 = a ^ 2 + b ^ 2 + a * b) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (ξ₀ η₀ : ℝ) :
    TilesInto (parallelogram60 ξ₀ η₀ (k * b) (l * a)) (2 * k * l) a b c := by
  have hlaw' : c ^ 2 = b ^ 2 + a ^ 2 + b * a := by linarith
  have hba := tilesInto_parallelogram60_mul hb ha hc hlaw' hk hl ξ₀ η₀
  rcases tilesInto_iff.mp hba with ⟨D, hD, hcard, hside⟩
  refine tilesInto_iff.mpr ⟨D, hD, hcard, fun t ht ↦ ?_⟩
  rcases hasSideLengths_iff.mp (hside t ht) with ⟨σ, h1, h2, h3⟩
  refine hasSideLengths_iff.mpr ⟨σ * Equiv.swap 0 1, ?_, ?_, ?_⟩
  · change dist (t.points (σ 0)) (t.points (σ 2)) = a
    rw [dist_comm, h2]
  · change dist (t.points (σ 2)) (t.points (σ 1)) = b
    rw [dist_comm, h1]
  · change dist (t.points (σ 1)) (t.points (σ 0)) = c
    rw [dist_comm, h3]

/-- **Lemma 2 (`\label{lem:parallelogram-1}`, `main.tex:180–182`)**:
Let $Q$ be a parallelogram with angles $(2\pi/3, \pi/3, 2\pi/3, \pi/3)$ and side lengths $x$ and
$y$. If $y = ab$ and $x > ab - a - b$, then $Q$ can be tiled by $(a, b, c)$ into $2x$ copies of
$(a, b, c)$. -/
theorem tilesInto_parallelogram60 (R : TileSetup) {x : ℕ}
    (hx : (R.a : ℤ) * R.b - R.a - R.b < (x : ℤ)) (ξ₀ η₀ : ℝ) :
    TilesInto (parallelogram60 ξ₀ η₀ x ((R.a : ℝ) * R.b)) (2 * x) R.a R.b R.c := by
  have ha := R.a_pos_real; have hb := R.b_pos_real; have hc := R.c_pos_real
  have hlaw := R.law_of_cosines_real
  have hx_pos : 0 < x := by
    have hab : (0 : ℤ) ≤ (R.a : ℤ) * R.b - R.a - R.b := by
      have : (2 : ℤ) ≤ R.a := by exact_mod_cast R.two_le_a
      have : (2 : ℤ) ≤ R.b := by exact_mod_cast R.two_le_b
      nlinarith
    omega
  obtain ⟨u, v, huv⟩ := exists_nat_comb_of_frobenius R.ha R.hb R.coprime_ab hx
  rcases Nat.eq_zero_or_pos u with rfl | hu_pos
  · rw [zero_mul, zero_add] at huv
    have hv_pos : 0 < v := by
      by_contra hv0; rw [Nat.eq_zero_of_not_pos hv0, zero_mul] at huv; omega
    subst huv
    have h := tilesInto_parallelogram60_mul_swap ha hb hc hlaw hv_pos R.hb ξ₀ η₀
    have h_y : (R.b : ℝ) * R.a = (R.a : ℝ) * R.b := mul_comm _ _
    have h_N : 2 * v * R.b = 2 * (v * R.b) := by ring
    rwa [Nat.cast_mul, ← h_y, ← h_N]
  · rcases Nat.eq_zero_or_pos v with rfl | hv_pos
    · rw [zero_mul, add_zero] at huv
      subst huv
      have h := tilesInto_parallelogram60_mul ha hb hc hlaw hu_pos R.ha ξ₀ η₀
      have h_N : 2 * u * R.a = 2 * (u * R.a) := by ring
      rwa [Nat.cast_mul, ← h_N]
    · subst huv
      have h₁ : TilesInto (parallelogram60 ξ₀ η₀ (u * R.a) ((R.a : ℝ) * R.b))
          (2 * (u * R.a)) R.a R.b R.c := by
        have h := tilesInto_parallelogram60_mul ha hb hc hlaw hu_pos R.ha ξ₀ η₀
        have h_N : 2 * u * R.a = 2 * (u * R.a) := by ring
        rwa [← h_N]
      have h₂ : TilesInto (parallelogram60 (ξ₀ + u * R.a) η₀ (v * R.b) ((R.a : ℝ) * R.b))
          (2 * (v * R.b)) R.a R.b R.c := by
        have h := tilesInto_parallelogram60_mul_swap ha hb hc hlaw hv_pos R.hb
          (ξ₀ + u * R.a) η₀
        have h_y : (R.b : ℝ) * R.a = (R.a : ℝ) * R.b := mul_comm _ _
        have h_N : 2 * v * R.b = 2 * (v * R.b) := by ring
        rwa [← h_y, ← h_N]
      have hN_pos : 0 < 2 * (u * R.a) + 2 * (v * R.b) := by
        have := R.ha; positivity
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.mul_add]
      exact tilesInto_parallelogram60_add_left (by positivity) (by positivity) (by positivity)
        (fun s hs ↦ hs.volume_eq_of_two_pi_div_three ha hb hlaw) hN_pos h₁ h₂

/-! ### Section 6: Proposition 3 — General Ideal Trapezoid Tiling -/

/-- Horizontal decomposition of an ideal trapezoid into a $(2\pi/3, \pi/3)$-parallelogram and a
smaller ideal trapezoid: `idealTrapezoid ξ₀ η₀ (x₁ + x₂) y` splits at $\xi = \xi_0 + x_1$ into
`parallelogram60 ξ₀ η₀ x₁ y` and `idealTrapezoid (ξ₀ + x₁) η₀ x₂ y`. -/
theorem tilesInto_idealTrapezoid_add_x {ξ₀ η₀ x₁ x₂ y a b c : ℝ} {N₁ N₂ : ℕ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hy : 0 < y)
    (hvol_tile : ∀ t : Affine.Triangle ℝ Plane,
      HasSideLengths t a b c → t.volume = Real.sqrt 3 / 4 * (a * b))
    (hN_pos : 0 < N₁ + N₂)
    (h₁ : TilesInto (parallelogram60 ξ₀ η₀ x₁ y) N₁ a b c)
    (h₂ : TilesInto (idealTrapezoid (ξ₀ + x₁) η₀ x₂ y) N₂ a b c) :
    TilesInto (idealTrapezoid ξ₀ η₀ (x₁ + x₂) y) (N₁ + N₂) a b c := by
  have hx12 : 0 < x₁ + x₂ := add_pos hx₁ hx₂
  have hvol₁ := measureReal_eq_of_tilesInto hvol_tile h₁
  have hvol₂ := measureReal_eq_of_tilesInto hvol_tile h₂
  refine tilesInto_of_binary_partition
    (convex_idealTrapezoid ξ₀ η₀ (x₁ + x₂) y) (isClosed_idealTrapezoid ξ₀ η₀ (x₁ + x₂) y)
    (isBounded_idealTrapezoid ξ₀ η₀ (x₁ + x₂) y) hvol_tile hN_pos ?_ ?_ ?_ h₁ h₂ ?_
  · refine convexHull_min ?_ (convex_idealTrapezoid ξ₀ η₀ (x₁ + x₂) y)
    rintro _ (rfl | rfl | rfl | rfl) <;>
      refine oblique_mem_idealTrapezoid hx12 hy ?_ ?_ ?_ ?_ <;> linarith
  · refine convexHull_min ?_ (convex_idealTrapezoid ξ₀ η₀ (x₁ + x₂) y)
    rintro _ (rfl | rfl | rfl | rfl) <;>
      refine oblique_mem_idealTrapezoid hx12 hy ?_ ?_ ?_ ?_ <;> linarith
  · refine disjoint_interior_convexHull_of_affineMap_le_of_le (obliqueForm 1 0) (ξ₀ + x₁)
      ?_ ⟨oblique ξ₀ η₀, by simp, by simp; linarith⟩ ?_
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp <;> linarith
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp <;> linarith
  · rw [measureReal_idealTrapezoid ξ₀ η₀ hx12 hy, Nat.cast_add, add_mul (N₁ : ℝ) (N₂ : ℝ),
      ← hvol₁, ← hvol₂, measureReal_parallelogram60 ξ₀ η₀ hx₁ hy,
      measureReal_idealTrapezoid (ξ₀ + x₁) η₀ hx₂ hy]
    ring

/-- Vertical layered decomposition of an ideal trapezoid: `idealTrapezoid ξ₀ η₀ x (y₁ + y₂)`
splits along the parallel line $\eta = \eta_0 + y_1$ into `idealTrapezoid ξ₀ η₀ (x + y₂) y₁`
(bottom strip) and `idealTrapezoid ξ₀ (η₀ + y₁) x y₂` (top strip). -/
theorem tilesInto_idealTrapezoid_add_y {ξ₀ η₀ x y₁ y₂ a b c : ℝ} {N₁ N₂ : ℕ}
    (hx : 0 < x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hvol_tile : ∀ t : Affine.Triangle ℝ Plane,
      HasSideLengths t a b c → t.volume = Real.sqrt 3 / 4 * (a * b))
    (hN_pos : 0 < N₁ + N₂)
    (h₁ : TilesInto (idealTrapezoid ξ₀ η₀ (x + y₂) y₁) N₁ a b c)
    (h₂ : TilesInto (idealTrapezoid ξ₀ (η₀ + y₁) x y₂) N₂ a b c) :
    TilesInto (idealTrapezoid ξ₀ η₀ x (y₁ + y₂)) (N₁ + N₂) a b c := by
  have hy12 : 0 < y₁ + y₂ := add_pos hy₁ hy₂
  have hxy2 : 0 < x + y₂ := add_pos hx hy₂
  have hvol₁ := measureReal_eq_of_tilesInto hvol_tile h₁
  have hvol₂ := measureReal_eq_of_tilesInto hvol_tile h₂
  refine tilesInto_of_binary_partition
    (convex_idealTrapezoid ξ₀ η₀ x (y₁ + y₂)) (isClosed_idealTrapezoid ξ₀ η₀ x (y₁ + y₂))
    (isBounded_idealTrapezoid ξ₀ η₀ x (y₁ + y₂)) hvol_tile hN_pos ?_ ?_ ?_ h₁ h₂ ?_
  · refine convexHull_min ?_ (convex_idealTrapezoid ξ₀ η₀ x (y₁ + y₂))
    rintro _ (rfl | rfl | rfl | rfl) <;>
      refine oblique_mem_idealTrapezoid hx hy12 ?_ ?_ ?_ ?_ <;> linarith
  · refine convexHull_min ?_ (convex_idealTrapezoid ξ₀ η₀ x (y₁ + y₂))
    rintro _ (rfl | rfl | rfl | rfl) <;>
      refine oblique_mem_idealTrapezoid hx hy12 ?_ ?_ ?_ ?_ <;> linarith
  · refine disjoint_interior_convexHull_of_affineMap_le_of_le (obliqueForm 0 1) (η₀ + y₁)
      ?_ ⟨oblique ξ₀ η₀, by simp, by simp; linarith⟩ ?_
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp <;> linarith
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp <;> linarith
  · rw [measureReal_idealTrapezoid ξ₀ η₀ hx hy12, Nat.cast_add, add_mul (N₁ : ℝ) (N₂ : ℝ),
      ← hvol₁, ← hvol₂, measureReal_idealTrapezoid ξ₀ η₀ hxy2 hy₁,
      measureReal_idealTrapezoid ξ₀ (η₀ + y₁) hx hy₂]
    ring

/-- Single-strip case ($y = ab$) of Proposition 3: any ideal trapezoid with $y = ab$ and
$x > c^2 - a - b$ tiles into $2x + ab$ copies of $(a, b, c)$. -/
theorem tilesInto_idealTrapezoid_one_strip (R : TileSetup) {x : ℕ}
    (hx : (R.c : ℤ) ^ 2 - R.a - R.b < (x : ℤ)) (ξ₀ η₀ : ℝ) :
    TilesInto (idealTrapezoid ξ₀ η₀ x ((R.a : ℝ) * R.b)) (2 * x + R.a * R.b) R.a R.b R.c := by
  have ha := R.a_pos_real; have hb := R.b_pos_real
  have hlaw := R.law_of_cosines_real
  have hlaw_z : (R.c : ℤ) ^ 2 = (R.a : ℤ) ^ 2 + (R.b : ℤ) ^ 2 + (R.a : ℤ) * R.b := by
    exact_mod_cast R.law_of_cosines
  have hab_ge : (0 : ℤ) ≤ (R.a : ℤ) * R.b - R.a - R.b := by
    have : (2 : ℤ) ≤ R.a := by exact_mod_cast R.two_le_a
    have : (2 : ℤ) ≤ R.b := by exact_mod_cast R.two_le_b
    nlinarith
  have hx_gt_z : ((R.a ^ 2 + R.b ^ 2 : ℕ) : ℤ) < (x : ℤ) := by push_cast; linarith
  have hx_gt : R.a ^ 2 + R.b ^ 2 < x := by exact_mod_cast hx_gt_z
  let d : ℕ := x - (R.a ^ 2 + R.b ^ 2)
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hx_gt
  have hd_add : d + (R.a ^ 2 + R.b ^ 2) = x := Nat.sub_add_cancel hx_gt.le
  have hd_add_z : (d : ℤ) + ((R.a : ℤ) ^ 2 + (R.b : ℤ) ^ 2) = (x : ℤ) := by
    exact_mod_cast hd_add
  have hd_frob : (R.a : ℤ) * R.b - R.a - R.b < (d : ℤ) := by linarith
  have hx_split : (x : ℝ) = (d : ℝ) + ((R.a : ℝ) ^ 2 + (R.b : ℝ) ^ 2) := by
    exact_mod_cast hd_add.symm
  have hN_split : 2 * x + R.a * R.b = 2 * d + (2 * R.a ^ 2 + 2 * R.b ^ 2 + R.a * R.b) := by omega
  rw [hx_split, hN_split]
  exact tilesInto_idealTrapezoid_add_x (Nat.cast_pos.mpr hd_pos) (by positivity) (by positivity)
    (fun s hs ↦ hs.volume_eq_of_two_pi_div_three ha hb hlaw) (by positivity)
    (tilesInto_parallelogram60 R hd_frob ξ₀ η₀)
    (tilesInto_idealTrapezoid_basic R (ξ₀ + d) η₀)

/-- **Proposition 3 (`\label{prop:trapezoid-2}`, `main.tex:195–197`, proof `main.tex:207–211`)**:
Let $ABCD$ be an ideal trapezoid. If $x > c^2 - a - b$ and $(ab) \mid y$ ($y = k ab$ with
$k \ge 1$), then $ABCD$ can be tiled by $(a, b, c)$ into $2 k x + k^2 ab$ copies of $(a, b, c)$. -/
theorem tilesInto_idealTrapezoid (R : TileSetup) {x k : ℕ}
    (hx : (R.c : ℤ) ^ 2 - R.a - R.b < (x : ℤ)) (hk : 0 < k) (ξ₀ η₀ : ℝ) :
    TilesInto (idealTrapezoid ξ₀ η₀ x (k * ((R.a : ℝ) * R.b)))
      (2 * k * x + k ^ 2 * (R.a * R.b)) R.a R.b R.c := by
  have ha := R.a_pos_real; have hb := R.b_pos_real
  have hlaw := R.law_of_cosines_real
  have hx_pos : 0 < x := by
    have hlaw_z : (R.c : ℤ) ^ 2 = (R.a : ℤ) ^ 2 + (R.b : ℤ) ^ 2 + (R.a : ℤ) * R.b := by
      exact_mod_cast R.law_of_cosines
    have : (2 : ℤ) ≤ R.a := by exact_mod_cast R.two_le_a
    have : (2 : ℤ) ≤ R.b := by exact_mod_cast R.two_le_b
    have hx_z : (0 : ℤ) < (x : ℤ) := by nlinarith
    exact_mod_cast hx_z
  induction k generalizing η₀ with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simpa only [Nat.zero_add, Nat.cast_one, one_mul, one_pow] using
        tilesInto_idealTrapezoid_one_strip R hx ξ₀ η₀
    · have h_top := ih hm_pos (η₀ + (R.a : ℝ) * R.b)
      have hm_nn : (0 : ℤ) ≤ (m : ℤ) * ((R.a : ℤ) * R.b) := by positivity
      have hx_bot : (R.c : ℤ) ^ 2 - R.a - R.b < ((x + m * (R.a * R.b) : ℕ) : ℤ) := by
        push_cast; linarith
      have h_bot := tilesInto_idealTrapezoid_one_strip R hx_bot ξ₀ η₀
      have h_y : ((m + 1 : ℕ) : ℝ) * ((R.a : ℝ) * R.b) =
          (R.a : ℝ) * R.b + (m : ℝ) * ((R.a : ℝ) * R.b) := by push_cast; ring
      have h_x : (x : ℝ) + (m : ℝ) * ((R.a : ℝ) * R.b) =
          ((x + m * (R.a * R.b) : ℕ) : ℝ) := by push_cast; ring
      have h_N : 2 * (m + 1) * x + (m + 1) ^ 2 * (R.a * R.b) =
          (2 * (x + m * (R.a * R.b)) + R.a * R.b) +
            (2 * m * x + m ^ 2 * (R.a * R.b)) := by ring
      rw [h_y, h_N]
      refine tilesInto_idealTrapezoid_add_y (Nat.cast_pos.mpr hx_pos) (by positivity)
        (by positivity) (fun s hs ↦ hs.volume_eq_of_two_pi_div_three ha hb hlaw)
        (by positivity) ?_ h_top
      rwa [h_x]

/-- Divisibility form of **Proposition 3 (`\label{prop:trapezoid-2}`, `main.tex:195–197`)**:
if $x > c^2 - a - b$, $0 < y$, and $(a * b) \mid y$, then `idealTrapezoid ξ₀ η₀ x y` tiles into
$(2 * x * y + y ^ 2) / (a * b)$ copies of $(a, b, c)$. -/
theorem tilesInto_idealTrapezoid_of_dvd (R : TileSetup) {x y : ℕ}
    (hx : (R.c : ℤ) ^ 2 - R.a - R.b < (x : ℤ)) (hy : 0 < y) (hdvd : R.a * R.b ∣ y)
    (ξ₀ η₀ : ℝ) :
    ∃ N : ℕ, TilesInto (idealTrapezoid ξ₀ η₀ x y) N R.a R.b R.c := by
  rcases hdvd with ⟨k, rfl⟩
  have hk : 0 < k := Nat.pos_of_mul_pos_left hy
  refine ⟨2 * k * x + k ^ 2 * (R.a * R.b), ?_⟩
  have hy_eq : ((R.a * R.b * k : ℕ) : ℝ) = (k : ℝ) * ((R.a : ℝ) * R.b) := by push_cast; ring
  rw [hy_eq]
  exact tilesInto_idealTrapezoid R hx hk ξ₀ η₀

end Papers.arxiv_2512_22696
