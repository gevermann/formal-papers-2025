module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jizhou Li, Keisuke Fujioka, Akira Shudo,
   "Paperfolding Structures as Templates for Horseshoes in Multidimensional Hénon Maps",
   arXiv:2509.08251 (v1), https://arxiv.org/abs/2509.08251. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08251.HenonMaps
public import Papers.arxiv_2509_08251.TopologicalHorseshoe
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue

/-!
# Four-Dimensional Coupled Hénon Map: Type-A Doubly Folded Horseshoe

This module formalizes the Type-A anti-integrable regime of the four-dimensional linearly coupled
symplectic Hénon map $f_{\mathrm{III}}$ from Jizhou Li, Keisuke Fujioka, and Akira Shudo,
*Paperfolding Structures as Templates for Horseshoes in Multidimensional Hénon Maps*
(`arXiv:2509.08251v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_08251.split4_2_2_image_hypercube`: identification of $[-r, r]^4$ with the
  product hypercylinder $[-r, r]^2 \times [-r, r]^2$ under `split4_2_2`.
* `Papers.arxiv_2509_08251.typeARadius`, `Papers.arxiv_2509_08251.typeARadius_pos`:
  Type-A hypercube half-width $r(a_0, a_1) = 2\sqrt{2}\,(1 + \sqrt{1 + (a_0 + a_1)/2})$.
* `Papers.arxiv_2509_08251.decoupledSlice1D`, `Papers.arxiv_2509_08251.xzYwShuffle`,
  `Papers.arxiv_2509_08251.typeADecoupledSlice`,
  `Papers.arxiv_2509_08251.henonMapIII_zero_inter_eq_union_decoupledSlice`,
  `Papers.arxiv_2509_08251.henonMapIII_zero_hasDisjointHorizontalSlices`: exact Cartesian
  product decomposition into four disjoint horizontal slices $H_{\pm\pm}(v)$ at $c = 0$.
* `Papers.arxiv_2509_08251.rect2`, `Papers.arxiv_2509_08251.isTopologicalDisk_rect2`,
  `Papers.arxiv_2509_08251.decoupledRectSlice`,
  `Papers.arxiv_2509_08251.henonMapIII_zero_devaney_inter_eq_union`,
  `Papers.arxiv_2509_08251.henonMapIII_zero_devaney_inter_eq_shuffle_prod`,
  `Papers.arxiv_2509_08251.henonMapIII_zero_devaney_hasDisjointHorizontalSlices`,
  `Papers.arxiv_2509_08251.henonMapIII_zero_devaney_semiconj_fourShift`: general decoupled
  $c = 0$ product-box four-slice horseshoe and four-shift semi-conjugacy on
  $[-r_0, r_0] \times [-r_1, r_1] \times [-r_0, r_0] \times [-r_1, r_1]$ for arbitrary
  $a_0, a_1 > 5 + 2\sqrt{5}$.
* `Papers.arxiv_2509_08251.mem_henonMapIII_inter_hypercylinder_iff`,
  `Papers.arxiv_2509_08251.typeAParabolaW`, `Papers.arxiv_2509_08251.typeAParabolaZ`,
  `Papers.arxiv_2509_08251.typeAParabolaW_vertex_gt`,
  `Papers.arxiv_2509_08251.typeAParabolaW_endpoints_le`,
  `Papers.arxiv_2509_08251.typeAParabolaZ_vertex_gt`,
  `Papers.arxiv_2509_08251.typeAParabolaZ_endpoints_le`: analytic section equations and
  parabola vertex/endpoint bounds in $\Sigma^2(x, y)$.
* `Papers.arxiv_2509_08251.not_henonMapIII_typeA_slices_of_neg_coupling`: genuine counterexample
  for negative coupling $c < 0$ ($a_0 = a_1 = 0$, $c = -100$) when $0 \le c$ is omitted.
* `Papers.arxiv_2509_08251.henonMapIII_typeA_hasDisjointHorizontalSlices`,
  `Papers.arxiv_2509_08251.henonMapIII_typeA_disjoint_horizontalSlabs`,
  `Papers.arxiv_2509_08251.henonMapIII_typeA_semiconj_fourShift`,
  `Papers.arxiv_2509_08251.typeA_witness_100_98_1`: repaired four-slice horseshoe theorem for
  $0 \le c$, disjoint horizontal slab decomposition of $f_{\mathrm{III}}(R) \cap R$, four-shift
  topological semi-conjugacy, and concrete asymmetric coupled parameter witness
  $(a_0, a_1, c) = (100, 98, 1)$.

## Source correspondence

* Decoupled $c = 0$ product slices and Devaney–Nitecki product-box horseshoe:
  `Paperfolding.tex:858-902`.
* Type-A four-slice theorem, section parabolas, and four-shift semi-conjugacy remark:
  `Paperfolding.tex:908-1068`.

## Formalization notes

In `Paperfolding.tex:908-915`, the prose preceding
the theorem (`Paperfolding.tex:903`) restricts to $c > 0$ (plus the decoupled limit $c = 0$), and
the proof (`Paperfolding.tex:998, 1016`) divides inequalities by $c$ preserving direction, but the
theorem statement itself omits $0 \le c$. For $c < 0$, the stated polynomial inequalities hold at
$(a_0, a_1, c) = (0, 0, -100)$ while $f_{\mathrm{III}}(d(0)) \cap R$ has a unique fiber point over
$(0, 0)$ rather than four disjoint slices (`not_henonMapIII_typeA_slices_of_neg_coupling`). Adding
$0 \le c$ yields the sharp repaired theorem (`henonMapIII_typeA_hasDisjointHorizontalSlices`).
-/

public section

namespace Papers.arxiv_2509_08251

open Function Polynomial Set

/-! ### Coordinate Helpers and Closed-Graph Continuity -/

private theorem mem_hypercube1_iff {r : ℝ} {p : EuclideanSpace ℝ (Fin 1)} :
    p ∈ hypercube 1 r ↔ |p 0| ≤ r := by
  rw [mem_hypercube_iff]
  exact ⟨fun h ↦ h 0, fun h0 i ↦ by fin_cases i; exact h0⟩

private theorem mem_hypercube2_iff {r : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ hypercube 2 r ↔ |p 0| ≤ r ∧ |p 1| ≤ r := by
  rw [mem_hypercube_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩

private theorem mem_hypercube4_iff {r : ℝ} {p : EuclideanSpace ℝ (Fin 4)} :
    p ∈ hypercube 4 r ↔ |p 0| ≤ r ∧ |p 1| ≤ r ∧ |p 2| ≤ r ∧ |p 3| ≤ r := by
  rw [mem_hypercube_iff]
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ ?_⟩
  fin_cases i <;> assumption

private theorem continuous_of_isClosed_graph {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y]
    {ψ : X → Y} {G : Set (X × Y)}
    (hG_closed : IsClosed G) (hG_iff : ∀ x y, (x, y) ∈ G ↔ y = ψ x) :
    Continuous ψ := by
  rw [continuous_iff_isClosed]
  intro F hF
  have heq : ψ ⁻¹' F = Prod.fst '' (G ∩ Set.univ ×ˢ F) := by
    ext x
    simp only [mem_preimage, mem_image, mem_inter_iff, mem_prod, mem_univ, true_and, Prod.exists]
    exact ⟨fun hx ↦ ⟨x, ψ x, ⟨(hG_iff x (ψ x)).mpr rfl, hx⟩, rfl⟩,
      fun ⟨x', y, ⟨hxy, hy⟩, hxx'⟩ ↦ hxx' ▸ (hG_iff x' y).mp hxy ▸ hy⟩
  rw [heq]
  exact ((hG_closed.inter (isClosed_univ.prod hF)).isCompact.image continuous_fst).isClosed

/-! ### Hypercube Splitting, Type-A Radius, and Decoupled $c = 0$ Product Slices -/

/-- Under `split4_2_2`, the four-dimensional hypercube $[-r, r]^4$ maps onto the product
hypercylinder $[-r, r]^2 \times [-r, r]^2$. -/
theorem split4_2_2_image_hypercube (r : ℝ) :
    split4_2_2 '' hypercube 4 r = hypercylinder (hypercube 2 r) (hypercube 2 r) := by
  ext ⟨u, s⟩
  simp only [mem_image, mem_hypercylinder_iff, mem_hypercube2_iff]
  constructor
  · rintro ⟨p, hp, hps⟩
    rw [mem_hypercube4_iff] at hp
    have hu : u = vec2 (p 0) (p 1) := by simpa using congr_arg Prod.fst hps.symm
    have hs : s = vec2 (p 2) (p 3) := by simpa using congr_arg Prod.snd hps.symm
    rw [hu, hs]
    simp [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
  · rintro ⟨⟨hu0, hu1⟩, ⟨hs0, hs1⟩⟩
    refine ⟨split4_2_2.symm (u, s), ?_, split4_2_2.apply_symm_apply (u, s)⟩
    rw [split4_2_2_symm_apply, mem_hypercube4_iff]
    simp [hu0, hu1, hs0, hs1]

/-- Fundamental hypercube half-width $r(a_0, a_1) = 2\sqrt{2}\,(1 + \sqrt{1 + (a_0 + a_1)/2})$
for the Type-A coupled Hénon horseshoe regime. -/
noncomputable def typeARadius (a₀ a₁ : ℝ) : ℝ :=
  2 * Real.sqrt 2 * (1 + Real.sqrt (1 + (a₀ + a₁) / 2))

theorem typeARadius_def (a₀ a₁ : ℝ) :
    typeARadius a₀ a₁ = 2 * Real.sqrt 2 * (1 + Real.sqrt (1 + (a₀ + a₁) / 2)) := by rfl

/-- Expression of `typeARadius` as $2\sqrt{2}$ times `devaneyRadius ((a₀ + a₁) / 2)`. -/
theorem typeARadius_eq_mul_devaneyRadius (a₀ a₁ : ℝ) :
    typeARadius a₀ a₁ = 2 * Real.sqrt 2 * devaneyRadius ((a₀ + a₁) / 2) := by
  rw [typeARadius_def, devaneyRadius_def]

/-- Strict positivity of `typeARadius a₀ a₁` for all real parameters $a_0, a_1$. -/
theorem typeARadius_pos (a₀ a₁ : ℝ) : 0 < typeARadius a₀ a₁ := by
  rw [typeARadius_eq_mul_devaneyRadius]
  exact mul_pos (by positivity) (devaneyRadius_pos _)

private theorem two_lt_typeARadius (a₀ a₁ : ℝ) : 2 < typeARadius a₀ a₁ := by
  rw [typeARadius_def]
  have hs2 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hs0 : 0 ≤ Real.sqrt (1 + (a₀ + a₁) / 2) := Real.sqrt_nonneg _
  nlinarith

/-- One-dimensional planar Hénon branch slice
$h_{\sigma}(t) = \{(x, \sigma \sqrt{a - x - t}) \mid |x| \le r\} \subseteq \mathbb{R}^1 \times
\mathbb{R}^1$. -/
noncomputable def decoupledSlice1D (r a t σ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  horizontalSliceGraph (hypercube 1 r) (fun u ↦ vec1 (σ * Real.sqrt (a - u 0 - t)))

theorem decoupledSlice1D_def (r a t σ : ℝ) :
    decoupledSlice1D r a t σ =
      horizontalSliceGraph (hypercube 1 r) (fun u ↦ vec1 (σ * Real.sqrt (a - u 0 - t))) := by
  rfl

/-- Coordinate homeomorphism $((x, z), (y, w)) \mapsto ((x, y), (z, w))$ identifying the product
of $(x, z)$- and $(y, w)$-planes with horizontal/vertical $\mathbb{R}^2 \times \mathbb{R}^2$. -/
noncomputable def xzYwShuffle :
    ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) ≃ₜ
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) where
  toFun p := (vec2 (p.1.1 0) (p.2.1 0), vec2 (p.1.2 0) (p.2.2 0))
  invFun q := ((vec1 (q.1 0), vec1 (q.2 0)), (vec1 (q.1 1), vec1 (q.2 1)))
  left_inv p := by
    rcases p with ⟨⟨x, z⟩, ⟨y, w⟩⟩
    exact Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp))
  right_inv q := by
    rcases q with ⟨u, s⟩
    exact Prod.ext (by simp) (by simp)
  continuous_toFun :=
    (continuous_vec2 ((continuous_coord 0).comp (continuous_fst.comp continuous_fst))
      ((continuous_coord 0).comp (continuous_fst.comp continuous_snd))).prodMk
      (continuous_vec2 ((continuous_coord 0).comp (continuous_snd.comp continuous_fst))
        ((continuous_coord 0).comp (continuous_snd.comp continuous_snd)))
  continuous_invFun :=
    ((continuous_vec1 ((continuous_coord 0).comp continuous_fst)).prodMk
      (continuous_vec1 ((continuous_coord 0).comp continuous_snd))).prodMk
      ((continuous_vec1 ((continuous_coord 1).comp continuous_fst)).prodMk
        (continuous_vec1 ((continuous_coord 1).comp continuous_snd)))

@[simp]
theorem xzYwShuffle_apply
    (p : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    xzYwShuffle p = (vec2 (p.1.1 0) (p.2.1 0), vec2 (p.1.2 0) (p.2.2 0)) := by rfl

/-- Decoupled $c = 0$ product slice $H_{\sigma\tau}(v)$ over $[-r, r]^2$ given by
$(x, y) \mapsto (\sigma \sqrt{a_0 - x - z_v}, \tau \sqrt{a_1 - y - w_v})$. -/
noncomputable def typeADecoupledSlice (r a₀ a₁ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (σ τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  horizontalSliceGraph (hypercube 2 r)
    (fun u ↦ vec2 (σ * Real.sqrt (a₀ - u 0 - v 0)) (τ * Real.sqrt (a₁ - u 1 - v 1)))

theorem typeADecoupledSlice_def (r a₀ a₁ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (σ τ : ℝ) :
    typeADecoupledSlice r a₀ a₁ v σ τ =
      horizontalSliceGraph (hypercube 2 r)
        (fun u ↦ vec2 (σ * Real.sqrt (a₀ - u 0 - v 0)) (τ * Real.sqrt (a₁ - u 1 - v 1))) := by
  rfl

/-- Each decoupled slice $H_{\sigma\tau}(v)$ is the shuffled Cartesian product
$h^{xz}_{\sigma}(z_v) \times h^{yw}_{\tau}(w_v)$ of the planar Hénon branch slices. -/
theorem typeADecoupledSlice_eq_shuffle_prod (r a₀ a₁ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (σ τ : ℝ) :
    typeADecoupledSlice r a₀ a₁ v σ τ =
      xzYwShuffle '' (decoupledSlice1D r a₀ (v 0) σ ×ˢ decoupledSlice1D r a₁ (v 1) τ) := by
  ext ⟨u, s⟩
  simp only [typeADecoupledSlice_def, decoupledSlice1D_def, mem_horizontalSliceGraph_iff,
    mem_hypercube2_iff, mem_hypercube1_iff, mem_image, mem_prod, Prod.exists]
  constructor
  · rintro ⟨⟨hu0, hu1⟩, rfl⟩
    refine ⟨vec1 (u 0), vec1 (σ * Real.sqrt (a₀ - u 0 - v 0)),
      vec1 (u 1), vec1 (τ * Real.sqrt (a₁ - u 1 - v 1)), ?_, ?_⟩
    · simp [hu0, hu1]
    · simp
  · rintro ⟨x, z, y, w, ⟨⟨hx, hz⟩, ⟨hy, hw⟩⟩, hshuf⟩
    have hu : u = vec2 (x 0) (y 0) := by simpa using congr_arg Prod.fst hshuf.symm
    have hs : s = vec2 (z 0) (w 0) := by simpa using congr_arg Prod.snd hshuf.symm
    have hz0 : z 0 = σ * Real.sqrt (a₀ - x 0 - v 0) := by simpa using congr_arg (· 0) hz
    have hw0 : w 0 = τ * Real.sqrt (a₁ - y 0 - v 1) := by simpa using congr_arg (· 0) hw
    rw [hu, hs]
    simp [hx, hy, hz0, hw0]

private def quadrantSign : Fin 4 → ℝ × ℝ
  | 0 => (1, 1)
  | 1 => (1, -1)
  | 2 => (-1, 1)
  | 3 => (-1, -1)

private theorem quadrantSign_sq (i : Fin 4) :
    (quadrantSign i).1 ^ 2 = 1 ∧ (quadrantSign i).2 ^ 2 = 1 := by
  fin_cases i <;> norm_num [quadrantSign]

private theorem quadrantSign_abs (i : Fin 4) :
    |(quadrantSign i).1| = 1 ∧ |(quadrantSign i).2| = 1 := by
  fin_cases i <;> norm_num [quadrantSign]

private theorem quadrantSign_ne {i j : Fin 4} (hij : i ≠ j) :
    (quadrantSign i).1 = -(quadrantSign j).1 ∨ (quadrantSign i).2 = -(quadrantSign j).2 := by
  fin_cases i <;> fin_cases j <;> simp_all [quadrantSign]

/-- Analytic characterization of $f_{\mathrm{III}}(d(v))$ in horizontal/vertical coordinates
$((x, y), (z, w)) \in \mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem mem_henonMapIII_image_horizontalDisk_iff (a₀ a₁ c r : ℝ)
    (v : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    p ∈ (split4_2_2 ∘ henonMapIII a₀ a₁ c ∘ split4_2_2.symm) ''
        horizontalDisk (hypercube 2 r) v ↔
      p.2 ∈ hypercube 2 r ∧
        a₀ - p.2 0 ^ 2 - p.1 0 + c * (p.2 0 - p.2 1) = v 0 ∧
        a₁ - p.2 1 ^ 2 - p.1 1 - c * (p.2 0 - p.2 1) = v 1 := by
  simp only [mem_image, comp_apply, mem_horizontalDisk_iff]
  constructor
  · rintro ⟨⟨q1, q2⟩, ⟨hq1, hq2⟩, hp⟩
    rw [split4_2_2_symm_apply] at hp
    dsimp only at hq1 hq2 hp
    rw [hq2, henonMapIII_apply, split4_2_2_apply] at hp
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three, vec2_eta] at hp
    have hp1 : p.1 = vec2 (a₀ - q1 0 ^ 2 - v 0 + c * (q1 0 - q1 1))
        (a₁ - q1 1 ^ 2 - v 1 - c * (q1 0 - q1 1)) := (congr_arg Prod.fst hp).symm
    have hp2 : p.2 = q1 := (congr_arg Prod.snd hp).symm
    have hx : p.1 0 = a₀ - q1 0 ^ 2 - v 0 + c * (q1 0 - q1 1) := by
      simpa using congr_arg (· 0) hp1
    have hy : p.1 1 = a₁ - q1 1 ^ 2 - v 1 - c * (q1 0 - q1 1) := by
      simpa using congr_arg (· 1) hp1
    rw [hp2]
    exact ⟨hq1, by linarith, by linarith⟩
  · rintro ⟨hp2, eq0, eq1⟩
    refine ⟨(p.2, v), ⟨hp2, rfl⟩, ?_⟩
    rw [split4_2_2_symm_apply, henonMapIII_apply, split4_2_2_apply]
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three, vec2_eta]
    refine Prod.ext (ext_fin2 ?_ ?_) rfl
    · simp only [vec2_zero]; linarith
    · simp only [vec2_one]; linarith

/-- Analytic characterization of $f_{\mathrm{III}}(d(v)) \cap R$ inside the hypercylinder
$R = [-r, r]^2 \times [-r, r]^2$. -/
theorem mem_henonMapIII_inter_hypercylinder_iff (a₀ a₁ c r : ℝ)
    (v : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    p ∈ (split4_2_2 ∘ henonMapIII a₀ a₁ c ∘ split4_2_2.symm) ''
        horizontalDisk (hypercube 2 r) v ∩
        hypercylinder (hypercube 2 r) (hypercube 2 r) ↔
      p.1 ∈ hypercube 2 r ∧ p.2 ∈ hypercube 2 r ∧
        a₀ - p.2 0 ^ 2 - p.1 0 + c * (p.2 0 - p.2 1) = v 0 ∧
        a₁ - p.2 1 ^ 2 - p.1 1 - c * (p.2 0 - p.2 1) = v 1 := by
  rw [mem_inter_iff, mem_henonMapIII_image_horizontalDisk_iff, mem_hypercylinder_iff]
  tauto

/-- At zero coupling $c = 0$, $f_{\mathrm{III}}(d(v)) \cap R$ decomposes into the union of the four
Cartesian-product horizontal slices $H_{++}(v) \cup H_{+-}(v) \cup H_{-+}(v) \cup H_{--}(v)$. -/
theorem henonMapIII_zero_inter_eq_union_decoupledSlice {a₀ a₁ r : ℝ}
    (ha₀_lo : 2 * r < a₀) (ha₁_lo : 2 * r < a₁)
    (ha₀_hi : a₀ + 2 * r ≤ r ^ 2) (ha₁_hi : a₁ + 2 * r ≤ r ^ 2)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ hypercube 2 r) :
    (split4_2_2 ∘ henonMapIII a₀ a₁ 0 ∘ split4_2_2.symm) ''
        horizontalDisk (hypercube 2 r) v ∩
        hypercylinder (hypercube 2 r) (hypercube 2 r) =
      typeADecoupledSlice r a₀ a₁ v 1 1 ∪
        typeADecoupledSlice r a₀ a₁ v 1 (-1) ∪
        typeADecoupledSlice r a₀ a₁ v (-1) 1 ∪
        typeADecoupledSlice r a₀ a₁ v (-1) (-1) := by
  rw [mem_hypercube2_iff] at hv
  have hr_nn : 0 ≤ r := (abs_nonneg (v 0)).trans hv.1
  obtain ⟨⟨hv0_lo, hv0_hi⟩, ⟨hv1_lo, hv1_hi⟩⟩ := abs_le.mp hv.1, abs_le.mp hv.2
  ext ⟨u, s⟩
  rw [mem_henonMapIII_inter_hypercylinder_iff]
  simp only [zero_mul, add_zero, sub_zero, mem_union, typeADecoupledSlice_def,
    mem_horizontalSliceGraph_iff]
  constructor
  · rintro ⟨hu, _hs, eq0, eq1⟩
    obtain ⟨⟨hu0_lo, hu0_hi⟩, ⟨hu1_lo, hu1_hi⟩⟩ :=
      abs_le.mp (mem_hypercube2_iff.mp hu).1, abs_le.mp (mem_hypercube2_iff.mp hu).2
    have hrad0 : 0 < a₀ - u 0 - v 0 := by linarith
    have hrad1 : 0 < a₁ - u 1 - v 1 := by linarith
    have hs0_sq : s 0 ^ 2 = Real.sqrt (a₀ - u 0 - v 0) ^ 2 := by
      rw [Real.sq_sqrt hrad0.le]; linarith
    have hs1_sq : s 1 ^ 2 = Real.sqrt (a₁ - u 1 - v 1) ^ 2 := by
      rw [Real.sq_sqrt hrad1.le]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs0_sq with hs0 | hs0 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs1_sq with hs1 | hs1
    · exact Or.inl (Or.inl (Or.inl ⟨hu, ext_fin2 (by simp [hs0]) (by simp [hs1])⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hu, ext_fin2 (by simp [hs0]) (by simp [hs1])⟩))
    · exact Or.inl (Or.inr ⟨hu, ext_fin2 (by simp [hs0]) (by simp [hs1])⟩)
    · exact Or.inr ⟨hu, ext_fin2 (by simp [hs0]) (by simp [hs1])⟩
  · have h_mk : ∀ σ τ : ℝ, σ ^ 2 = 1 → τ ^ 2 = 1 → |σ| = 1 → |τ| = 1 →
        ∀ u : EuclideanSpace ℝ (Fin 2), u ∈ hypercube 2 r →
          let s := vec2 (σ * Real.sqrt (a₀ - u 0 - v 0)) (τ * Real.sqrt (a₁ - u 1 - v 1))
          u ∈ hypercube 2 r ∧ s ∈ hypercube 2 r ∧
            a₀ - s 0 ^ 2 - u 0 = v 0 ∧ a₁ - s 1 ^ 2 - u 1 = v 1 := by
      intro σ τ hσ_sq hτ_sq hσ_abs hτ_abs u hu
      obtain ⟨⟨hu0_lo, hu0_hi⟩, ⟨hu1_lo, hu1_hi⟩⟩ :=
        abs_le.mp (mem_hypercube2_iff.mp hu).1, abs_le.mp (mem_hypercube2_iff.mp hu).2
      have hrad0_lo : 0 ≤ a₀ - u 0 - v 0 := by linarith
      have hrad1_lo : 0 ≤ a₁ - u 1 - v 1 := by linarith
      have hrad0_hi : a₀ - u 0 - v 0 ≤ r ^ 2 := by linarith
      have hrad1_hi : a₁ - u 1 - v 1 ≤ r ^ 2 := by linarith
      refine ⟨hu, mem_hypercube2_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
      · simp only [vec2_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [hσ_abs, one_mul]
        exact (Real.sqrt_le_sqrt hrad0_hi).trans (by rw [Real.sqrt_sq hr_nn])
      · simp only [vec2_one, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [hτ_abs, one_mul]
        exact (Real.sqrt_le_sqrt hrad1_hi).trans (by rw [Real.sqrt_sq hr_nn])
      · simp only [vec2_zero, mul_pow, Real.sq_sqrt hrad0_lo]
        rw [hσ_sq]; ring
      · simp only [vec2_one, mul_pow, Real.sq_sqrt hrad1_lo]
        rw [hτ_sq]; ring
    rintro (((⟨hu, rfl⟩ | ⟨hu, rfl⟩) | ⟨hu, rfl⟩) | ⟨hu, rfl⟩)
    · exact h_mk 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) u hu
    · exact h_mk 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) u hu
    · exact h_mk (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) u hu
    · exact h_mk (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) u hu

/-- At zero coupling $c = 0$, $f_{\mathrm{III}}$ satisfies the four-slice topological horseshoe
condition on $[-r, r]^2 \times [-r, r]^2$ whenever $2r < a_i$ and $a_i + 2r \le r^2$. -/
theorem henonMapIII_zero_hasDisjointHorizontalSlices {a₀ a₁ r : ℝ}
    (ha₀_lo : 2 * r < a₀) (ha₁_lo : 2 * r < a₁)
    (ha₀_hi : a₀ + 2 * r ≤ r ^ 2) (ha₁_hi : a₁ + 2 * r ≤ r ^ 2) :
    HasDisjointHorizontalSlices 4
      (split4_2_2 ∘ henonMapIII a₀ a₁ 0 ∘ split4_2_2.symm)
      (hypercube 2 r) (hypercube 2 r) := by
  rw [hasDisjointHorizontalSlices_iff]
  intro v hv
  have hr_nn : 0 ≤ r := (abs_nonneg (v 0)).trans (mem_hypercube2_iff.mp hv).1
  obtain ⟨hv0, hv1⟩ :=
    abs_le.mp (mem_hypercube2_iff.mp hv).1, abs_le.mp (mem_hypercube2_iff.mp hv).2
  refine ⟨fun i ↦ typeADecoupledSlice r a₀ a₁ v (quadrantSign i).1 (quadrantSign i).2,
    ?_, ?_, ?_⟩
  · intro i
    dsimp only
    rw [typeADecoupledSlice_def]
    refine isHorizontalSlice_horizontalSliceGraph ?_ ?_
    · have hc0 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦
          (quadrantSign i).1 * Real.sqrt (a₀ - u 0 - v 0) :=
        continuous_const.mul (Real.continuous_sqrt.comp
          ((continuous_const.sub (continuous_coord (d := 2) 0)).sub continuous_const))
      have hc1 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦
          (quadrantSign i).2 * Real.sqrt (a₁ - u 1 - v 1) :=
        continuous_const.mul (Real.continuous_sqrt.comp
          ((continuous_const.sub (continuous_coord (d := 2) 1)).sub continuous_const))
      exact (continuous_vec2 hc0 hc1).continuousOn
    · intro u hu
      obtain ⟨hu0, hu1⟩ :=
        abs_le.mp (mem_hypercube2_iff.mp hu).1, abs_le.mp (mem_hypercube2_iff.mp hu).2
      obtain ⟨hσ_abs, hτ_abs⟩ := quadrantSign_abs i
      rw [mem_hypercube2_iff]
      refine ⟨?_, ?_⟩
      · simp only [vec2_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [hσ_abs, one_mul]
        exact (Real.sqrt_le_sqrt (by linarith : a₀ - u 0 - v 0 ≤ r ^ 2)).trans
          (by rw [Real.sqrt_sq hr_nn])
      · simp only [vec2_one, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [hτ_abs, one_mul]
        exact (Real.sqrt_le_sqrt (by linarith : a₁ - u 1 - v 1 ≤ r ^ 2)).trans
          (by rw [Real.sqrt_sq hr_nn])
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨u, s⟩ hi hj
    rw [typeADecoupledSlice_def, mem_horizontalSliceGraph_iff] at hi hj
    obtain ⟨hu0, hu1⟩ :=
      abs_le.mp (mem_hypercube2_iff.mp hi.1).1, abs_le.mp (mem_hypercube2_iff.mp hi.1).2
    have hrad0 : 0 < Real.sqrt (a₀ - u 0 - v 0) := Real.sqrt_pos.mpr (by linarith)
    have hrad1 : 0 < Real.sqrt (a₁ - u 1 - v 1) := Real.sqrt_pos.mpr (by linarith)
    have heq : vec2 ((quadrantSign i).1 * Real.sqrt (a₀ - u 0 - v 0))
        ((quadrantSign i).2 * Real.sqrt (a₁ - u 1 - v 1)) =
      vec2 ((quadrantSign j).1 * Real.sqrt (a₀ - u 0 - v 0))
        ((quadrantSign j).2 * Real.sqrt (a₁ - u 1 - v 1)) := hi.2.symm.trans hj.2
    rcases quadrantSign_ne hij with h1 | h2
    · have h0 := congr_arg (· 0) heq
      simp only [vec2_zero, h1] at h0
      have habs : |(quadrantSign j).1| = 1 := (quadrantSign_abs j).1
      rcases eq_or_eq_neg_of_abs_eq habs with h | h <;> nlinarith
    · have h1 := congr_arg (· 1) heq
      simp only [vec2_one, h2] at h1
      have habs : |(quadrantSign j).2| = 1 := (quadrantSign_abs j).2
      rcases eq_or_eq_neg_of_abs_eq habs with h | h <;> nlinarith
  · rw [henonMapIII_zero_inter_eq_union_decoupledSlice ha₀_lo ha₁_lo ha₀_hi ha₁_hi hv]
    ext p
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (((hp | hp) | hp) | hp)
      · exact ⟨0, hp⟩
      · exact ⟨1, hp⟩
      · exact ⟨2, hp⟩
      · exact ⟨3, hp⟩
    · rintro ⟨i, hp⟩
      fin_cases i
      · exact Or.inl (Or.inl (Or.inl hp))
      · exact Or.inl (Or.inl (Or.inr hp))
      · exact Or.inl (Or.inr hp)
      · exact Or.inr hp

/-! ### General Decoupled $c = 0$ Product-Box Horseshoe for $a_0, a_1 > 5 + 2\sqrt{5}$ -/

/-- Axis-aligned closed rectangle $[-r_0, r_0] \times [-r_1, r_1] \subseteq \mathbb{R}^2$. -/
def rect2 (r₀ r₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | |u 0| ≤ r₀ ∧ |u 1| ≤ r₁}

theorem rect2_def (r₀ r₁ : ℝ) :
    rect2 r₀ r₁ = {u | |u 0| ≤ r₀ ∧ |u 1| ≤ r₁} := by rfl

@[simp, grind =]
theorem mem_rect2_iff {r₀ r₁ : ℝ} {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ rect2 r₀ r₁ ↔ |u 0| ≤ r₀ ∧ |u 1| ≤ r₁ := by rfl

/-- For $r_0, r_1 > 0$, the closed rectangle $[-r_0, r_0] \times [-r_1, r_1]$ is a compact
two-dimensional topological disk. -/
theorem isTopologicalDisk_rect2 {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) :
    IsTopologicalDisk 2 (rect2 r₀ r₁) := by
  obtain ⟨eBall⟩ := isTopologicalDisk_iff.mp (isTopologicalDisk_hypercube (d := 2) zero_lt_one)
  let scale : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ vec2 (r₀ * p 0) (r₁ * p 1)
      invFun := fun q ↦ vec2 (q 0 / r₀) (q 1 / r₁)
      left_inv := fun p ↦ ext_fin2
        (by simp only [vec2_zero]; exact mul_div_cancel_left₀ (p 0) hr₀.ne')
        (by simp only [vec2_one]; exact mul_div_cancel_left₀ (p 1) hr₁.ne')
      right_inv := fun q ↦ ext_fin2
        (by simp only [vec2_zero]; exact mul_div_cancel₀ (q 0) hr₀.ne')
        (by simp only [vec2_one]; exact mul_div_cancel₀ (q 1) hr₁.ne')
      continuous_toFun := continuous_vec2
        (continuous_const.mul (continuous_coord 0))
        (continuous_const.mul (continuous_coord 1))
      continuous_invFun := continuous_vec2
        ((continuous_coord 0).div_const r₀)
        ((continuous_coord 1).div_const r₁) }
  have h_to : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ hypercube 2 1 → scale p ∈ rect2 r₀ r₁ := by
    intro p hp
    rw [mem_hypercube2_iff] at hp
    rw [mem_rect2_iff]
    refine ⟨?_, ?_⟩
    · change |vec2 (r₀ * p 0) (r₁ * p 1) 0| ≤ r₀
      rw [vec2_zero, abs_mul, abs_of_pos hr₀]
      exact (mul_le_mul_of_nonneg_left hp.1 hr₀.le).trans_eq (mul_one r₀)
    · change |vec2 (r₀ * p 0) (r₁ * p 1) 1| ≤ r₁
      rw [vec2_one, abs_mul, abs_of_pos hr₁]
      exact (mul_le_mul_of_nonneg_left hp.2 hr₁.le).trans_eq (mul_one r₁)
  have h_symm : ∀ q : EuclideanSpace ℝ (Fin 2), q ∈ rect2 r₀ r₁ →
      scale.symm q ∈ hypercube 2 1 := by
    intro q hq
    rw [mem_rect2_iff] at hq
    rw [mem_hypercube2_iff]
    refine ⟨?_, ?_⟩
    · change |vec2 (q 0 / r₀) (q 1 / r₁) 0| ≤ 1
      rw [vec2_zero, abs_div, abs_of_pos hr₀]
      exact (div_le_one hr₀).mpr hq.1
    · change |vec2 (q 0 / r₀) (q 1 / r₁) 1| ≤ 1
      rw [vec2_one, abs_div, abs_of_pos hr₁]
      exact (div_le_one hr₁).mpr hq.2
  let eRect : rect2 r₀ r₁ ≃ₜ hypercube 2 1 :=
    { toFun := fun q ↦ ⟨scale.symm q.1, h_symm q.1 q.2⟩
      invFun := fun p ↦ ⟨scale p.1, h_to p.1 p.2⟩
      left_inv := fun q ↦ Subtype.ext (scale.apply_symm_apply q.1)
      right_inv := fun p ↦ Subtype.ext (scale.symm_apply_apply p.1)
      continuous_toFun := (scale.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (scale.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact isTopologicalDisk_iff.mpr ⟨eRect.trans eBall⟩

/-- Decoupled $c = 0$ product slice $H_{\sigma\tau}(v)$ over $[-r_0, r_0] \times [-r_1, r_1]$ given
by $(x, y) \mapsto (\sigma \sqrt{a_0 - x - z_v}, \tau \sqrt{a_1 - y - w_v})$. -/
noncomputable def decoupledRectSlice (r₀ r₁ a₀ a₁ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (σ τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  horizontalSliceGraph (rect2 r₀ r₁)
    (fun u ↦ vec2 (σ * Real.sqrt (a₀ - u 0 - v 0)) (τ * Real.sqrt (a₁ - u 1 - v 1)))

theorem decoupledRectSlice_def (r₀ r₁ a₀ a₁ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (σ τ : ℝ) :
    decoupledRectSlice r₀ r₁ a₀ a₁ v σ τ =
      horizontalSliceGraph (rect2 r₀ r₁)
        (fun u ↦ vec2 (σ * Real.sqrt (a₀ - u 0 - v 0)) (τ * Real.sqrt (a₁ - u 1 - v 1))) := by
  rfl

/-- Each rectangular decoupled slice $H_{\sigma\tau}(v)$ is the shuffled Cartesian product
$h^{xz}_{\sigma}(z_v) \times h^{yw}_{\tau}(w_v)$ of the planar Hénon branch slices on
$[-r_0, r_0]^2$ and $[-r_1, r_1]^2$. -/
theorem decoupledRectSlice_eq_shuffle_prod (r₀ r₁ a₀ a₁ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (σ τ : ℝ) :
    decoupledRectSlice r₀ r₁ a₀ a₁ v σ τ =
      xzYwShuffle '' (decoupledSlice1D r₀ a₀ (v 0) σ ×ˢ decoupledSlice1D r₁ a₁ (v 1) τ) := by
  ext ⟨u, s⟩
  simp only [decoupledRectSlice_def, decoupledSlice1D_def, mem_horizontalSliceGraph_iff,
    mem_rect2_iff, mem_hypercube1_iff, mem_image, mem_prod, Prod.exists]
  constructor
  · rintro ⟨⟨hu0, hu1⟩, rfl⟩
    refine ⟨vec1 (u 0), vec1 (σ * Real.sqrt (a₀ - u 0 - v 0)),
      vec1 (u 1), vec1 (τ * Real.sqrt (a₁ - u 1 - v 1)), ?_, ?_⟩
    · simp [hu0, hu1]
    · simp
  · rintro ⟨x, z, y, w, ⟨⟨hx, hz⟩, ⟨hy, hw⟩⟩, hshuf⟩
    have hu : u = vec2 (x 0) (y 0) := by simpa using congr_arg Prod.fst hshuf.symm
    have hs : s = vec2 (z 0) (w 0) := by simpa using congr_arg Prod.snd hshuf.symm
    have hz0 : z 0 = σ * Real.sqrt (a₀ - x 0 - v 0) := by simpa using congr_arg (· 0) hz
    have hw0 : w 0 = τ * Real.sqrt (a₁ - y 0 - v 1) := by simpa using congr_arg (· 0) hw
    rw [hu, hs]
    simp [hx, hy, hz0, hw0]

private theorem mem_henonMapIII_image_horizontalDisk_set_iff (a₀ a₁ c : ℝ)
    (I_u : Set (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    p ∈ (split4_2_2 ∘ henonMapIII a₀ a₁ c ∘ split4_2_2.symm) ''
        horizontalDisk I_u v ↔
      p.2 ∈ I_u ∧
        a₀ - p.2 0 ^ 2 - p.1 0 + c * (p.2 0 - p.2 1) = v 0 ∧
        a₁ - p.2 1 ^ 2 - p.1 1 - c * (p.2 0 - p.2 1) = v 1 := by
  simp only [mem_image, comp_apply, mem_horizontalDisk_iff]
  constructor
  · rintro ⟨⟨q1, q2⟩, ⟨hq1, hq2⟩, hp⟩
    rw [split4_2_2_symm_apply] at hp
    dsimp only at hq1 hq2 hp
    rw [hq2, henonMapIII_apply, split4_2_2_apply] at hp
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three, vec2_eta] at hp
    have hp1 : p.1 = vec2 (a₀ - q1 0 ^ 2 - v 0 + c * (q1 0 - q1 1))
        (a₁ - q1 1 ^ 2 - v 1 - c * (q1 0 - q1 1)) := (congr_arg Prod.fst hp).symm
    have hp2 : p.2 = q1 := (congr_arg Prod.snd hp).symm
    have hx : p.1 0 = a₀ - q1 0 ^ 2 - v 0 + c * (q1 0 - q1 1) := by
      simpa using congr_arg (· 0) hp1
    have hy : p.1 1 = a₁ - q1 1 ^ 2 - v 1 - c * (q1 0 - q1 1) := by
      simpa using congr_arg (· 1) hp1
    rw [hp2]
    exact ⟨hq1, by linarith, by linarith⟩
  · rintro ⟨hp2, eq0, eq1⟩
    refine ⟨(p.2, v), ⟨hp2, rfl⟩, ?_⟩
    rw [split4_2_2_symm_apply, henonMapIII_apply, split4_2_2_apply]
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three, vec2_eta]
    refine Prod.ext (ext_fin2 ?_ ?_) rfl
    · simp only [vec2_zero]; linarith
    · simp only [vec2_one]; linarith

/-- At zero coupling $c = 0$ and arbitrary $a_0, a_1 > 5 + 2\sqrt{5}$, $f_{\mathrm{III}}(d(v))
\cap R$ on the product box $R = [-r_0, r_0] \times [-r_1, r_1] \times [-r_0, r_0] \times
[-r_1, r_1]$ decomposes into the four Cartesian-product horizontal slices
$H_{++}(v) \cup H_{+-}(v) \cup H_{-+}(v) \cup H_{--}(v)$. -/
theorem henonMapIII_zero_devaney_inter_eq_union {a₀ a₁ : ℝ}
    (ha₀ : devaneyThreshold < a₀) (ha₁ : devaneyThreshold < a₁)
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ rect2 (devaneyRadius a₀) (devaneyRadius a₁)) :
    let r₀ := devaneyRadius a₀
    let r₁ := devaneyRadius a₁
    (split4_2_2 ∘ henonMapIII a₀ a₁ 0 ∘ split4_2_2.symm) ''
        horizontalDisk (rect2 r₀ r₁) v ∩
        hypercylinder (rect2 r₀ r₁) (rect2 r₀ r₁) =
      decoupledRectSlice r₀ r₁ a₀ a₁ v 1 1 ∪
        decoupledRectSlice r₀ r₁ a₀ a₁ v 1 (-1) ∪
        decoupledRectSlice r₀ r₁ a₀ a₁ v (-1) 1 ∪
        decoupledRectSlice r₀ r₁ a₀ a₁ v (-1) (-1) := by
  dsimp only
  set r₀ := devaneyRadius a₀
  set r₁ := devaneyRadius a₁
  have hr₀_pos : 0 < r₀ := devaneyRadius_pos a₀
  have hr₁_pos : 0 < r₁ := devaneyRadius_pos a₁
  obtain ⟨hv0, hv1⟩ := mem_rect2_iff.mp hv
  ext ⟨u, s⟩
  rw [mem_inter_iff, mem_henonMapIII_image_horizontalDisk_set_iff, mem_hypercylinder_iff]
  simp only [zero_mul, add_zero, sub_zero, mem_union, decoupledRectSlice_def,
    mem_horizontalSliceGraph_iff]
  constructor
  · rintro ⟨⟨_hs, eq0, eq1⟩, hu, _⟩
    obtain ⟨hu0, hu1⟩ := mem_rect2_iff.mp hu
    have hrad0 : 0 < a₀ - u 0 - v 0 := (devaney_radicand_bounds ha₀ hu0 hv0).1
    have hrad1 : 0 < a₁ - u 1 - v 1 := (devaney_radicand_bounds ha₁ hu1 hv1).1
    have hs0_sq : s 0 ^ 2 = Real.sqrt (a₀ - u 0 - v 0) ^ 2 := by
      rw [Real.sq_sqrt hrad0.le]; linarith
    have hs1_sq : s 1 ^ 2 = Real.sqrt (a₁ - u 1 - v 1) ^ 2 := by
      rw [Real.sq_sqrt hrad1.le]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs0_sq with hs0 | hs0 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs1_sq with hs1 | hs1
    · exact Or.inl (Or.inl (Or.inl ⟨hu, ext_fin2 (by simp [hs0]) (by simp [hs1])⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hu, ext_fin2 (by simp [hs0]) (by simp [hs1])⟩))
    · exact Or.inl (Or.inr ⟨hu, ext_fin2 (by simp [hs0]) (by simp [hs1])⟩)
    · exact Or.inr ⟨hu, ext_fin2 (by simp [hs0]) (by simp [hs1])⟩
  · have h_mk : ∀ σ τ : ℝ, σ ^ 2 = 1 → τ ^ 2 = 1 → |σ| = 1 → |τ| = 1 →
        ∀ u : EuclideanSpace ℝ (Fin 2), u ∈ rect2 r₀ r₁ →
          let s := vec2 (σ * Real.sqrt (a₀ - u 0 - v 0)) (τ * Real.sqrt (a₁ - u 1 - v 1))
          (s ∈ rect2 r₀ r₁ ∧ a₀ - s 0 ^ 2 - u 0 = v 0 ∧ a₁ - s 1 ^ 2 - u 1 = v 1) ∧
            u ∈ rect2 r₀ r₁ ∧ s ∈ rect2 r₀ r₁ := by
      intro σ τ hσ_sq hτ_sq hσ_abs hτ_abs u hu
      obtain ⟨hu0, hu1⟩ := mem_rect2_iff.mp hu
      obtain ⟨hrad0_pos, hrad0_hi⟩ := devaney_radicand_bounds ha₀ hu0 hv0
      obtain ⟨hrad1_pos, hrad1_hi⟩ := devaney_radicand_bounds ha₁ hu1 hv1
      have hs_mem : vec2 (σ * Real.sqrt (a₀ - u 0 - v 0))
          (τ * Real.sqrt (a₁ - u 1 - v 1)) ∈ rect2 r₀ r₁ := by
        rw [mem_rect2_iff]
        refine ⟨?_, ?_⟩
        · simp only [vec2_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          rw [hσ_abs, one_mul]
          exact (Real.sqrt_le_sqrt hrad0_hi).trans (by rw [Real.sqrt_sq hr₀_pos.le])
        · simp only [vec2_one, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          rw [hτ_abs, one_mul]
          exact (Real.sqrt_le_sqrt hrad1_hi).trans (by rw [Real.sqrt_sq hr₁_pos.le])
      refine ⟨⟨hs_mem, ?_, ?_⟩, hu, hs_mem⟩
      · simp only [vec2_zero, mul_pow, Real.sq_sqrt hrad0_pos.le]
        rw [hσ_sq]; ring
      · simp only [vec2_one, mul_pow, Real.sq_sqrt hrad1_pos.le]
        rw [hτ_sq]; ring
    rintro (((⟨hu, rfl⟩ | ⟨hu, rfl⟩) | ⟨hu, rfl⟩) | ⟨hu, rfl⟩)
    · exact h_mk 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) u hu
    · exact h_mk 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) u hu
    · exact h_mk (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) u hu
    · exact h_mk (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) u hu

/-- Shuffled Cartesian-product identity $(f_{\mathrm{III}}(d(v)) \cap R) =
(h^{xz}_+(z_v) \cup h^{xz}_-(z_v)) \times (h^{yw}_+(w_v) \cup h^{yw}_-(w_v))$ at $c = 0$ for
arbitrary $a_0, a_1 > 5 + 2\sqrt{5}$. -/
theorem henonMapIII_zero_devaney_inter_eq_shuffle_prod {a₀ a₁ : ℝ}
    (ha₀ : devaneyThreshold < a₀) (ha₁ : devaneyThreshold < a₁)
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ rect2 (devaneyRadius a₀) (devaneyRadius a₁)) :
    let r₀ := devaneyRadius a₀
    let r₁ := devaneyRadius a₁
    (split4_2_2 ∘ henonMapIII a₀ a₁ 0 ∘ split4_2_2.symm) ''
        horizontalDisk (rect2 r₀ r₁) v ∩
        hypercylinder (rect2 r₀ r₁) (rect2 r₀ r₁) =
      xzYwShuffle ''
        ((decoupledSlice1D r₀ a₀ (v 0) 1 ∪ decoupledSlice1D r₀ a₀ (v 0) (-1)) ×ˢ
         (decoupledSlice1D r₁ a₁ (v 1) 1 ∪ decoupledSlice1D r₁ a₁ (v 1) (-1))) := by
  dsimp only
  rw [henonMapIII_zero_devaney_inter_eq_union ha₀ ha₁ hv, union_prod, prod_union, prod_union,
    image_union, image_union, image_union, ← union_assoc]
  simp only [decoupledRectSlice_eq_shuffle_prod]

/-- At zero coupling $c = 0$ and arbitrary $a_0, a_1 > 5 + 2\sqrt{5}$, $f_{\mathrm{III}}$ satisfies
the four-slice topological horseshoe condition on the product rectangle
$[-r_0, r_0] \times [-r_1, r_1]$, where $r_i = 1 + \sqrt{1 + a_i}$. -/
theorem henonMapIII_zero_devaney_hasDisjointHorizontalSlices {a₀ a₁ : ℝ}
    (ha₀ : devaneyThreshold < a₀) (ha₁ : devaneyThreshold < a₁) :
    HasDisjointHorizontalSlices 4
      (split4_2_2 ∘ henonMapIII a₀ a₁ 0 ∘ split4_2_2.symm)
      (rect2 (devaneyRadius a₀) (devaneyRadius a₁))
      (rect2 (devaneyRadius a₀) (devaneyRadius a₁)) := by
  set r₀ := devaneyRadius a₀
  set r₁ := devaneyRadius a₁
  have hr₀_pos : 0 < r₀ := devaneyRadius_pos a₀
  have hr₁_pos : 0 < r₁ := devaneyRadius_pos a₁
  rw [hasDisjointHorizontalSlices_iff]
  intro v hv
  obtain ⟨hv0, hv1⟩ := mem_rect2_iff.mp hv
  refine ⟨fun i ↦ decoupledRectSlice r₀ r₁ a₀ a₁ v (quadrantSign i).1 (quadrantSign i).2,
    ?_, ?_, ?_⟩
  · intro i
    dsimp only
    rw [decoupledRectSlice_def]
    refine isHorizontalSlice_horizontalSliceGraph ?_ ?_
    · have hc0 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦
          (quadrantSign i).1 * Real.sqrt (a₀ - u 0 - v 0) :=
        continuous_const.mul (Real.continuous_sqrt.comp
          ((continuous_const.sub (continuous_coord (d := 2) 0)).sub continuous_const))
      have hc1 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦
          (quadrantSign i).2 * Real.sqrt (a₁ - u 1 - v 1) :=
        continuous_const.mul (Real.continuous_sqrt.comp
          ((continuous_const.sub (continuous_coord (d := 2) 1)).sub continuous_const))
      exact (continuous_vec2 hc0 hc1).continuousOn
    · intro u hu
      obtain ⟨hu0, hu1⟩ := mem_rect2_iff.mp hu
      obtain ⟨_, hrad0_hi⟩ := devaney_radicand_bounds ha₀ hu0 hv0
      obtain ⟨_, hrad1_hi⟩ := devaney_radicand_bounds ha₁ hu1 hv1
      obtain ⟨hσ_abs, hτ_abs⟩ := quadrantSign_abs i
      rw [mem_rect2_iff]
      refine ⟨?_, ?_⟩
      · simp only [vec2_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [hσ_abs, one_mul]
        exact (Real.sqrt_le_sqrt hrad0_hi).trans (by rw [Real.sqrt_sq hr₀_pos.le])
      · simp only [vec2_one, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [hτ_abs, one_mul]
        exact (Real.sqrt_le_sqrt hrad1_hi).trans (by rw [Real.sqrt_sq hr₁_pos.le])
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨u, s⟩ hi hj
    rw [decoupledRectSlice_def, mem_horizontalSliceGraph_iff] at hi hj
    obtain ⟨hu0, hu1⟩ := mem_rect2_iff.mp hi.1
    have hrad0 : 0 < Real.sqrt (a₀ - u 0 - v 0) :=
      Real.sqrt_pos.mpr (devaney_radicand_bounds ha₀ hu0 hv0).1
    have hrad1 : 0 < Real.sqrt (a₁ - u 1 - v 1) :=
      Real.sqrt_pos.mpr (devaney_radicand_bounds ha₁ hu1 hv1).1
    have heq : vec2 ((quadrantSign i).1 * Real.sqrt (a₀ - u 0 - v 0))
        ((quadrantSign i).2 * Real.sqrt (a₁ - u 1 - v 1)) =
      vec2 ((quadrantSign j).1 * Real.sqrt (a₀ - u 0 - v 0))
        ((quadrantSign j).2 * Real.sqrt (a₁ - u 1 - v 1)) := hi.2.symm.trans hj.2
    rcases quadrantSign_ne hij with h1 | h2
    · have h0 := congr_arg (· 0) heq
      simp only [vec2_zero, h1] at h0
      have habs : |(quadrantSign j).1| = 1 := (quadrantSign_abs j).1
      rcases eq_or_eq_neg_of_abs_eq habs with h | h <;> nlinarith
    · have h1 := congr_arg (· 1) heq
      simp only [vec2_one, h2] at h1
      have habs : |(quadrantSign j).2| = 1 := (quadrantSign_abs j).2
      rcases eq_or_eq_neg_of_abs_eq habs with h | h <;> nlinarith
  · rw [henonMapIII_zero_devaney_inter_eq_union ha₀ ha₁ hv]
    ext p
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (((hp | hp) | hp) | hp)
      · exact ⟨0, hp⟩
      · exact ⟨1, hp⟩
      · exact ⟨2, hp⟩
      · exact ⟨3, hp⟩
    · rintro ⟨i, hp⟩
      fin_cases i
      · exact Or.inl (Or.inl (Or.inl hp))
      · exact Or.inl (Or.inl (Or.inr hp))
      · exact Or.inl (Or.inr hp)
      · exact Or.inr hp

/-- At zero coupling $c = 0$ and arbitrary $a_0, a_1 > 5 + 2\sqrt{5}$, $f_{\mathrm{III}}$ admits
a nonempty compact invariant set $\Lambda \subseteq \bigcap_{k \in \mathbb{Z}}
f_{\mathrm{III}}^k(R)$
in the product box $R = [-r_0, r_0] \times [-r_1, r_1] \times [-r_0, r_0] \times [-r_1, r_1]$ on
which $f_{\mathrm{III}}|_{\Lambda}$ is semi-conjugate to the full shift on four symbols. -/
theorem henonMapIII_zero_devaney_semiconj_fourShift {a₀ a₁ : ℝ}
    (ha₀ : devaneyThreshold < a₀) (ha₁ : devaneyThreshold < a₁) :
    let f := henonMapIIIHomeomorph a₀ a₁ 0
    let r₀ := devaneyRadius a₀
    let r₁ := devaneyRadius a₁
    let R := split4_2_2.symm '' hypercylinder (rect2 r₀ r₁) (rect2 r₀ r₁)
    ∃ (Λ : Set (EuclideanSpace ℝ (Fin 4))) (hmaps : MapsTo f Λ Λ),
      Λ.Nonempty ∧ IsCompact Λ ∧ f '' Λ = Λ ∧
      Λ ⊆ (⋂ k : ℤ, ⇑(f ^ k) '' R) ∧
      Dynamics.IsTopologicalFactor
        (SymbolicDynamics.FullShift.shift (A := Fin 4) (1 : ℤ))
        (hmaps.restrict f Λ Λ) := by
  dsimp only
  set r₀ := devaneyRadius a₀
  set r₁ := devaneyRadius a₁
  have hr₀ : 0 < r₀ := devaneyRadius_pos a₀
  have hr₁ : 0 < r₁ := devaneyRadius_pos a₁
  have hR : split4_2_2 '' (split4_2_2.symm '' hypercylinder (rect2 r₀ r₁) (rect2 r₀ r₁)) =
      hypercylinder (rect2 r₀ r₁) (rect2 r₀ r₁) := by
    rw [← image_comp]
    simp
  have hfn : ⇑(split4_2_2.symm.trans ((henonMapIIIHomeomorph a₀ a₁ 0).trans split4_2_2)) =
      split4_2_2 ∘ henonMapIII a₀ a₁ 0 ∘ split4_2_2.symm := by
    funext q; simp
  refine exists_invariant_semiconj_fullShift_of_split split4_2_2
    (henonMapIIIHomeomorph a₀ a₁ 0) hR
    (isTopologicalDisk_rect2 hr₀ hr₁) (isTopologicalDisk_rect2 hr₀ hr₁) ?_
  rw [hfn]
  exact henonMapIII_zero_devaney_hasDisjointHorizontalSlices ha₀ ha₁

/-! ### Section Parabolas in $\Sigma^2(x, y)$ -/

/-- First vertical-section parabola $w(z; x, z_v) = -z^2 / c + z + a_0 / c - (x + z_v) / c$ in
$\Sigma^2(x, y)$ for $c \neq 0$. -/
noncomputable def typeAParabolaW (a₀ c x z_v z : ℝ) : ℝ :=
  -z ^ 2 / c + z + a₀ / c - (x + z_v) / c

theorem typeAParabolaW_def (a₀ c x z_v z : ℝ) :
    typeAParabolaW a₀ c x z_v z = -z ^ 2 / c + z + a₀ / c - (x + z_v) / c := by rfl

/-- Second vertical-section parabola $z(w; y, w_v) = -w^2 / c + w + a_1 / c - (y + w_v) / c$ in
$\Sigma^2(x, y)$ for $c \neq 0$. -/
noncomputable def typeAParabolaZ (a₁ c y w_v w : ℝ) : ℝ :=
  -w ^ 2 / c + w + a₁ / c - (y + w_v) / c

theorem typeAParabolaZ_def (a₁ c y w_v w : ℝ) :
    typeAParabolaZ a₁ c y w_v w = -w ^ 2 / c + w + a₁ / c - (y + w_v) / c := by rfl

/-- Equivalence between the first coupled Hénon fiber constraint and `w = typeAParabolaW` for
$c \neq 0$. -/
theorem eq_typeAParabolaW_iff {a₀ c x z_v z w : ℝ} (hc : c ≠ 0) :
    a₀ - z ^ 2 - x + c * (z - w) = z_v ↔ w = typeAParabolaW a₀ c x z_v z := by
  rw [typeAParabolaW_def]
  field_simp [hc]
  constructor <;> intro h <;> linarith

/-- Equivalence between the second coupled Hénon fiber constraint and `z = typeAParabolaZ` for
$c \neq 0$. -/
theorem eq_typeAParabolaZ_iff {a₁ c y w_v z w : ℝ} (hc : c ≠ 0) :
    a₁ - w ^ 2 - y - c * (z - w) = w_v ↔ z = typeAParabolaZ a₁ c y w_v w := by
  rw [typeAParabolaZ_def]
  field_simp [hc]
  constructor <;> intro h <;> linarith

/-- Vertex overshooting property for `typeAParabolaW`: for $c > 0$ and $|x|, |z_v| \le r$, the
parabola value at its vertex $z = c / 2$ strictly exceeds $r$. -/
theorem typeAParabolaW_vertex_gt {a₀ c r x z_v : ℝ} (hc : 0 < c)
    (hb1 : 0 < c ^ 2 / 4 + a₀ - (c + 2) * r) (hx : |x| ≤ r) (hzv : |z_v| ≤ r) :
    r < typeAParabolaW a₀ c x z_v (c / 2) := by
  obtain ⟨_, hx_hi⟩ := abs_le.mp hx
  obtain ⟨_, hzv_hi⟩ := abs_le.mp hzv
  rw [typeAParabolaW_def]
  have heq : -(c / 2) ^ 2 / c + c / 2 + a₀ / c - (x + z_v) / c =
      (-(c / 2) ^ 2 + c * (c / 2) + a₀ - (x + z_v)) / c := by field_simp [hc.ne']
  rw [heq, lt_div_iff₀ hc]
  nlinarith

/-- Endpoint undershooting property for `typeAParabolaW`: for $c > 0$, $r \ge 0$, and
$|x|, |z_v| \le r$, the parabola values at $z = \pm r$ satisfy $w(\pm r; x, z_v) \le -r$. -/
theorem typeAParabolaW_endpoints_le {a₀ c r x z_v : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (hb2 : 0 ≤ r ^ 2 - 2 * (c + 1) * r - a₀) (hx : |x| ≤ r) (hzv : |z_v| ≤ r) :
    typeAParabolaW a₀ c x z_v r ≤ -r ∧ typeAParabolaW a₀ c x z_v (-r) ≤ -r := by
  obtain ⟨hx_lo, _⟩ := abs_le.mp hx
  obtain ⟨hzv_lo, _⟩ := abs_le.mp hzv
  rw [typeAParabolaW_def, typeAParabolaW_def]
  have hpos : -r ^ 2 + c * r + a₀ - (x + z_v) ≤ -r * c := by nlinarith
  have hneg : -(-r) ^ 2 + c * (-r) + a₀ - (x + z_v) ≤ -r * c := by nlinarith
  refine ⟨?_, ?_⟩
  · have heq : -r ^ 2 / c + r + a₀ / c - (x + z_v) / c =
        (-r ^ 2 + c * r + a₀ - (x + z_v)) / c := by field_simp [hc.ne']
    rw [heq, div_le_iff₀ hc]
    exact hpos
  · have heq : -(-r) ^ 2 / c + -r + a₀ / c - (x + z_v) / c =
        (-(-r) ^ 2 + c * (-r) + a₀ - (x + z_v)) / c := by field_simp [hc.ne']
    rw [heq, div_le_iff₀ hc]
    exact hneg

/-- Vertex overshooting property for `typeAParabolaZ`: for $c > 0$ and $|y|, |w_v| \le r$, the
parabola value at its vertex $w = c / 2$ strictly exceeds $r$. -/
theorem typeAParabolaZ_vertex_gt {a₁ c r y w_v : ℝ} (hc : 0 < c)
    (hb1 : 0 < c ^ 2 / 4 + a₁ - (c + 2) * r) (hy : |y| ≤ r) (hwv : |w_v| ≤ r) :
    r < typeAParabolaZ a₁ c y w_v (c / 2) :=
  typeAParabolaW_vertex_gt hc hb1 hy hwv

/-- Endpoint undershooting property for `typeAParabolaZ`: for $c > 0$, $r \ge 0$, and
$|y|, |w_v| \le r$, the parabola values at $w = \pm r$ satisfy $z(\pm r; y, w_v) \le -r$. -/
theorem typeAParabolaZ_endpoints_le {a₁ c r y w_v : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (hb2 : 0 ≤ r ^ 2 - 2 * (c + 1) * r - a₁) (hy : |y| ≤ r) (hwv : |w_v| ≤ r) :
    typeAParabolaZ a₁ c y w_v r ≤ -r ∧ typeAParabolaZ a₁ c y w_v (-r) ≤ -r :=
  typeAParabolaW_endpoints_le hc hr hb2 hy hwv

/-! ### Counterexample for Negative Coupling $c < 0$ -/

/-- Genuine counterexample for $c < 0$: at $a_0 = 0$, $a_1 = 0$, $c = -100$, all polynomial
parameter inequalities hold for $r = r(0, 0)$, yet $f_{\mathrm{III}}$ fails to admit four disjoint
horizontal slices of $[-r, r]^2 \times [-r, r]^2$. -/
theorem not_henonMapIII_typeA_slices_of_neg_coupling :
    let a₀ : ℝ := 0
    let a₁ : ℝ := 0
    let c : ℝ := -100
    let r : ℝ := typeARadius a₀ a₁
    (-1 : ℝ) ≤ (a₀ + a₁) / 2 ∧
    0 < c ^ 2 / 4 + a₀ - (c + 2) * r ∧
    0 < c ^ 2 / 4 + a₁ - (c + 2) * r ∧
    0 ≤ r ^ 2 - 2 * (c + 1) * r - a₀ ∧
    0 ≤ r ^ 2 - 2 * (c + 1) * r - a₁ ∧
    ¬ HasDisjointHorizontalSlices 4
        (split4_2_2 ∘ henonMapIII a₀ a₁ c ∘ split4_2_2.symm)
        (hypercube 2 r) (hypercube 2 r) := by
  dsimp only
  have hr_pos : 0 < typeARadius 0 0 := typeARadius_pos 0 0
  refine ⟨by norm_num, by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  intro h4
  set r := typeARadius 0 0
  have hv0 : vec2 0 0 ∈ hypercube 2 r := by
    rw [mem_hypercube2_iff]
    simp [hr_pos.le]
  rw [hasDisjointHorizontalSlices_iff] at h4
  obtain ⟨h, hh, hdisj, hunion⟩ := h4 (vec2 0 0) hv0
  obtain ⟨ψ0, _, h0_eq⟩ := isHorizontalSlice_iff.mp (hh 0)
  obtain ⟨ψ1, _, h1_eq⟩ := isHorizontalSlice_iff.mp (hh 1)
  let u0 : hypercube 2 r := ⟨vec2 0 0, hv0⟩
  have hp0_mem : (vec2 0 0, (ψ0 u0 : EuclideanSpace ℝ (Fin 2))) ∈ h 0 := by
    rw [h0_eq]
    exact ⟨mem_hypercylinder_iff.mpr ⟨hv0, (ψ0 u0).2⟩, hv0, rfl⟩
  have hp1_mem : (vec2 0 0, (ψ1 u0 : EuclideanSpace ℝ (Fin 2))) ∈ h 1 := by
    rw [h1_eq]
    exact ⟨mem_hypercylinder_iff.mpr ⟨hv0, (ψ1 u0).2⟩, hv0, rfl⟩
  have h_unique : ∀ s : EuclideanSpace ℝ (Fin 2),
      (vec2 0 0, s) ∈ (split4_2_2 ∘ henonMapIII 0 0 (-100) ∘ split4_2_2.symm) ''
          horizontalDisk (hypercube 2 r) (vec2 0 0) ∩
          hypercylinder (hypercube 2 r) (hypercube 2 r) →
        s = vec2 0 0 := by
    intro s hs
    rw [mem_henonMapIII_inter_hypercylinder_iff] at hs
    obtain ⟨_, _, eq0, eq1⟩ := hs
    simp only [vec2_zero, vec2_one] at eq0 eq1
    refine ext_fin2 ?_ ?_ <;> simp only [vec2_zero, vec2_one] <;> nlinarith
  have hs0_zero : (ψ0 u0 : EuclideanSpace ℝ (Fin 2)) = vec2 0 0 :=
    h_unique _ (hunion.symm ▸ mem_iUnion.mpr ⟨0, hp0_mem⟩)
  have hs1_zero : (ψ1 u0 : EuclideanSpace ℝ (Fin 2)) = vec2 0 0 :=
    h_unique _ (hunion.symm ▸ mem_iUnion.mpr ⟨1, hp1_mem⟩)
  rw [hs0_zero] at hp0_mem
  rw [hs1_zero] at hp1_mem
  exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 4) ≠ 1)) hp0_mem hp1_mem

/-! ### Repaired Type-A Four-Slice Horseshoe Theorem for $0 \le c$ -/

private theorem exists_quadrant_solution {a₀ a₁ c r x y zv wv : ℝ}
    (hc : 0 < c) (hc_half : c / 2 < r)
    (hb0_1 : 0 < c ^ 2 / 4 + a₀ - (c + 2) * r)
    (hb1_1 : 0 < c ^ 2 / 4 + a₁ - (c + 2) * r)
    (hb0_2 : 0 ≤ r ^ 2 - 2 * (c + 1) * r - a₀)
    (hb1_2 : 0 ≤ r ^ 2 - 2 * (c + 1) * r - a₁)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hzv : |zv| ≤ r) (hwv : |wv| ≤ r)
    (i : Fin 4) :
    ∃ z w : ℝ, |z| ≤ r ∧ |w| ≤ r ∧
      a₀ - z ^ 2 - x + c * (z - w) = zv ∧
      a₁ - w ^ 2 - y - c * (z - w) = wv ∧
      0 < (quadrantSign i).1 * (z - c / 2) ∧
      0 < (quadrantSign i).2 * (w - c / 2) := by
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hx
  obtain ⟨hy_lo, hy_hi⟩ := abs_le.mp hy
  obtain ⟨hzv_lo, hzv_hi⟩ := abs_le.mp hzv
  obtain ⟨hwv_lo, hwv_hi⟩ := abs_le.mp hwv
  obtain ⟨hσ_sq, hτ_sq⟩ := quadrantSign_sq i
  obtain ⟨hσ_abs, hτ_abs⟩ := quadrantSign_abs i
  let P₀ : ℝ → ℝ := fun w ↦ c ^ 2 / 4 + a₀ - x - zv - c * w
  let P₁ : ℝ → ℝ := fun z ↦ c ^ 2 / 4 + a₁ - y - wv - c * z
  let g : ℝ → ℝ := fun w ↦ c / 2 + (quadrantSign i).1 * Real.sqrt (P₀ w)
  let h : ℝ → ℝ := fun z ↦ c / 2 + (quadrantSign i).2 * Real.sqrt (P₁ z)
  have hP₀_bounds : ∀ w : ℝ, -r ≤ w → w ≤ r →
      0 < P₀ w ∧ P₀ w ≤ (r - c / 2) ^ 2 := by
    intro w hw_lo hw_hi
    refine ⟨by dsimp [P₀]; nlinarith, by dsimp [P₀]; nlinarith⟩
  have hP₁_bounds : ∀ z : ℝ, -r ≤ z → z ≤ r →
      0 < P₁ z ∧ P₁ z ≤ (r - c / 2) ^ 2 := by
    intro z hz_lo hz_hi
    refine ⟨by dsimp [P₁]; nlinarith, by dsimp [P₁]; nlinarith⟩
  have hg_maps : ∀ w : ℝ, -r ≤ w → w ≤ r → -r ≤ g w ∧ g w ≤ r := by
    intro w hw_lo hw_hi
    obtain ⟨_, hp_hi⟩ := hP₀_bounds w hw_lo hw_hi
    have hsqrt_le : Real.sqrt (P₀ w) ≤ r - c / 2 :=
      (Real.sqrt_le_sqrt hp_hi).trans (by rw [Real.sqrt_sq (by linarith)])
    have hsqrt_nn : 0 ≤ Real.sqrt (P₀ w) := Real.sqrt_nonneg _
    dsimp [g]
    rcases eq_or_eq_neg_of_abs_eq hσ_abs with hσ1 | hσ1 <;> rw [hσ1] <;>
      exact ⟨by linarith, by linarith⟩
  have hh_maps : ∀ z : ℝ, -r ≤ z → z ≤ r → -r ≤ h z ∧ h z ≤ r := by
    intro z hz_lo hz_hi
    obtain ⟨_, hp_hi⟩ := hP₁_bounds z hz_lo hz_hi
    have hsqrt_le : Real.sqrt (P₁ z) ≤ r - c / 2 :=
      (Real.sqrt_le_sqrt hp_hi).trans (by rw [Real.sqrt_sq (by linarith)])
    have hsqrt_nn : 0 ≤ Real.sqrt (P₁ z) := Real.sqrt_nonneg _
    dsimp [h]
    rcases eq_or_eq_neg_of_abs_eq hτ_abs with hτ1 | hτ1 <;> rw [hτ1] <;>
      exact ⟨by linarith, by linarith⟩
  let φ : ℝ → ℝ := fun z ↦ g (h z) - z
  have hφ_cont : Continuous φ := by
    have hP₀_cont : Continuous P₀ :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have hP₁_cont : Continuous P₁ :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have hg_cont : Continuous g :=
      continuous_const.add (continuous_const.mul (Real.continuous_sqrt.comp hP₀_cont))
    have hh_cont : Continuous h :=
      continuous_const.add (continuous_const.mul (Real.continuous_sqrt.comp hP₁_cont))
    exact (hg_cont.comp hh_cont).sub continuous_id
  have hφ_neg : 0 ≤ φ (-r) := by
    obtain ⟨hh1, hh2⟩ := hh_maps (-r) (le_refl _) (by linarith)
    obtain ⟨hg1, _⟩ := hg_maps (h (-r)) hh1 hh2
    dsimp [φ]; linarith
  have hφ_pos : φ r ≤ 0 := by
    obtain ⟨hh1, hh2⟩ := hh_maps r (by linarith) (le_refl _)
    obtain ⟨_, hg2⟩ := hg_maps (h r) hh1 hh2
    dsimp [φ]; linarith
  have h0_mem : (0 : ℝ) ∈ Icc (φ r) (φ (-r)) := ⟨hφ_pos, hφ_neg⟩
  obtain ⟨z, hz_mem, hz_zero⟩ :=
    intermediate_value_Icc' (by linarith : -r ≤ r) hφ_cont.continuousOn h0_mem
  obtain ⟨hz_lo, hz_hi⟩ := hz_mem
  set w := h z
  obtain ⟨hw_lo, hw_hi⟩ := hh_maps z hz_lo hz_hi
  have hgz : g w = z := by dsimp [φ] at hz_zero; linarith
  obtain ⟨hP₀_pos, _⟩ := hP₀_bounds w hw_lo hw_hi
  obtain ⟨hP₁_pos, _⟩ := hP₁_bounds z hz_lo hz_hi
  refine ⟨z, w, abs_le.mpr ⟨hz_lo, hz_hi⟩, abs_le.mpr ⟨hw_lo, hw_hi⟩, ?_, ?_, ?_, ?_⟩
  · have hsq : (z - c / 2) ^ 2 = P₀ w := by
      have : z - c / 2 = (quadrantSign i).1 * Real.sqrt (P₀ w) := by dsimp [g] at hgz; linarith
      rw [this, mul_pow, hσ_sq, one_mul, Real.sq_sqrt hP₀_pos.le]
    dsimp [P₀] at hsq
    linarith
  · have hsq : (w - c / 2) ^ 2 = P₁ z := by
      have : w - c / 2 = (quadrantSign i).2 * Real.sqrt (P₁ z) := by dsimp [w, h]; ring
      rw [this, mul_pow, hτ_sq, one_mul, Real.sq_sqrt hP₁_pos.le]
    dsimp [P₁] at hsq
    linarith
  · have : z - c / 2 = (quadrantSign i).1 * Real.sqrt (P₀ w) := by dsimp [g] at hgz; linarith
    rw [this, ← mul_assoc, ← sq, hσ_sq, one_mul]
    exact Real.sqrt_pos.mpr hP₀_pos
  · have : w - c / 2 = (quadrantSign i).2 * Real.sqrt (P₁ z) := by dsimp [w, h]; ring
    rw [this, ← mul_assoc, ← sq, hτ_sq, one_mul]
    exact Real.sqrt_pos.mpr hP₁_pos

private theorem quartic_roots_card_le_four (c d₀ d₁ : ℝ) :
    let Q : Polynomial ℝ :=
      X ^ 4 + C (-2 * c) * X ^ 3 + C (2 * c ^ 2 - 2 * d₀) * X ^ 2 +
        C (2 * c * d₀) * X + C (d₀ ^ 2 - c ^ 2 * d₀ - c ^ 2 * d₁)
    Q ≠ 0 ∧ Q.natDegree ≤ 4 := by
  intro Q
  have hdeg : Q.natDegree ≤ 4 := by
    have h1 : (X ^ 4 : Polynomial ℝ).natDegree ≤ 4 := natDegree_X_pow_le 4
    have h2 : (C (-2 * c) * X ^ 3).natDegree ≤ 4 := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, zero_add]
      exact (natDegree_X_pow_le 3).trans (by decide : 3 ≤ 4)
    have h3 : (C (2 * c ^ 2 - 2 * d₀) * X ^ 2).natDegree ≤ 4 := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, zero_add]
      exact (natDegree_X_pow_le 2).trans (by decide : 2 ≤ 4)
    have h4 : (C (2 * c * d₀) * X).natDegree ≤ 4 := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, zero_add]
      exact natDegree_X_le.trans (by decide : 1 ≤ 4)
    have h5 : (C (d₀ ^ 2 - c ^ 2 * d₀ - c ^ 2 * d₁)).natDegree ≤ 4 := by
      rw [natDegree_C]; exact Nat.zero_le 4
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le
          ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)) h4)) h5)
  have hne : Q ≠ 0 := by
    intro h0
    have hc4 : Q.coeff 4 = 1 := by
      dsimp only [Q]
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      norm_num
    rw [h0, coeff_zero] at hc4
    exact zero_ne_one hc4
  exact ⟨hne, hdeg⟩

/-- Repaired Type-A four-slice horseshoe theorem: for $A_0 = (a_0 + a_1)/2 \ge -1$, $0 \le c$, and
$r = 2\sqrt{2}\,(1 + \sqrt{1 + A_0})$ satisfying the parabolic overshooting and undershooting
bounds, $f_{\mathrm{III}}$ maps every horizontal disk of $[-r, r]^2 \times [-r, r]^2$ across four
pairwise disjoint horizontal slices. -/
theorem henonMapIII_typeA_hasDisjointHorizontalSlices {a₀ a₁ c : ℝ}
    (hA₀ : -1 ≤ (a₀ + a₁) / 2)
    (hc : 0 ≤ c)
    (hb0_1 : 0 < c ^ 2 / 4 + a₀ - (c + 2) * typeARadius a₀ a₁)
    (hb1_1 : 0 < c ^ 2 / 4 + a₁ - (c + 2) * typeARadius a₀ a₁)
    (hb0_2 : 0 ≤ typeARadius a₀ a₁ ^ 2 - 2 * (c + 1) * typeARadius a₀ a₁ - a₀)
    (hb1_2 : 0 ≤ typeARadius a₀ a₁ ^ 2 - 2 * (c + 1) * typeARadius a₀ a₁ - a₁) :
    HasDisjointHorizontalSlices 4
      (split4_2_2 ∘ henonMapIII a₀ a₁ c ∘ split4_2_2.symm)
      (hypercube 2 (typeARadius a₀ a₁))
      (hypercube 2 (typeARadius a₀ a₁)) := by
  set r := typeARadius a₀ a₁
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · exact henonMapIII_zero_hasDisjointHorizontalSlices
      (by linarith) (by linarith) (by linarith) (by linarith)
  · have hr_gt2 : 2 < r := two_lt_typeARadius a₀ a₁
    have hc_half : c / 2 < r := by
      have hmul : 0 < 2 * r * (r - 2 * c) := by nlinarith
      have hpos : 0 < r - 2 * c := by nlinarith
      linarith
    rw [hasDisjointHorizontalSlices_iff]
    intro v hv
    obtain ⟨hv0, hv1⟩ := (mem_hypercube2_iff.mp hv).1, (mem_hypercube2_iff.mp hv).2
    let I_u := hypercube 2 r
    let I_s := hypercube 2 r
    have : CompactSpace I_u := isCompact_iff_compactSpace.mp (isCompact_hypercube 2 r)
    have : CompactSpace I_s := isCompact_iff_compactSpace.mp (isCompact_hypercube 2 r)
    have hex : ∀ (u : I_u) (i : Fin 4), ∃ s : I_s,
        a₀ - s.1 0 ^ 2 - u.1 0 + c * (s.1 0 - s.1 1) = v 0 ∧
        a₁ - s.1 1 ^ 2 - u.1 1 - c * (s.1 0 - s.1 1) = v 1 ∧
        0 < (quadrantSign i).1 * (s.1 0 - c / 2) ∧
        0 < (quadrantSign i).2 * (s.1 1 - c / 2) := by
      intro u i
      obtain ⟨hu0, hu1⟩ := (mem_hypercube2_iff.mp u.2).1, (mem_hypercube2_iff.mp u.2).2
      obtain ⟨z, w, hz, hw, eq0, eq1, hq1, hq2⟩ :=
        exists_quadrant_solution hc_pos hc_half hb0_1 hb1_1 hb0_2 hb1_2 hu0 hu1 hv0 hv1 i
      refine ⟨⟨vec2 z w, mem_hypercube2_iff.mpr ⟨by simpa using hz, by simpa using hw⟩⟩, ?_⟩
      simp [eq0, eq1, hq1, hq2]
    choose ψ hψ using hex
    have h_all_eq : ∀ (u : I_u) (s : EuclideanSpace ℝ (Fin 2)),
        a₀ - s 0 ^ 2 - u.1 0 + c * (s 0 - s 1) = v 0 →
        a₁ - s 1 ^ 2 - u.1 1 - c * (s 0 - s 1) = v 1 →
        ∃ i : Fin 4, s = (ψ u i).1 := by
      intro u s hs0 hs1
      let d₀ := a₀ - u.1 0 - v 0
      let d₁ := a₁ - u.1 1 - v 1
      let Q : Polynomial ℝ :=
        X ^ 4 + C (-2 * c) * X ^ 3 + C (2 * c ^ 2 - 2 * d₀) * X ^ 2 +
          C (2 * c * d₀) * X + C (d₀ ^ 2 - c ^ 2 * d₀ - c ^ 2 * d₁)
      obtain ⟨hQ_ne, hQ_deg⟩ := quartic_roots_card_le_four c d₀ d₁
      have h_eval : ∀ t : EuclideanSpace ℝ (Fin 2),
          a₀ - t 0 ^ 2 - u.1 0 + c * (t 0 - t 1) = v 0 →
          a₁ - t 1 ^ 2 - u.1 1 - c * (t 0 - t 1) = v 1 →
          t 0 ∈ Q.roots.toFinset := by
        intro t ht0 ht1
        rw [Multiset.mem_toFinset, mem_roots hQ_ne, IsRoot.def]
        dsimp only [Q]
        simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
        have hw : c * t 1 = d₀ + c * t 0 - t 0 ^ 2 := by dsimp [d₀]; linarith
        have hz : d₁ + c * t 1 - c * t 0 - t 1 ^ 2 = 0 := by dsimp [d₁]; linarith
        linear_combination -(d₀ + c * t 0 - t 0 ^ 2 + c * t 1 - c ^ 2) * hw - c ^ 2 * hz
      have h_w_det : ∀ t₁ t₂ : EuclideanSpace ℝ (Fin 2),
          a₀ - t₁ 0 ^ 2 - u.1 0 + c * (t₁ 0 - t₁ 1) = v 0 →
          a₀ - t₂ 0 ^ 2 - u.1 0 + c * (t₂ 0 - t₂ 1) = v 0 →
          t₁ 0 = t₂ 0 → t₁ = t₂ := by
        intro t₁ t₂ h1 h2 hz_eq
        refine ext_fin2 hz_eq ?_
        have hcw : c * (t₁ 1 - t₂ 1) = 0 := by rw [hz_eq] at h1; linarith
        rcases mul_eq_zero.mp hcw with hc0 | hw0
        · exact absurd hc0 hc_pos.ne'
        · linarith
      have hinj : Function.Injective (fun i : Fin 4 ↦ (ψ u i).1 0) := by
        intro i j hij_z
        by_contra hij
        have h_eq : (ψ u i).1 = (ψ u j).1 :=
          h_w_det _ _ (hψ u i).1 (hψ u j).1 hij_z
        rcases quadrantSign_ne hij with hσ | hτ
        · have hi1 := (hψ u i).2.2.1
          have hj1 := (hψ u j).2.2.1
          rw [h_eq, hσ] at hi1
          linarith
        · have hi2 := (hψ u i).2.2.2
          have hj2 := (hψ u j).2.2.2
          rw [h_eq, hτ] at hi2
          linarith
      have hsub : Finset.univ.image (fun i : Fin 4 ↦ (ψ u i).1 0) ⊆ Q.roots.toFinset := by
        intro z hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        exact h_eval (ψ u i).1 (hψ u i).1 (hψ u i).2.1
      have hcard_img : (Finset.univ.image (fun i : Fin 4 ↦ (ψ u i).1 0)).card = 4 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hcard_roots : Q.roots.toFinset.card ≤ 4 :=
        (Multiset.toFinset_card_le Q.roots).trans ((card_roots' Q).trans hQ_deg)
      have hfin_eq : Finset.univ.image (fun i : Fin 4 ↦ (ψ u i).1 0) = Q.roots.toFinset :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hs_mem : s 0 ∈ Finset.univ.image (fun i : Fin 4 ↦ (ψ u i).1 0) := by
        rw [hfin_eq]
        exact h_eval s hs0 hs1
      obtain ⟨i, _, hi_z⟩ := Finset.mem_image.mp hs_mem
      exact ⟨i, h_w_det s (ψ u i).1 hs0 (hψ u i).1 hi_z.symm⟩
    have hψ_cont : ∀ i : Fin 4, Continuous fun u : I_u ↦ ψ u i := by
      intro i
      let G : Set (I_u × I_s) :=
        {p | a₀ - p.2.1 0 ^ 2 - p.1.1 0 + c * (p.2.1 0 - p.2.1 1) = v 0} ∩
        {p | a₁ - p.2.1 1 ^ 2 - p.1.1 1 - c * (p.2.1 0 - p.2.1 1) = v 1} ∩
        ({p | 0 ≤ (quadrantSign i).1 * (p.2.1 0 - c / 2)} ∩
         {p | 0 ≤ (quadrantSign i).2 * (p.2.1 1 - c / 2)})
      have cu0 : Continuous fun p : I_u × I_s ↦ p.1.1 0 :=
        (continuous_coord 0).comp (continuous_subtype_val.comp continuous_fst)
      have cu1 : Continuous fun p : I_u × I_s ↦ p.1.1 1 :=
        (continuous_coord 1).comp (continuous_subtype_val.comp continuous_fst)
      have cs0 : Continuous fun p : I_u × I_s ↦ p.2.1 0 :=
        (continuous_coord 0).comp (continuous_subtype_val.comp continuous_snd)
      have cs1 : Continuous fun p : I_u × I_s ↦ p.2.1 1 :=
        (continuous_coord 1).comp (continuous_subtype_val.comp continuous_snd)
      have hG_closed : IsClosed G := by
        refine ((isClosed_eq ?_ continuous_const).inter
          (isClosed_eq ?_ continuous_const)).inter
          ((isClosed_le continuous_const ?_).inter (isClosed_le continuous_const ?_))
        · exact ((continuous_const.sub (cs0.pow 2)).sub cu0).add
            (continuous_const.mul (cs0.sub cs1))
        · exact ((continuous_const.sub (cs1.pow 2)).sub cu1).sub
            (continuous_const.mul (cs0.sub cs1))
        · exact continuous_const.mul (cs0.sub continuous_const)
        · exact continuous_const.mul (cs1.sub continuous_const)
      refine continuous_of_isClosed_graph hG_closed fun u s ↦ ⟨?_, ?_⟩
      · rintro ⟨⟨eq0, eq1⟩, hq1, hq2⟩
        simp only [mem_ofPred_eq] at eq0 eq1 hq1 hq2
        obtain ⟨j, hj⟩ := h_all_eq u s.1 eq0 eq1
        have hij : j = i := by
          by_contra hji
          rcases quadrantSign_ne hji with hσ | hτ
          · have hj1 := (hψ u j).2.2.1
            rw [← hj, hσ] at hj1
            linarith
          · have hj2 := (hψ u j).2.2.2
            rw [← hj, hτ] at hj2
            linarith
        subst hij
        exact Subtype.ext hj
      · rintro rfl
        exact ⟨⟨(hψ u i).1, (hψ u i).2.1⟩, (hψ u i).2.2.1.le, (hψ u i).2.2.2.le⟩
    let hSlice : Fin 4 → Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ {p ∈ hypercylinder I_u I_s |
        ∃ hu : p.1 ∈ I_u, p.2 = (ψ ⟨p.1, hu⟩ i : EuclideanSpace ℝ (Fin 2))}
    refine ⟨hSlice, ?_, ?_, ?_⟩
    · intro i
      exact isHorizontalSlice_iff.mpr ⟨fun u ↦ ψ u i, hψ_cont i, rfl⟩
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨u, s⟩ ⟨_, hu, hs_i⟩ ⟨_, _, hs_j⟩
      have heq : (ψ ⟨u, hu⟩ i).1 = (ψ ⟨u, hu⟩ j).1 := hs_i.symm.trans hs_j
      rcases quadrantSign_ne hij with hσ | hτ
      · have hi1 := (hψ ⟨u, hu⟩ i).2.2.1
        have hj1 := (hψ ⟨u, hu⟩ j).2.2.1
        rw [heq, hσ] at hi1
        linarith
      · have hi2 := (hψ ⟨u, hu⟩ i).2.2.2
        have hj2 := (hψ ⟨u, hu⟩ j).2.2.2
        rw [heq, hτ] at hi2
        linarith
    · ext ⟨u, s⟩
      rw [mem_henonMapIII_inter_hypercylinder_iff, mem_iUnion]
      constructor
      · rintro ⟨hu, hs, eq0, eq1⟩
        obtain ⟨i, hi⟩ := h_all_eq ⟨u, hu⟩ s eq0 eq1
        exact ⟨i, mem_hypercylinder_iff.mpr ⟨hu, hs⟩, hu, hi⟩
      · rintro ⟨i, _, hu', hs_eq⟩
        dsimp only at hu' hs_eq ⊢
        rw [hs_eq]
        exact ⟨hu', (ψ ⟨u, hu'⟩ i).2, (hψ ⟨u, hu'⟩ i).1, (hψ ⟨u, hu'⟩ i).2.1⟩

/-! ### Non-Degenerate Asymmetric Coupled Witness -/

/-- Concrete asymmetric positive-coupling witness $(a_0, a_1, c) = (100, 98, 1)$ satisfying all
hypotheses of `henonMapIII_typeA_hasDisjointHorizontalSlices` simultaneously. -/
theorem typeA_witness_100_98_1 :
    let a₀ : ℝ := 100
    let a₁ : ℝ := 98
    let c : ℝ := 1
    let r : ℝ := typeARadius a₀ a₁
    a₀ ≠ a₁ ∧ 0 < c ∧
    -1 ≤ (a₀ + a₁) / 2 ∧
    0 < c ^ 2 / 4 + a₀ - (c + 2) * r ∧
    0 < c ^ 2 / 4 + a₁ - (c + 2) * r ∧
    0 ≤ r ^ 2 - 2 * (c + 1) * r - a₀ ∧
    0 ≤ r ^ 2 - 2 * (c + 1) * r - a₁ ∧
    HasDisjointHorizontalSlices 4
      (split4_2_2 ∘ henonMapIII a₀ a₁ c ∘ split4_2_2.symm)
      (hypercube 2 r) (hypercube 2 r) := by
  dsimp only
  have hr_eq : typeARadius 100 98 = 22 * Real.sqrt 2 := by
    rw [typeARadius_def]
    have h100 : (1 : ℝ) + (100 + 98) / 2 = 10 ^ 2 := by norm_num
    rw [h100, Real.sqrt_sq (by norm_num)]
    ring
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_hi : Real.sqrt 2 < 29 / 20 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 29 / 20)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2_lo : (7 : ℝ) / 5 < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hA₀ : (-1 : ℝ) ≤ (100 + 98) / 2 := by norm_num
  have hb0_1 : 0 < (1 : ℝ) ^ 2 / 4 + 100 - (1 + 2) * typeARadius 100 98 := by
    rw [hr_eq]; linarith
  have hb1_1 : 0 < (1 : ℝ) ^ 2 / 4 + 98 - (1 + 2) * typeARadius 100 98 := by
    rw [hr_eq]; linarith
  have hb0_2 : 0 ≤ typeARadius 100 98 ^ 2 - 2 * (1 + 1) * typeARadius 100 98 - 100 := by
    rw [hr_eq]; nlinarith
  have hb1_2 : 0 ≤ typeARadius 100 98 ^ 2 - 2 * (1 + 1) * typeARadius 100 98 - 98 := by
    rw [hr_eq]; nlinarith
  exact ⟨by norm_num, by norm_num, hA₀, hb0_1, hb1_1, hb0_2, hb1_2,
    henonMapIII_typeA_hasDisjointHorizontalSlices hA₀ (by norm_num) hb0_1 hb1_1 hb0_2 hb1_2⟩

/-- In the Type-A parameter regime with $0 \le c$, the intersection $f_{\mathrm{III}}(R) \cap R$
decomposes into four pairwise disjoint horizontal slabs of $R = [-r, r]^4$. -/
theorem henonMapIII_typeA_disjoint_horizontalSlabs {a₀ a₁ c : ℝ}
    (hA₀ : -1 ≤ (a₀ + a₁) / 2) (hc : 0 ≤ c)
    (hb0_1 : 0 < c ^ 2 / 4 + a₀ - (c + 2) * typeARadius a₀ a₁)
    (hb1_1 : 0 < c ^ 2 / 4 + a₁ - (c + 2) * typeARadius a₀ a₁)
    (hb0_2 : 0 ≤ typeARadius a₀ a₁ ^ 2 - 2 * (c + 1) * typeARadius a₀ a₁ - a₀)
    (hb1_2 : 0 ≤ typeARadius a₀ a₁ ^ 2 - 2 * (c + 1) * typeARadius a₀ a₁ - a₁) :
    let f := henonMapIIIHomeomorph a₀ a₁ c
    let R := hypercube 4 (typeARadius a₀ a₁)
    ∃ H : Fin 4 → Set (EuclideanSpace ℝ (Fin 4)),
      (∀ i : Fin 4, IsHorizontalSlab (hypercube 2 (typeARadius a₀ a₁))
        (hypercube 2 (typeARadius a₀ a₁)) (split4_2_2 '' H i)) ∧
      Pairwise (Disjoint on H) ∧
      f '' R ∩ R = ⋃ i : Fin 4, H i := by
  have hr : 0 < typeARadius a₀ a₁ := typeARadius_pos a₀ a₁
  refine exists_disjoint_horizontalSlabs_of_split split4_2_2
    (henonMapIIIHomeomorph a₀ a₁ c) (split4_2_2_image_hypercube _)
    (isTopologicalDisk_hypercube hr) (isTopologicalDisk_hypercube hr) ?_
  have hfn : ⇑(split4_2_2.symm.trans ((henonMapIIIHomeomorph a₀ a₁ c).trans split4_2_2)) =
      split4_2_2 ∘ henonMapIII a₀ a₁ c ∘ split4_2_2.symm := by
    funext q; simp
  rw [hfn]
  exact henonMapIII_typeA_hasDisjointHorizontalSlices hA₀ hc hb0_1 hb1_1 hb0_2 hb1_2

/-- In the Type-A parameter regime with $0 \le c$, the four-dimensional coupled symplectic Hénon
homeomorphism $f_{\mathrm{III}}$ admits a nonempty compact invariant set
$\Lambda \subseteq \bigcap_{k \in \mathbb{Z}} f_{\mathrm{III}}^k([-r, r]^4)$ on which
$f_{\mathrm{III}}|_{\Lambda}$ is semi-conjugate to the full shift on four symbols. -/
theorem henonMapIII_typeA_semiconj_fourShift {a₀ a₁ c : ℝ}
    (hA₀ : -1 ≤ (a₀ + a₁) / 2) (hc : 0 ≤ c)
    (hb0_1 : 0 < c ^ 2 / 4 + a₀ - (c + 2) * typeARadius a₀ a₁)
    (hb1_1 : 0 < c ^ 2 / 4 + a₁ - (c + 2) * typeARadius a₀ a₁)
    (hb0_2 : 0 ≤ typeARadius a₀ a₁ ^ 2 - 2 * (c + 1) * typeARadius a₀ a₁ - a₀)
    (hb1_2 : 0 ≤ typeARadius a₀ a₁ ^ 2 - 2 * (c + 1) * typeARadius a₀ a₁ - a₁) :
    let f := henonMapIIIHomeomorph a₀ a₁ c
    let R := hypercube 4 (typeARadius a₀ a₁)
    ∃ (Λ : Set (EuclideanSpace ℝ (Fin 4))) (hmaps : MapsTo f Λ Λ),
      Λ.Nonempty ∧ IsCompact Λ ∧ f '' Λ = Λ ∧
      Λ ⊆ (⋂ k : ℤ, ⇑(f ^ k) '' R) ∧
      Dynamics.IsTopologicalFactor
        (SymbolicDynamics.FullShift.shift (A := Fin 4) (1 : ℤ))
        (hmaps.restrict f Λ Λ) := by
  have hr : 0 < typeARadius a₀ a₁ := typeARadius_pos a₀ a₁
  refine exists_invariant_semiconj_fullShift_of_split split4_2_2
    (henonMapIIIHomeomorph a₀ a₁ c) (split4_2_2_image_hypercube _)
    (isTopologicalDisk_hypercube hr) (isTopologicalDisk_hypercube hr) ?_
  have hfn : ⇑(split4_2_2.symm.trans ((henonMapIIIHomeomorph a₀ a₁ c).trans split4_2_2)) =
      split4_2_2 ∘ henonMapIII a₀ a₁ c ∘ split4_2_2.symm := by
    funext q; simp
  rw [hfn]
  exact henonMapIII_typeA_hasDisjointHorizontalSlices hA₀ hc hb0_1 hb1_1 hb0_2 hb1_2

end Papers.arxiv_2509_08251
