module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imre Bárány and Jeck Lim, "Balancing games on unbounded sets", arXiv:2512.03273 (2025-12-02),
https://arxiv.org/abs/2512.03273. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_03273.VClosedSupport

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Planar Unbounded $V$-Closed Zonotope Inclusion (`arXiv:2512.03273`, Section 3)

Formalizes `\label{cl:UW}` and the unbounded planar (`n = 2`) case of `\label{th:vclos}` from
Section 3 of Imre Bárány and Jeck Lim, *"Balancing games on unbounded sets"* (`arXiv:2512.03273`),
together with planar coordinate-orientation and slope-ordering helpers shared with
`Papers.arxiv_2512_03273.VClosedPlanar`.

## Main declarations

- `Papers.arxiv_2512_03273.reflectX`, `Papers.arxiv_2512_03273.orientedEquiv`,
  `Papers.arxiv_2512_03273.reflectX_transport`.
- `Papers.arxiv_2512_03273.order_finset_by_ratio`,
  `Papers.arxiv_2512_03273.linear_dep_contra_of_cross`.
- `Papers.arxiv_2512_03273.claim_UW_unbounded_planar`.
- `Papers.arxiv_2512_03273.zonotope_subset_of_unbounded_oriented`.

## Source correspondence

Formalizes Section 3, `\label{cl:UW}` and the unbounded planar case of `\label{th:vclos}` of
`main.tex` (`arXiv:2512.03273`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03273

open Function Set Finset Filter Topology
open scoped Pointwise RealInnerProductSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

section PlanarHelpers

private lemma inner_fin2 (x y : E2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private def det2 (x y : E2) : ℝ := x 0 * y 1 - x 1 * y 0

private lemma norm_sq_fin2 (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2, sq, sq]

private lemma fin2_sum_apply {ι : Type*} (s : Finset ι) (f : ι → E2) (k : Fin 2) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by rw [WithLp.ofLp_sum, Finset.sum_apply]

private lemma inner_perp (v y : E2) : ⟪!₂[v 1, -v 0], y⟫ = v 1 * y 0 - v 0 * y 1 := by
  simp [inner_fin2]; ring

/-- Horizontal reflection `(x, y) ↦ (-x, y)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def reflectX : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[-p 0, p 1]
  map_add' p q := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c p := by ext i; fin_cases i <;> simp
  invFun p := !₂[-p 0, p 1]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_fin2, norm_sq_fin2]; simp

@[simp] theorem reflectX_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : reflectX p 0 = -p 0 := by rfl
@[simp] theorem reflectX_apply_one (p : EuclideanSpace ℝ (Fin 2)) : reflectX p 1 = p 1 := by rfl

theorem inner_reflectX (p q : EuclideanSpace ℝ (Fin 2)) : ⟪reflectX p, reflectX q⟫ = ⟪p, q⟫ := by
  simp [inner_fin2]

/-- Planar change of coordinates sending `(1, 0)` to `(-a 1, a 0)` and `(0, 1)` to `u`. -/
noncomputable def orientedEquiv (a u : EuclideanSpace ℝ (Fin 2)) (hau : ⟪a, u⟫ < 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let Δ : ℝ := -⟪a, u⟫
  { toFun := fun w ↦ w 0 • !₂[-a 1, a 0] + w 1 • u
    map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, add_smul]; abel
    map_smul' := fun _ _ ↦ by
      simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]
    invFun := fun z ↦ !₂[(z 0 * u 1 - z 1 * u 0) / Δ, (-⟪a, z⟫) / Δ]
    left_inv := fun _ ↦ by
      have hΔ : Δ = -(a 0 * u 0 + a 1 * u 1) := by simp [Δ, inner_fin2]
      ext i; fin_cases i <;>
        (simp [PiLp.add_apply, PiLp.smul_apply, inner_fin2]
         field_simp [show Δ ≠ 0 by linarith]; rw [hΔ]; ring)
    right_inv := fun _ ↦ by
      have hΔ : Δ = -(a 0 * u 0 + a 1 * u 1) := by simp [Δ, inner_fin2]
      ext i; fin_cases i <;>
        (simp [PiLp.add_apply, PiLp.smul_apply, inner_fin2]
         field_simp [show Δ ≠ 0 by linarith]; rw [hΔ]; ring) }

theorem orientedEquiv_symm_apply_one (a u : EuclideanSpace ℝ (Fin 2)) (hau : ⟪a, u⟫ < 0)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ((orientedEquiv a u hau).symm z) 1 = (-⟪a, z⟫) / (-⟪a, u⟫) := by rfl

theorem orientedEquiv_symm_u (a u : EuclideanSpace ℝ (Fin 2)) (hau : ⟪a, u⟫ < 0) :
    (orientedEquiv a u hau).symm u = !₂[0, 1] := by
  apply (orientedEquiv a u hau).injective; rw [LinearEquiv.apply_symm_apply]; symm
  change (!₂[0, 1] : E2) 0 • !₂[-a 1, a 0] + (!₂[0, 1] : E2) 1 • u = u; simp

/-- Sort a `Finset` in `EuclideanSpace ℝ (Fin 2)` injectively by a strictly increasing key `key`.
-/
theorem order_finset_by_ratio {V : Finset (EuclideanSpace ℝ (Fin 2))}
    (key : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hkey_inj : ∀ u ∈ V, ∀ v ∈ V, key u = key v → u ≠ v → False) :
    ∃ (k : ℕ) (v : Fin k → EuclideanSpace ℝ (Fin 2)),
      (∀ i, v i ∈ V) ∧ (∀ w ∈ V, ∃ i, v i = w) ∧
      Function.Injective v ∧ (∀ i j : Fin k, i < j → key (v i) < key (v j)) := by
  classical
  let s : Finset ℝ := V.image key; let emb : Fin s.card ↪o ℝ := s.orderEmbOfFin rfl
  have hex : ∀ i : Fin s.card, ∃ w ∈ V, key w = emb i := fun i ↦
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem s rfl i)
  let v : Fin s.card → E2 := fun i ↦ Classical.choose (hex i)
  refine ⟨s.card, v, fun i ↦ (Classical.choose_spec (hex i)).1, fun w hw ↦ ?_,
    fun i j hij ↦ emb.injective (by
      rw [← (Classical.choose_spec (hex i)).2, ← (Classical.choose_spec (hex j)).2]
      exact congrArg key hij),
    fun i j hij ↦ by
      rw [(Classical.choose_spec (hex i)).2, (Classical.choose_spec (hex j)).2]
      exact emb.strictMono hij⟩
  have hs_mem : key w ∈ (s : Set ℝ) := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw)
  rw [← Finset.range_orderEmbOfFin s rfl] at hs_mem; obtain ⟨i, hi⟩ := hs_mem
  exact ⟨i, by_contra fun hne ↦ hkey_inj (v i) (Classical.choose_spec (hex i)).1 w hw
    ((Classical.choose_spec (hex i)).2.trans hi) hne⟩

/-- Contradiction from a nontrivial linear dependence between two distinct elements of a
non-parallel `Finset`. -/
theorem linear_dep_contra_of_cross {V : Finset (EuclideanSpace ℝ (Fin 2))}
    (hV : IsNonParallel (V : Set (EuclideanSpace ℝ (Fin 2))))
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ V) (hv : v ∈ V) (hne : u ≠ v)
    (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (hsum : c₁ • u + c₂ • v = 0) : False := by
  have hli := (isNonParallel_iff.mp hV).2 u hu v hv hne; rw [Fintype.linearIndependent_iff] at hli
  exact hc₁ (hli ![c₁, c₂] (by rw [Fin.sum_univ_two]; exact hsum) 0)

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (k : ℕ) (f : Fin (2 * k) → M) :
    ∑ m : Fin (2 * k), f m = ∑ i : Fin k, (f ⟨2 * i.1, by omega⟩ + f ⟨2 * i.1 + 1, by omega⟩) := by
  let e : Fin k × Fin 2 ≃ Fin (2 * k) :=
    ⟨fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩, fun m ↦ (⟨m.1 / 2, by omega⟩, ⟨m.1 % 2, by omega⟩),
     fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> dsimp <;> omega, fun ⟨_, _⟩ ↦ by ext; dsimp; omega⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fin.sum_univ_two]; congr 1

/-- Transport planar oriented `IsNonParallel` and `IsVClosed` hypotheses under `reflectX`. -/
theorem reflectX_transport {V : Finset (EuclideanSpace ℝ (Fin 2))}
    (hV : IsNonParallel (V : Set (EuclideanSpace ℝ (Fin 2))))
    {T : Set (EuclideanSpace ℝ (Fin 2))} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set (EuclideanSpace ℝ (Fin 2))) T)
    (h0C : (0 : EuclideanSpace ℝ (Fin 2)) ∈ _root_.closure (convexHull ℝ T))
    (hCy_nonneg : ∀ y ∈ _root_.closure (convexHull ℝ T), 0 ≤ y 1)
    (hext : ((_root_.closure (convexHull ℝ T)).extremePoints ℝ).Nonempty) :
    let rc := reflectX.toContinuousLinearEquiv
    _root_.closure (convexHull ℝ (rc '' T)) = rc '' _root_.closure (convexHull ℝ T) ∧
    IsClosed (rc '' T) ∧
    IsVClosed ((V.image rc : Finset (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) (rc '' T) ∧
    IsNonParallel ((V.image rc : Finset (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ _root_.closure (convexHull ℝ (rc '' T)) ∧
    (∀ y ∈ _root_.closure (convexHull ℝ (rc '' T)), 0 ≤ y 1) ∧
    ((_root_.closure (convexHull ℝ (rc '' T))).extremePoints ℝ).Nonempty := by
  let rc := reflectX.toContinuousLinearEquiv; have hC' := closure_convexHull_image_equiv rc T
  exact ⟨hC', rc.toHomeomorph.isClosed_image.mpr hTc,
    by rw [Finset.coe_image]; exact hT.linearMap_image rc.toLinearMap,
    by rw [Finset.coe_image]; exact hV.image_linearEquiv rc.toLinearEquiv,
    by rw [hC']; exact ⟨0, h0C, map_zero _⟩,
    by rw [hC']; rintro _ ⟨y, hy, rfl⟩; exact hCy_nonneg y hy,
    by rw [hC', ← image_extremePoints rc _]; exact hext.image rc⟩

end PlanarHelpers

/-! ### Claim `cl:UW` and unbounded planar case -/

section PlanarUnbounded

private lemma exists_greedy_prefix_le_snd {m : ℕ} (w : Fin m → E2)
    (hw_nonneg : ∀ i, 0 ≤ w i 0 ∧ 0 ≤ w i 1)
    (hw_mono : ∀ i j : Fin m, i ≤ j → det2 (w i) (w j) ≥ 0)
    (α : Fin m → ℝ) (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1)
    {x₀ : ℝ} (hx₀_pos : 0 < x₀) (hx₀_le : x₀ ≤ ∑ i : Fin m, α i * w i 0) :
    ∃ (i : Fin m) (θ : ℝ), 0 ≤ θ ∧ θ ≤ 1 ∧
      let zStar : E2 := (∑ j with j < i, w j) + θ • w i
      zStar 0 = x₀ ∧ zStar 1 ≤ (∑ j : Fin m, α j • w j) 1 := by
  classical
  have hm_pos : 0 < m := by_contra fun hm0 ↦ by
    have hm_zero : m = 0 := by omega
    subst hm_zero; simp at hx₀_le; linarith
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ x₀ ≤ ∑ j with j ≤ i, w j 0
  have hS_ne : S.Nonempty := by
    let last : Fin m := ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
    refine ⟨last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [show (Finset.univ.filter fun j : Fin m ↦ j ≤ last) = Finset.univ by
      ext j; simp [last, Fin.le_def, Nat.le_sub_one_iff_lt hm_pos]]
    exact hx₀_le.trans (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (hw_nonneg j).1 (hα j).2)
  let i : Fin m := S.min' hS_ne
  have hi_ge : x₀ ≤ ∑ j with j ≤ i, w j 0 := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
  have hi_lt : ∑ j with j < i, w j 0 < x₀ := by
    by_cases hi0 : i.1 = 0
    · rw [show (Finset.univ.filter fun j : Fin m ↦ j < i) = ∅ by ext j; simp [Fin.lt_def, hi0],
        Finset.sum_empty]; exact hx₀_pos
    · let ip : Fin m := ⟨i.1 - 1, by omega⟩
      rw [show (Finset.univ.filter fun j : Fin m ↦ j < i) =
          Finset.univ.filter fun j : Fin m ↦ j ≤ ip by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, ip]
        omega]
      exact by_contra fun hnot ↦ (not_le_of_gt (show ip < i by simp [ip, Fin.lt_def]; omega))
        (S.min'_le ip (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hnot⟩))
  have hi_split : (∑ j with j ≤ i, w j 0) = (∑ j with j < i, w j 0) + w i 0 := by
    rw [show (Finset.univ.filter fun j : Fin m ↦ j ≤ i) =
        insert i (Finset.univ.filter fun j : Fin m ↦ j < i) by
      ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_iff_eq_or_lt, Finset.sum_insert (by simp)]; ring
  have hwi0_pos : 0 < w i 0 := by linarith
  let θ : ℝ := (x₀ - ∑ j with j < i, w j 0) / w i 0
  refine ⟨i, θ, div_nonneg (sub_nonneg.mpr hi_lt.le) hwi0_pos.le,
    (div_le_one hwi0_pos).mpr (by linarith), ?_⟩; dsimp only
  have hz0 : ((∑ j with j < i, w j) + θ • w i) 0 = x₀ := by
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fin2_sum_apply]
    dsimp only [θ]; rw [div_mul_cancel₀ _ hwi0_pos.ne']; ring
  refine ⟨hz0, ?_⟩
  let αStar : Fin m → ℝ := fun j ↦ if j < i then 1 else if j = i then θ else 0
  have hzStar_eq : (∑ j with j < i, w j) + θ • w i = ∑ j : Fin m, αStar j • w j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ j < i)]
    have h1 : ∑ j with j < i, αStar j • w j = ∑ j with j < i, w j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [αStar, (Finset.mem_filter.mp hj).2]
    have h2 : ∑ j with ¬ j < i, αStar j • w j = θ • w i := by
      rw [Finset.sum_congr rfl fun j hj ↦ show αStar j • w j = if j = i then θ • w i else 0 by
        by_cases hji : j = i
        · subst hji; simp [αStar]
        · simp [αStar, (Finset.mem_filter.mp hj).2, hji], Finset.sum_ite_eq']; simp
    rw [h1, h2]
  rw [hzStar_eq]
  have hdet_sum : w i 0 * ((∑ j : Fin m, α j • w j) 1 - (∑ j : Fin m, αStar j • w j) 1) -
      w i 1 * ((∑ j : Fin m, α j • w j) 0 - (∑ j : Fin m, αStar j • w j) 0) =
      ∑ j : Fin m, (α j - αStar j) * det2 (w i) (w j) := by
    simp only [fin2_sum_apply, PiLp.smul_apply, smul_eq_mul, det2]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdet_nn : 0 ≤ ∑ j : Fin m, (α j - αStar j) * det2 (w i) (w j) :=
    Finset.sum_nonneg fun j _ ↦ by
      rcases lt_trichotomy j i with hji | rfl | hij
      · exact mul_nonneg_of_nonpos_of_nonpos
          (by dsimp [αStar]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hji h]; linarith [(hα j).2])
          (by have h := hw_mono j i hji.le; simp only [det2] at h ⊢; linarith)
      · dsimp only [det2]; ring_nf; norm_num
      · exact mul_nonneg (by
          dsimp only [αStar]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hij.le),
            ite_eq_right_iff.mpr fun h ↦ absurd h hij.ne']; linarith [(hα j).1])
          (hw_mono i j hij.le)
  have hx_diff : 0 ≤ (∑ j : Fin m, α j • w j) 0 - (∑ j : Fin m, αStar j • w j) 0 := by
    rw [← hzStar_eq, hz0]; simp only [fin2_sum_apply, PiLp.smul_apply, smul_eq_mul]; linarith
  linarith [nonneg_of_mul_nonneg_right
    (show 0 ≤ w i 0 * ((∑ j : Fin m, α j • w j) 1 - (∑ j : Fin m, αStar j • w j) 1) by
      have hwi1 : 0 ≤ w i 1 := (hw_nonneg i).2; nlinarith) hwi0_pos]

private lemma det2_pos_of_div_lt {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (h : a / b < c / d) : a * d < c * b := by
  have h1 := mul_lt_mul_of_pos_right h (mul_pos hb hd)
  rwa [show a / b * (b * d) = a * d by field_simp [hb.ne'],
    show c / d * (b * d) = c * b by field_simp [hd.ne']] at h1

private lemma exists_supportingSegment_of_mem_VPos {V T : Set E2} (hTc : IsClosed T)
    (hT : IsVClosed V T) (h0C : (0 : E2) ∈ _root_.closure (convexHull ℝ T))
    (hCy_nonneg : ∀ y ∈ _root_.closure (convexHull ℝ T), 0 ≤ y 1)
    (hCy_zero : ∀ y ∈ _root_.closure (convexHull ℝ T), y 1 = 0 → y = 0)
    (hext : ((_root_.closure (convexHull ℝ T)).extremePoints ℝ).Nonempty)
    (hrec_y : !₂[0, 1] ∈ Set.recessionCone ℝ (_root_.closure (convexHull ℝ T)))
    {v : E2} (hv : v ∈ V) (hv_not_rec : v ∉ Set.recessionCone ℝ (_root_.closure (convexHull ℝ T)))
    (hvx : 0 < v 0) (hvy : 0 < v 1) :
    ∃ b c : E2, ∃ β : ℝ,
      b ∈ _root_.closure (convexHull ℝ T) ∧ c ∈ _root_.closure (convexHull ℝ T) ∧
      (∀ y ∈ _root_.closure (convexHull ℝ T), ⟪!₂[v 1, -v 0], y⟫ ≤ ⟪!₂[v 1, -v 0], b⟫) ∧
      ⟪!₂[v 1, -v 0], c⟫ = ⟪!₂[v 1, -v 0], b⟫ ∧ 1 ≤ β ∧ c - b = β • v := by
  let C : Set E2 := _root_.closure (convexHull ℝ T)
  have hv0 : v ≠ 0 := fun h ↦ by have h0 := congrArg (· 0) h; simp at h0; linarith
  have hnv : -v ∉ Set.recessionCone ℝ C := fun hm ↦ by
    have hnn := hCy_nonneg (-v) (by simpa using Set.mem_recessionCone.mp hm 0 h0C 1 zero_le_one)
    simp only [PiLp.neg_apply] at hnn; linarith
  refine exists_supportingSegment_of_normal hTc hT hext hv hv0 hv_not_rec hnv ?_
  let φ : StrongDual ℝ E2 := InnerProductSpace.toDual ℝ E2 !₂[v 1, -v 0]
  obtain ⟨p₀, hp₀C, hp₀_max⟩ :=
    exists_isMaxOn_of_recessionCone_lt_zero (convex_convexHull ℝ T).closure isClosed_closure h0C φ
      fun r hr hr0 ↦ by
        rw [InnerProductSpace.toDual_apply_apply, inner_perp]
        have hrC : r ∈ C := by simpa using Set.mem_recessionCone.mp hr 0 h0C 1 zero_le_one
        have hry : 0 < r 1 := lt_of_le_of_ne (hCy_nonneg r hrC) fun h ↦ hr0 (hCy_zero r hrC h.symm)
        by_contra hge; have hnr : 0 ≤ v 1 * r 0 - v 0 * r 1 := by linarith
        have hrx : 0 < r 0 := by nlinarith
        rw [show v = (v 0 / r 0) • r + ((v 1 * r 0 - v 0 * r 1) / r 0) • !₂[0, 1] by
          ext i; fin_cases i
          · simp [PiLp.add_apply, PiLp.smul_apply, div_mul_cancel₀ _ hrx.ne']
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
              Matrix.cons_val_zero, Fin.mk_one, Fin.isValue]; field_simp [hrx.ne']; ring]
          at hv_not_rec
        exact hv_not_rec ((Set.recessionCone ℝ C).add_mem
          (PointedCone.smul_mem _ (div_nonneg hvx.le hrx.le) hr)
          (PointedCone.smul_mem _ (div_nonneg hnr hrx.le) hrec_y))
  exact ⟨p₀, hp₀C, fun y hy ↦ by simpa [φ, InnerProductSpace.toDual_apply_apply] using hp₀_max y hy⟩

private lemma fin_filter_lt_succ {m n : ℕ} (hn : n < m) :
    (Finset.univ.filter fun j : Fin m ↦ j.1 < n + 1) =
      insert ⟨n, hn⟩ (Finset.univ.filter fun j : Fin m ↦ j.1 < n) := by
  ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
  omega

private lemma finset_eq_univ_image {α : Type*} [DecidableEq α] {V : Finset α} {k : ℕ}
    {v : Fin k → α} (hmem : ∀ i, v i ∈ V) (hsurj : ∀ w ∈ V, ∃ i, v i = w) :
    V = Finset.univ.image v := by
  ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨hsurj w, fun ⟨i, hi⟩ ↦ hi ▸ hmem i⟩

private lemma exists_half_W_of_VPos {V : Finset E2} {T : Set E2}
    (hTc : IsClosed T) (hT : IsVClosed (V : Set E2) T) (hV : IsNonParallel (V : Set E2))
    (h0C : (0 : E2) ∈ _root_.closure (convexHull ℝ T))
    (hCy_nonneg : ∀ y ∈ _root_.closure (convexHull ℝ T), 0 ≤ y 1)
    (hCy_zero : ∀ y ∈ _root_.closure (convexHull ℝ T), y 1 = 0 → y = 0)
    (hext : ((_root_.closure (convexHull ℝ T)).extremePoints ℝ).Nonempty)
    (hrec_y : !₂[0, 1] ∈ Set.recessionCone ℝ (_root_.closure (convexHull ℝ T)))
    (VPos : Finset E2) (hVPos_sub : VPos ⊆ V)
    (hVPos_rec : ∀ v ∈ VPos, v ∉ Set.recessionCone ℝ (_root_.closure (convexHull ℝ T)))
    (hVPos_xy : ∀ v ∈ VPos, 0 < v 0 ∧ 0 < v 1) :
    ∃ (k : ℕ) (WPos : Fin (2 * k) → E2) (DPos : Set E2), DPos ⊆ _root_.closure (convexHull ℝ T) ∧
      Convex.zonotope VPos id ⊆ Convex.zonotope Finset.univ WPos ∧
      (∀ z ∈ Convex.zonotope Finset.univ WPos, 0 ≤ z 0 ∧ 0 ≤ z 1) ∧
      (∀ z ∈ Convex.zonotope Finset.univ WPos, ∀ x₀ : ℝ, 0 ≤ x₀ → x₀ ≤ z 0 →
        ∃ zStar ∈ convexHull ℝ DPos, zStar 0 = x₀ ∧ zStar 1 ≤ z 1) := by
  classical
  let C : Set E2 := _root_.closure (convexHull ℝ T)
  obtain ⟨k, vPos, hvPos_mem, hvPos_surj, hvPos_inj, hslope⟩ :=
    order_finset_by_ratio (fun v ↦ v 1 / v 0) fun u hu v hv heq hne ↦ by
      have hv0 : v 0 ≠ 0 := (hVPos_xy v hv).1.ne'
      have hcross : v 0 * u 1 - u 0 * v 1 = 0 := by
        have h := congrArg (· * (u 0 * v 0)) heq; field_simp [(hVPos_xy u hu).1.ne', hv0] at h
        linarith
      refine linear_dep_contra_of_cross hV (hVPos_sub hu) (hVPos_sub hv) hne (v 0) (-u 0) hv0 ?_
      ext idx; fin_cases idx <;> simp [PiLp.add_apply, PiLp.smul_apply] <;> linarith
  choose bPos cPos βPos hseg using fun i : Fin k ↦
    exists_supportingSegment_of_mem_VPos hTc hT h0C hCy_nonneg hCy_zero hext hrec_y
      (hVPos_sub (hvPos_mem i)) (hVPos_rec _ (hvPos_mem i))
      (hVPos_xy _ (hvPos_mem i)).1 (hVPos_xy _ (hvPos_mem i)).2
  let WPos : Fin (2 * k) → E2 := fun m ↦
    let i : Fin k := ⟨m.1 / 2, by omega⟩
    if m.1 % 2 = 0 then if m.1 / 2 = 0 then bPos i else bPos i - cPos ⟨m.1 / 2 - 1, by omega⟩
    else cPos i - bPos i
  let DPos : Set E2 := insert 0 (⋃ i : Fin k, segment ℝ (bPos i) (cPos i))
  have hDPos_sub : DPos ⊆ C := by
    rintro y (rfl | hy)
    · exact h0C
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
      exact (convex_convexHull ℝ T).closure.segment_subset (hseg i).1 (hseg i).2.1 hi
  have hW_odd (i : Fin k) : WPos ⟨2 * i.1 + 1, by omega⟩ = cPos i - bPos i := by
    dsimp only [WPos]
    simp [show (2 * i.1 + 1) % 2 = 1 by omega,
      show (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin k) = i from Fin.ext (by dsimp; omega)]
  have hW_even0 (h0k : 0 < k) : WPos ⟨0, by omega⟩ = bPos ⟨0, h0k⟩ := by dsimp only [WPos]; simp
  have hW_even_succ (q : ℕ) (hq : q + 1 < k) :
      WPos ⟨2 * (q + 1), by omega⟩ = bPos ⟨q + 1, hq⟩ - cPos ⟨q, by omega⟩ := by
    dsimp only [WPos]
    simp [show 2 * (q + 1) % 2 = 0 by omega, show 2 * (q + 1) / 2 = q + 1 by omega]
  have hc_max (i : Fin k) (y : E2) (hy : y ∈ C) :
      ⟪!₂[vPos i 1, -vPos i 0], y⟫ ≤ ⟪!₂[vPos i 1, -vPos i 0], cPos i⟫ := by
    linarith [(hseg i).2.2.1 y hy, (hseg i).2.2.2.1]
  have hW_props : ∀ m : Fin (2 * k), (0 ≤ WPos m 0 ∧ 0 ≤ WPos m 1) ∧
      det2 (WPos m) (vPos ⟨m.1 / 2, by omega⟩) ≥ 0 ∧
      (0 < m.1 / 2 → m.1 % 2 = 0 → det2 (vPos ⟨m.1 / 2 - 1, by omega⟩) (WPos m) ≥ 0) ∧
      (m.1 % 2 = 1 → det2 (WPos m) (vPos ⟨m.1 / 2, by omega⟩) = 0) := fun m ↦ by
    rcases Nat.even_or_odd m.1 with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hqk : q < k := by omega
      have hmq : m = ⟨2 * q, by omega⟩ := Fin.ext (by dsimp; omega)
      rcases q with _ | q
      · rw [show (⟨m.1 / 2, by omega⟩ : Fin k) = ⟨0, hqk⟩ from Fin.ext (by dsimp; omega), hmq,
          hW_even0 hqk]
        have h0le := (hseg ⟨0, hqk⟩).2.2.1 0 h0C; rw [inner_perp, inner_perp] at h0le
        simp only [PiLp.zero_apply, mul_zero, sub_self] at h0le
        have hvxy := hVPos_xy _ (hvPos_mem ⟨0, hqk⟩)
        exact ⟨⟨by nlinarith [hCy_nonneg _ (hseg ⟨0, hqk⟩).1], hCy_nonneg _ (hseg ⟨0, hqk⟩).1⟩,
          by dsimp [det2]; linarith, fun h _ ↦ by dsimp at h; omega, fun h ↦ by dsimp at h; omega⟩
      · rw [show (⟨m.1 / 2, by omega⟩ : Fin k) = ⟨q + 1, hqk⟩ from Fin.ext (by dsimp; omega), hmq,
          hW_even_succ q hqk]
        have h1 := hc_max ⟨q, by omega⟩ _ (hseg ⟨q + 1, hqk⟩).1
        have h2 := (hseg ⟨q + 1, hqk⟩).2.2.1 _ (hseg ⟨q, by omega⟩).2.1
        rw [inner_perp, inner_perp] at h1 h2; have hvq := hVPos_xy _ (hvPos_mem ⟨q, by omega⟩)
        have hvq1 := hVPos_xy _ (hvPos_mem ⟨q + 1, hqk⟩)
        have hdet : 0 < vPos ⟨q, by omega⟩ 0 * vPos ⟨q + 1, hqk⟩ 1 -
            vPos ⟨q, by omega⟩ 1 * vPos ⟨q + 1, hqk⟩ 0 := by
          linarith [det2_pos_of_div_lt hvq.1 hvq1.1
            (hslope ⟨q, by omega⟩ ⟨q + 1, hqk⟩ (by simp [Fin.lt_def]))]
        have hdx : 0 ≤ (bPos ⟨q + 1, hqk⟩ - cPos ⟨q, by omega⟩) 0 := nonneg_of_mul_nonneg_right
          (show 0 ≤ (vPos ⟨q, by omega⟩ 0 * vPos ⟨q + 1, hqk⟩ 1 -
              vPos ⟨q, by omega⟩ 1 * vPos ⟨q + 1, hqk⟩ 0) *
              (bPos ⟨q + 1, hqk⟩ 0 - cPos ⟨q, by omega⟩ 0) by nlinarith) hdet
        refine ⟨⟨hdx, by simp only [PiLp.sub_apply] at hdx ⊢; nlinarith⟩,
          by simp [det2, PiLp.sub_apply]; linarith, fun _ _ ↦ ?_, fun h ↦ by dsimp at h; omega⟩
        rw [show (⟨(2 * (q + 1)) / 2 - 1, by omega⟩ : Fin k) = ⟨q, by omega⟩ from
          Fin.ext (by dsimp; omega)]; simp [det2, PiLp.sub_apply]; linarith
    · have hqk : q < k := by omega
      rw [show (⟨m.1 / 2, by omega⟩ : Fin k) = ⟨q, hqk⟩ from Fin.ext (by dsimp; omega),
        show m = ⟨2 * q + 1, by omega⟩ from Fin.ext (by dsimp; omega),
        hW_odd ⟨q, hqk⟩, (hseg ⟨q, hqk⟩).2.2.2.2.2]
      have hvxy := hVPos_xy _ (hvPos_mem ⟨q, hqk⟩)
      have hβ : 0 ≤ βPos ⟨q, hqk⟩ := by linarith [(hseg ⟨q, hqk⟩).2.2.2.2.1]
      have hdet0 : det2 (βPos ⟨q, hqk⟩ • vPos ⟨q, hqk⟩) (vPos ⟨q, hqk⟩) = 0 := by simp [det2]; ring
      exact ⟨⟨mul_nonneg hβ hvxy.1.le, mul_nonneg hβ hvxy.2.le⟩, hdet0.ge,
        fun _ h ↦ by dsimp at h; omega, fun _ ↦ hdet0⟩
  have hw_mono : ∀ m₁ m₂ : Fin (2 * k), m₁ ≤ m₂ → det2 (WPos m₁) (WPos m₂) ≥ 0 := by
    have hW_x0_eq0 : ∀ m : Fin (2 * k), WPos m 0 = 0 → WPos m 1 = 0 := fun m hm0 ↦ by
      have hdet := (hW_props m).2.1; simp only [det2, hm0, zero_mul, zero_sub] at hdet
      have hvx : 0 < vPos ⟨m.1 / 2, by omega⟩ 0 := (hVPos_xy _ (hvPos_mem _)).1
      linarith [(hW_props m).1.2, show WPos m 1 ≤ 0 by nlinarith]
    intro m₁ m₂ hm12; rcases hm12.eq_or_lt with rfl | hlt
    · dsimp [det2]; linarith
    · by_cases hw1 : WPos m₁ 0 = 0
      · simp [det2, hw1, hW_x0_eq0 m₁ hw1]
      · by_cases hw2 : WPos m₂ 0 = 0
        · simp [det2, hw2, hW_x0_eq0 m₂ hw2]
        · have hw1_pos : 0 < WPos m₁ 0 := lt_of_le_of_ne (hW_props m₁).1.1 (Ne.symm hw1)
          have hw2_pos : 0 < WPos m₂ 0 := lt_of_le_of_ne (hW_props m₂).1.1 (Ne.symm hw2)
          let i₁ : Fin k := ⟨m₁.1 / 2, by omega⟩; let i₂ : Fin k := ⟨m₂.1 / 2, by omega⟩
          have hv1_pos : 0 < vPos i₁ 0 := (hVPos_xy _ (hvPos_mem i₁)).1
          have h1_le_v1 : WPos m₁ 1 / WPos m₁ 0 ≤ vPos i₁ 1 / vPos i₁ 0 := by
            have hdet := (hW_props m₁).2.1; dsimp [det2] at hdet
            rw [div_le_div_iff₀ hw1_pos hv1_pos]; linarith
          have hv1_le_2 : vPos i₁ 1 / vPos i₁ 0 ≤ WPos m₂ 1 / WPos m₂ 0 := by
            by_cases hi_eq : m₁.1 / 2 = m₂.1 / 2
            · have hdet0 := (hW_props m₂).2.2.2 (by have : m₁.1 < m₂.1 := hlt; omega)
              rw [show (⟨m₂.1 / 2, by omega⟩ : Fin k) = i₁ from Fin.ext hi_eq.symm] at hdet0
              dsimp [det2] at hdet0; rw [div_le_div_iff₀ hv1_pos hw2_pos]; linarith
            · have hi_lt : m₁.1 / 2 < m₂.1 / 2 := by have : m₁.1 < m₂.1 := hlt; omega
              rcases Nat.even_or_odd m₂.1 with ⟨q₂, hq₂⟩ | ⟨q₂, hq₂⟩
              · have hdet := (hW_props m₂).2.2.1 (by omega) (by omega)
                let i₂p : Fin k := ⟨m₂.1 / 2 - 1, by omega⟩
                have hs1 := (show i₁ ≤ i₂p by simp [Fin.le_def, i₁, i₂p]; omega).eq_or_lt.elim
                  (fun h ↦ by rw [h]) (fun h ↦ (hslope i₁ i₂p h).le)
                have hv2p_pos : 0 < vPos i₂p 0 := (hVPos_xy _ (hvPos_mem i₂p)).1
                dsimp [det2] at hdet
                exact hs1.trans (by rw [div_le_div_iff₀ hv2p_pos hw2_pos]; linarith)
              · have hdet0 := (hW_props m₂).2.2.2 (by omega)
                have hv2_pos : 0 < vPos i₂ 0 := (hVPos_xy _ (hvPos_mem i₂)).1
                dsimp [det2] at hdet0
                exact (hslope i₁ i₂ (Fin.lt_def.mpr hi_lt)).le.trans_eq
                  (by rw [div_eq_div_iff hv2_pos.ne' hw2_pos.ne']; linarith)
          have h12 := h1_le_v1.trans hv1_le_2
          rw [div_le_div_iff₀ hw1_pos hw2_pos] at h12; dsimp [det2]; linarith
  have hprefix_DPos : ∀ n : ℕ, n ≤ 2 * k →
      (∑ j : Fin (2 * k) with j.1 < n, WPos j) ∈ convexHull ℝ DPos := by
    have hval : ∀ n : ℕ, (hn : n ≤ 2 * k) →
        (n = 0 ∧ (∑ j : Fin (2 * k) with j.1 < n, WPos j) = 0) ∨
        (∃ q : ℕ, ∃ hqk : q < k,
          (n = 2 * q + 1 ∧ (∑ j : Fin (2 * k) with j.1 < n, WPos j) = bPos ⟨q, hqk⟩) ∨
          (n = 2 * q + 2 ∧ (∑ j : Fin (2 * k) with j.1 < n, WPos j) = cPos ⟨q, hqk⟩)) := fun n ↦ by
      induction n with
      | zero => intro _; exact Or.inl ⟨rfl, by simp⟩
      | succ n ihn =>
        intro hn
        have hstep : (∑ j : Fin (2 * k) with j.1 < n + 1, WPos j) =
            (∑ j : Fin (2 * k) with j.1 < n, WPos j) + WPos ⟨n, hn⟩ := by
          rw [fin_filter_lt_succ hn, Finset.sum_insert (by simp), add_comm]
        rcases ihn (Nat.le_of_succ_le hn) with ⟨rfl, hz⟩ | ⟨q, hqk, ⟨rfl, hb⟩ | ⟨rfl, hc⟩⟩
        · exact Or.inr ⟨0, by omega, Or.inl ⟨rfl,
            by rw [hstep, hz, zero_add]; exact hW_even0 (by omega)⟩⟩
        · exact Or.inr ⟨q, hqk, Or.inr ⟨rfl, by rw [hstep, hb, hW_odd ⟨q, hqk⟩]; abel⟩⟩
        · exact Or.inr ⟨q + 1, by omega, Or.inl ⟨by omega, by
            rw [hstep, hc, show (⟨2 * q + 2, hn⟩ : Fin (2 * k)) = ⟨2 * (q + 1), by omega⟩ from
              Fin.ext (by dsimp; omega), hW_even_succ q (by omega)]; abel⟩⟩
    intro m hm; rcases hval m hm with ⟨_, heq⟩ | ⟨q, hqk, ⟨_, heq⟩ | ⟨_, heq⟩⟩ <;> rw [heq]
    · exact subset_convexHull ℝ DPos (Set.mem_insert 0 _)
    · exact subset_convexHull ℝ DPos
        (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨⟨q, hqk⟩, left_mem_segment ℝ _ _⟩))
    · exact subset_convexHull ℝ DPos
        (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨⟨q, hqk⟩, right_mem_segment ℝ _ _⟩))
  refine ⟨k, WPos, DPos, hDPos_sub, ?_, ?_, ?_⟩
  · rintro _ ⟨α, hα, rfl⟩
    let c : Fin (2 * k) → ℝ := fun m ↦
      if m.1 % 2 = 1 then α (vPos ⟨m.1 / 2, by omega⟩) / βPos ⟨m.1 / 2, by omega⟩ else 0
    refine ⟨c, fun m _ ↦ ?_, ?_⟩
    · dsimp only [c]; split_ifs
      · have hβ1 := (hseg ⟨m.1 / 2, by omega⟩).2.2.2.2.1
        have hαi := hα _ (hvPos_mem ⟨m.1 / 2, by omega⟩)
        exact ⟨div_nonneg hαi.1 (by linarith), div_le_one_of_le₀ (hαi.2.trans hβ1) (by linarith)⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · rw [finset_eq_univ_image hvPos_mem hvPos_surj,
        Finset.sum_image fun i _ j _ h ↦ hvPos_inj h, sum_fin_two_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heven : c ⟨2 * i.1, by omega⟩ = 0 := by dsimp [c]; simp [show 2 * i.1 % 2 = 0 by omega]
      have hodd : c ⟨2 * i.1 + 1, by omega⟩ = α (vPos i) / βPos i := by
        dsimp only [c]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (show (2 * i.1 + 1) % 2 = 1 by omega) h,
          show (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin k) = i from Fin.ext (by dsimp; omega)]
      have hβpos : 0 < βPos i := by linarith [(hseg i).2.2.2.2.1]
      rw [heven, zero_smul, zero_add, hodd, hW_odd i, (hseg i).2.2.2.2.2, smul_smul,
        div_mul_cancel₀ _ hβpos.ne', id_eq]
  · rintro z ⟨α, hα, rfl⟩; simp only [fin2_sum_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨Finset.sum_nonneg fun m _ ↦ mul_nonneg (hα m (Finset.mem_univ _)).1 (hW_props m).1.1,
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (hα m (Finset.mem_univ _)).1 (hW_props m).1.2⟩
  · rintro z ⟨α, hα, rfl⟩ x₀ hx₀_nn hx₀_le; rcases hx₀_nn.eq_or_lt with rfl | hx₀_pos
    · refine ⟨0, subset_convexHull ℝ DPos (Set.mem_insert 0 _), rfl, ?_⟩
      simp only [PiLp.zero_apply, fin2_sum_apply, PiLp.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hα m (Finset.mem_univ _)).1 (hW_props m).1.2
    · obtain ⟨i, θ, hθ0, hθ1, hz0, hz1⟩ := exists_greedy_prefix_le_snd WPos
        (fun m ↦ (hW_props m).1) hw_mono α (fun m ↦ hα m (Finset.mem_univ _)) hx₀_pos
        (by simpa only [fin2_sum_apply, PiLp.smul_apply, smul_eq_mul] using hx₀_le)
      let s₁ : E2 := ∑ j : Fin (2 * k) with j.1 < i.1, WPos j
      let s₂ : E2 := ∑ j : Fin (2 * k) with j.1 < i.1 + 1, WPos j
      have hzStar_comb : (∑ j with j < i, WPos j) + θ • WPos i = (1 - θ) • s₁ + θ • s₂ := by
        rw [show (Finset.univ.filter fun j : Fin (2 * k) ↦ j < i) =
              Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < i.1 by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.lt_def,
          show s₂ = s₁ + WPos i by
            dsimp only [s₂, s₁]; rw [fin_filter_lt_succ i.2, Finset.sum_insert (by simp), add_comm],
          sub_smul, one_smul, smul_add]; abel
      exact ⟨(1 - θ) • s₁ + θ • s₂,
        (convex_convexHull ℝ DPos) (hprefix_DPos i.1 i.2.le) (hprefix_DPos (i.1 + 1) i.2)
          (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ),
        by rwa [← hzStar_comb], by rwa [← hzStar_comb]⟩

/-- Telescoping zonotope sandwich in oriented planar coordinates where `0` is uniquely exposed by
`!₂[0, -1]`, `!₂[0, 1] ∈ Set.recessionCone ℝ C`, and `0 < v 1` on `V`: for
`UStar = {v ∈ V | v ∉ Set.recessionCone ℝ C}`, there exist `W : Fin (2 * k + 2 * h) → ℝ²` and
`D ⊆ C` with `zonotope UStar id ⊆ zonotope univ W ⊆ convexHull ℝ D + C* ⊆ C`. -/
theorem claim_UW_unbounded_planar
    {V : Finset (EuclideanSpace ℝ (Fin 2))}
    (hV : IsNonParallel (V : Set (EuclideanSpace ℝ (Fin 2))))
    {T : Set (EuclideanSpace ℝ (Fin 2))} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set (EuclideanSpace ℝ (Fin 2))) T)
    (h0C : (0 : EuclideanSpace ℝ (Fin 2)) ∈ _root_.closure (convexHull ℝ T))
    (hCy_nonneg : ∀ y ∈ _root_.closure (convexHull ℝ T), 0 ≤ y 1)
    (hCy_zero : ∀ y ∈ _root_.closure (convexHull ℝ T), y 1 = 0 → y = 0)
    (hext : ((_root_.closure (convexHull ℝ T)).extremePoints ℝ).Nonempty)
    (hrec_y : !₂[0, 1] ∈ Set.recessionCone ℝ (_root_.closure (convexHull ℝ T)))
    (hVpos : ∀ v ∈ V, 0 < v 1) :
    ∃ (k h : ℕ) (W : Fin (2 * k + 2 * h) → EuclideanSpace ℝ (Fin 2))
      (D : Set (EuclideanSpace ℝ (Fin 2))) (UStar : Finset (EuclideanSpace ℝ (Fin 2))),
      (UStar : Set (EuclideanSpace ℝ (Fin 2))) = {v ∈ (V : Set (EuclideanSpace ℝ (Fin 2))) |
          v ∉ Set.recessionCone ℝ (_root_.closure (convexHull ℝ T))} ∧
      D ⊆ _root_.closure (convexHull ℝ T) ∧
      Convex.zonotope UStar id ⊆ Convex.zonotope Finset.univ W ∧
      Convex.zonotope Finset.univ W ⊆
        convexHull ℝ D + (Set.recessionCone ℝ (_root_.closure (convexHull ℝ T)) :
          Set (EuclideanSpace ℝ (Fin 2))) ∧
      convexHull ℝ D + (Set.recessionCone ℝ (_root_.closure (convexHull ℝ T)) :
          Set (EuclideanSpace ℝ (Fin 2))) ⊆ _root_.closure (convexHull ℝ T) := by
  classical
  let C : Set E2 := _root_.closure (convexHull ℝ T)
  let V0 : Finset E2 := V.filter fun v ↦ v ∈ Set.recessionCone ℝ C
  let VPos : Finset E2 := (V \ V0).filter fun v ↦ 0 < v 0
  let VNeg : Finset E2 := (V \ V0).filter fun v ↦ v 0 < 0; let UStar : Finset E2 := VPos ∪ VNeg
  have hUStar_eq : UStar = V \ V0 := by
    ext v; simp only [UStar, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, VPos, VNeg, V0]
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun ⟨hvV, hv_not⟩ ↦ ?_⟩
    rcases lt_trichotomy (v 0) 0 with hlt | hv0x | hgt
    · exact Or.inr ⟨⟨hvV, hv_not⟩, hlt⟩
    · exfalso; refine hv_not ⟨hvV, ?_⟩
      rw [show v = v 1 • !₂[0, 1] by ext i; fin_cases i <;> simp [hv0x]]
      exact PointedCone.smul_mem _ (hVpos v hvV).le hrec_y
    · exact Or.inl ⟨⟨hvV, hv_not⟩, hgt⟩
  have hUStar_coe : (UStar : Set E2) = {v ∈ (V : Set E2) | v ∉ Set.recessionCone ℝ C} := by
    rw [hUStar_eq]; ext v; simp only [Finset.coe_sdiff, Finset.coe_filter, Set.mem_sdiff,
      Finset.mem_coe, Set.mem_ofPred_eq, V0]; tauto
  have hnot_rec : ∀ v ∈ V \ V0, v ∉ Set.recessionCone ℝ C := fun v hv hr ↦
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hr⟩)
  obtain ⟨k, WPos, DPos, hDPos_sub, hzon_pos, hpos_nn, hpos_greedy⟩ :=
    exists_half_W_of_VPos hTc hT hV h0C hCy_nonneg hCy_zero hext hrec_y VPos
      (fun _ hv ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1)
      (fun v hv ↦ hnot_rec v (Finset.mem_filter.mp hv).1)
      (fun v hv ↦ ⟨(Finset.mem_filter.mp hv).2,
        hVpos v (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1⟩)
  let rc := reflectX.toContinuousLinearEquiv
  have rc_invol (x : E2) : rc (rc x) = x := reflectX.left_inv x
  obtain ⟨hC', hT'c, hT'v, hV', h0C', hCy'_nn, hext'⟩ :=
    reflectX_transport hV hTc hT h0C hCy_nonneg hext
  obtain ⟨h, WNeg', DNeg', hDNeg'_sub, hzon_neg', hneg'_nn, hneg'_greedy⟩ :=
    exists_half_W_of_VPos hT'c hT'v hV' h0C' hCy'_nn
      (by rw [hC']; rintro _ ⟨y, hy, rfl⟩ hy1; rw [hCy_zero y hy hy1, map_zero]) hext'
      (by rw [hC', show !₂[0, 1] = rc !₂[0, 1] by ext i; fin_cases i <;> simp [rc]]
          exact (rc.toAffineEquiv.linear_mem_recessionCone_image C !₂[0, 1]).mpr hrec_y)
      (VNeg.image rc)
      (Finset.image_subset_image ((Finset.filter_subset _ _).trans Finset.sdiff_subset))
      (by rw [hC']; intro v' hv' hm; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
          exact hnot_rec v (Finset.mem_filter.mp hv).1
            ((rc.toAffineEquiv.linear_mem_recessionCone_image C v).mp hm))
      (fun v' hv' ↦ by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'; have h1 := Finset.mem_filter.mp hv
        exact ⟨by simp [rc, h1.2], by simp [rc, hVpos v (Finset.mem_sdiff.mp h1.1).1]⟩)
  let WNeg : Fin (2 * h) → E2 := fun m ↦ rc (WNeg' m); let DNeg : Set E2 := rc '' DNeg'
  have hDNeg_sub : DNeg ⊆ C := by
    rintro _ ⟨y, hy, rfl⟩; obtain ⟨z, hz, hzy⟩ := hC' ▸ hDNeg'_sub hy; rwa [← hzy, rc_invol]
  let W : Fin (2 * k + 2 * h) → E2 := Fin.append WPos WNeg; let D : Set E2 := DPos ∪ DNeg
  refine ⟨k, h, W, D, UStar, hUStar_coe, Set.union_subset hDPos_sub hDNeg_sub, ?_, ?_, ?_⟩
  · have hdisj : Disjoint VPos VNeg := Finset.disjoint_left.mpr fun v hvP hvN ↦ by
      linarith [(Finset.mem_filter.mp hvP).2, (Finset.mem_filter.mp hvN).2]
    rw [show UStar = VPos ∪ VNeg from rfl, Convex.zonotope_union hdisj]
    rintro _ ⟨z₁, hz₁, z₂, hz₂, rfl⟩; obtain ⟨c₁, hc₁, rfl⟩ := hzon_pos hz₁
    have hz₂' : rc z₂ ∈ Convex.zonotope (VNeg.image rc.toLinearEquiv) id := by
      rw [zonotope_image_equiv rc.toLinearEquiv]; exact ⟨z₂, hz₂, rfl⟩
    obtain ⟨c₂, hc₂, hsum₂⟩ := hzon_neg' hz₂'
    refine ⟨Fin.append c₁ c₂, fun m _ ↦ Fin.addCases
      (fun i ↦ by simp [Fin.append_left, hc₁ i (Finset.mem_univ _)])
      (fun j ↦ by simp [Fin.append_right, hc₂ j (Finset.mem_univ _)]) m, ?_⟩
    rw [Fin.sum_univ_add]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [W, Fin.append_left]
    · have h2 := congrArg rc hsum₂; rw [map_sum, rc_invol] at h2
      simpa [W, WNeg, Fin.append_right, map_smul] using h2
  · rintro _ ⟨c, hc, rfl⟩; rw [Fin.sum_univ_add]
    let zPos : E2 := ∑ i : Fin (2 * k), c (Fin.castAdd (2 * h) i) • WPos i
    let zNeg : E2 := ∑ j : Fin (2 * h), c (Fin.natAdd (2 * k) j) • WNeg j
    rw [show (∑ i : Fin (2 * k), c (Fin.castAdd (2 * h) i) • W (Fin.castAdd (2 * h) i)) +
        ∑ j : Fin (2 * h), c (Fin.natAdd (2 * k) j) • W (Fin.natAdd (2 * k) j) = zPos + zNeg by
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [W, Fin.append_left, Fin.append_right]]
    have hzPos_mem : zPos ∈ Convex.zonotope Finset.univ WPos :=
      ⟨fun i ↦ c (Fin.castAdd (2 * h) i), fun i _ ↦ hc _ (Finset.mem_univ _), rfl⟩
    have hzNeg'_mem : rc zNeg ∈ Convex.zonotope Finset.univ WNeg' :=
      ⟨fun j ↦ c (Fin.natAdd (2 * k) j), fun j _ ↦ hc _ (Finset.mem_univ _), by
        simp only [zNeg, map_sum, map_smul, WNeg, rc_invol]⟩
    have hzPos_nn := hpos_nn zPos hzPos_mem; have hzNeg_nn := hneg'_nn (rc zNeg) hzNeg'_mem
    have hzNeg_x : zNeg 0 ≤ 0 := by
      have h := hzNeg_nn.1; simp only [rc, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        reflectX_apply_zero] at h; linarith
    have hzNeg_y : 0 ≤ zNeg 1 := hzNeg_nn.2
    have hrec_of (zStar : E2) (h0 : zStar 0 = (zPos + zNeg) 0) (h1 : zStar 1 ≤ (zPos + zNeg) 1) :
        (zPos + zNeg) - zStar ∈ Set.recessionCone ℝ C := by
      rw [show (zPos + zNeg) - zStar = ((zPos + zNeg) 1 - zStar 1) • !₂[0, 1] by
        ext idx; fin_cases idx <;> simp [h0]]; exact PointedCone.smul_mem _ (by linarith) hrec_y
    by_cases hzx : 0 ≤ (zPos + zNeg) 0
    · obtain ⟨zStar, hzStar_hull, hzStar0, hzStar1⟩ := hpos_greedy zPos hzPos_mem
        ((zPos + zNeg) 0) hzx (by simp only [PiLp.add_apply]; linarith)
      exact ⟨zStar, convexHull_mono Set.subset_union_left hzStar_hull, (zPos + zNeg) - zStar,
        hrec_of zStar hzStar0 (by simp only [PiLp.add_apply]; linarith), add_sub_cancel _ _⟩
    · have hx_le : -(zPos + zNeg) 0 ≤ (rc zNeg) 0 := by
        simp only [rc, LinearIsometryEquiv.coe_toContinuousLinearEquiv, reflectX_apply_zero,
          PiLp.add_apply]; linarith [not_le.mp hzx]
      obtain ⟨zStar', hzStar'_hull, hzStar'0, hzStar'1⟩ :=
        hneg'_greedy (rc zNeg) hzNeg'_mem (-(zPos + zNeg) 0) (by linarith [not_le.mp hzx]) hx_le
      have hm : rc zStar' ∈ convexHull ℝ DNeg := by
        change rc zStar' ∈ convexHull ℝ (rc.toLinearMap '' DNeg')
        rw [← rc.toLinearMap.image_convexHull]; exact ⟨zStar', hzStar'_hull, rfl⟩
      have hy_le : (rc zStar') 1 ≤ zNeg 1 := by simpa [rc] using hzStar'1
      exact ⟨rc zStar', convexHull_mono Set.subset_union_right hm, (zPos + zNeg) - rc zStar',
        hrec_of (rc zStar') (by simp [rc, hzStar'0]) (by simp only [PiLp.add_apply]; linarith),
        add_sub_cancel _ _⟩
  · rintro _ ⟨d, hd, r, hr, rfl⟩
    simpa only [one_smul] using Set.mem_recessionCone.mp hr d
      (convexHull_min (Set.union_subset hDPos_sub hDNeg_sub) (convex_convexHull ℝ T).closure hd)
      1 zero_le_one

/-- **Unbounded planar case** (oriented coordinates): under the oriented hypotheses of
`claim_UW_unbounded_planar`, `Convex.zonotope V id ⊆ closure (convexHull ℝ T)`. -/
theorem zonotope_subset_of_unbounded_oriented
    {V : Finset (EuclideanSpace ℝ (Fin 2))}
    (hV : IsNonParallel (V : Set (EuclideanSpace ℝ (Fin 2))))
    {T : Set (EuclideanSpace ℝ (Fin 2))} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set (EuclideanSpace ℝ (Fin 2))) T)
    (h0C : (0 : EuclideanSpace ℝ (Fin 2)) ∈ _root_.closure (convexHull ℝ T))
    (hCy_nonneg : ∀ y ∈ _root_.closure (convexHull ℝ T), 0 ≤ y 1)
    (hCy_zero : ∀ y ∈ _root_.closure (convexHull ℝ T), y 1 = 0 → y = 0)
    (hext : ((_root_.closure (convexHull ℝ T)).extremePoints ℝ).Nonempty)
    (hrec_y : !₂[0, 1] ∈ Set.recessionCone ℝ (_root_.closure (convexHull ℝ T)))
    (hVpos : ∀ v ∈ V, 0 < v 1) :
    Convex.zonotope V id ⊆ _root_.closure (convexHull ℝ T) := by
  classical
  let C : Set E2 := _root_.closure (convexHull ℝ T)
  obtain ⟨k, h, W, D, UStar, hUStar_coe, -, hUW, hWD, hDC⟩ :=
    claim_UW_unbounded_planar hV hTc hT h0C hCy_nonneg hCy_zero hext hrec_y hVpos
  let V0 : Finset E2 := V.filter fun v ↦ v ∈ Set.recessionCone ℝ C
  have hU_iff (v : E2) : v ∈ UStar ↔ v ∈ V ∧ v ∉ Set.recessionCone ℝ C := by
    rw [← Finset.mem_coe, hUStar_coe]; simp [C]
  have hV_split : V = UStar ∪ V0 := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, hU_iff, V0]; tauto
  have hdisj : Disjoint UStar V0 := Finset.disjoint_left.mpr fun v hvU hv0 ↦
    ((hU_iff v).mp hvU).2 (Finset.mem_filter.mp hv0).2
  have hV0_rec : Convex.zonotope V0 id ⊆ (Set.recessionCone ℝ C : Set E2) := by
    rintro _ ⟨c, hc, rfl⟩
    exact (Set.recessionCone ℝ C).sum_mem fun v hv ↦
      PointedCone.smul_mem _ (hc v hv).1 (Finset.mem_filter.mp hv).2
  rw [hV_split, Convex.zonotope_union hdisj]; rintro _ ⟨z₁, hz₁, z₂, hz₂, rfl⟩
  obtain ⟨d, hd, r₁, hr₁, hsum⟩ := hWD (hUW hz₁)
  change d + r₁ = z₁ at hsum; change z₁ + z₂ ∈ C; rw [← hsum, add_assoc]
  exact hDC ⟨d, hd, r₁ + z₂, (Set.recessionCone ℝ C).add_mem hr₁ (hV0_rec hz₂), rfl⟩

end PlanarUnbounded

end Papers.arxiv_2512_03273
