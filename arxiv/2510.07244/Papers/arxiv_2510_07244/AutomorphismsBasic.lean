module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mućka, A. B. Romanowska, "Geometry of
   dyadic polygons II: isomorphisms of dyadic triangles", arXiv:2510.07244,
   https://arxiv.org/abs/2510.07244. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07244.TriangleAut

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Automorphisms of Simplex, `T_{m,km,2m,0}`, and Right Hats (Sections 5.1–5.2)

Formalizes Sections 5.1–5.2 (`\label{Sss: autmkm2mhats}`, L345–540)
of `AMAR2_GDP2__ArXiv.tex` under standard Lean axioms:
- Section 5.1: simplex uniqueness (`dyadicTriangleSet_eq_convexHull_vertices_hatTriangle_iff`,
  `isSimplex_encodingTriple_iff`, `cbModeIso_hatTriangle_one_one_one_hat_one_one_two`,
  `cbModeIso_hatTriangle_one_one_one_rightHat_one_one`, `boundaryType_hatTriangle_one_one_one`),
  `L:autssimplex` (`triangleAut_hatTriangle_one_one_one`), `cbModeIso_hatTriangle_mmm_chain`,
  `L:mmm` (`triangleAut_hatTriangle_mmm`), `L:sidetypes` (`sideType_eq_of_nontrivial_triangleAut`),
  `C:difftypes` (`card_triangleAut_eq_one_of_pairwise_ne_sideTypes`), `C:twoequal`
  (`card_triangleAut_le_two_of_two_equal_sideTypes`), `Ex:rrm` (`sideType_zero_two_mul_odd`,
  `boundaryType_hatTriangle_m_j_two_mul`, `aut_hatTriangle_m_j_two_mul`), `P:sixauts`
  (`triangleAut_hatTriangle_m_km_two_m`), and Remark 5.8
  (`cbModeIso_hatTriangle_m_km_two_m_four_add_one`, `..._four_add_three`).
- Section 5.2 (Prop. 5.9): `boundaryType_rightHat`, `exists_aut_rightHat_of_dvd`,
  `exists_aut_rightHat_of_dvd_symm`, and `prop_aut_rightHat`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2510_07244

open scoped Dyadic

/-! ### Private Helpers -/

private lemma odd_intCast {n : ℕ} (hn : Odd n) : Odd (n : ℤ) := by
  rcases hn with ⟨r, rfl⟩; exact ⟨r, by push_cast; ring⟩

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> tauto

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ v : Fin 3, P v := fun v ↦ by rcases fin3_cases v with rfl | rfl | rfl <;> assumption

private lemma forall_fin3_eq_swap {a b : Fin 3} {f g : Fin 3 → DyadicPlane} (i0 i1 i2 : Fin 3)
    (h0 : f 0 = g i0) (h1 : f 1 = g i1) (h2 : f 2 = g i2)
    (e0 : Equiv.swap a b 0 = i0 := by decide) (e1 : Equiv.swap a b 1 = i1 := by decide)
    (e2 : Equiv.swap a b 2 = i2 := by decide) :
    ∀ v : Fin 3, f v = g (Equiv.swap a b v) :=
  forall_fin3 (e0 ▸ h0) (e1 ▸ h1) (e2 ▸ h2)

private lemma fin2_ext {R : Type*} {x y : Fin 2 → R} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by ext c; fin_cases c <;> [exact h0; exact h1]

private lemma perm_fin3_eq {σ τ : Equiv.Perm (Fin 3)} {a b c : Fin 3}
    (h0 : σ 0 = a) (h1 : σ 1 = b) (h2 : σ 2 = c)
    (e0 : a = τ 0 := by decide) (e1 : b = τ 1 := by decide) (e2 : c = τ 2 := by decide) :
    σ = τ := Equiv.ext (forall_fin3 (h0.trans e0) (h1.trans e1) (h2.trans e2))

private lemma perm_fin3_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
      (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) := by
  have h01 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h12 := σ.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have h20 := σ.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  rcases fin3_cases (σ 0) with h0 | h0 | h0 <;> rcases fin3_cases (σ 1) with h1 | h1 | h1 <;>
    rcases fin3_cases (σ 2) with h2 | h2 | h2 <;>
    simp only [h0, h1, h2, ne_eq, not_true_eq_false] at h01 h12 h20
  all_goals first
  | exact Or.inl (perm_fin3_eq h0 h1 h2)
  | exact Or.inr (Or.inl (perm_fin3_eq h0 h1 h2))
  | exact Or.inr (Or.inr (Or.inl (perm_fin3_eq h0 h1 h2)))
  | exact Or.inr (Or.inr (Or.inr (Or.inl (perm_fin3_eq h0 h1 h2))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2⟩))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h1, h2⟩))))

private lemma perm_fin3_eq_swap_of_fix {σ : Equiv.Perm (Fin 3)} {x y z : Fin 3}
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) (hσ1 : σ ≠ 1) (hx : σ x = x) :
    σ = Equiv.swap y z := by
  have hsw : ∀ {a b : Fin 3}, a ≠ b → σ = Equiv.swap a b → σ = Equiv.swap y z := by
    rintro a b hab rfl; fin_cases a <;> fin_cases b <;> fin_cases x <;>
      fin_cases y <;> fin_cases z <;> revert hab hxy hyz hzx hx <;> decide
  rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    first | exact absurd rfl hσ1 | exact hsw (by decide) rfl |
      (rcases fin3_cases x with rfl | rfl | rfl <;> simp_all)

private lemma cbModeIso_hatTriangle_of_mat2 {i₁ i₂ : ℤ} {j₁ m₁ j₂ m₂ : ℕ}
    (hj₁ : 0 < j₁) (hm₁ : 0 < m₁) (hj₂ : 0 < j₂) (hm₂ : 0 < m₂)
    (M : Matrix (Fin 2) (Fin 2) Dyadic) (hM : IsUnit M.det)
    (hpts : ∀ v : Fin 3, Matrix.vecMul (hatVertices i₁ j₁ m₁ v) M = hatVertices i₂ j₂ m₂ v) :
    Nonempty (CBModeIso (convex_dyadicTriangleSet (hatTriangle i₁ j₁ m₁ hj₁ hm₁))
      (convex_dyadicTriangleSet (hatTriangle i₂ j₂ m₂ hj₂ hm₂))) :=
  ⟨cbModeIsoOfAffine _ _ (rowAffineEquiv M hM 0)
    (dyadicTriangleSet_image_eq_of_map_points (rowAffineEquiv M hM 0) _ _ 1 fun v ↦ by
      rw [hatTriangle_points, hatTriangle_points, rowAffineEquiv_apply, vadd_eq_add, zero_add]
      exact hpts v)⟩

private lemma cbModeIso_hatTriangle_mmm_rightHat {m : ℕ} (hm : 0 < m) :
    Nonempty (CBModeIso (convex_dyadicTriangleSet (hatTriangle (m : ℤ) m m hm hm))
      (convex_dyadicTriangleSet (rightHat m m hm hm))) := by
  rw [rightHat_def]; let M : Matrix (Fin 2) (Fin 2) Dyadic := mat2 1 0 (-1) 1
  exact cbModeIso_hatTriangle_of_mat2 _ _ _ _ M (by rw [det_mat2]; norm_num) fun v ↦ by
    rcases fin3_cases v with rfl | rfl | rfl <;> exact fin2_ext (by simp [M]) (by simp [M])

private lemma card_triangleAut_le_two_of_unique {t : DyadicTriangle}
    (huniq : ∀ φ₁ φ₂ : TriangleAut t, φ₁ ≠ 1 → φ₂ ≠ 1 → φ₁ = φ₂) :
    Nat.card (TriangleAut t) ≤ 2 := by
  classical
  let f : TriangleAut t → Fin 2 := fun φ ↦ if φ = 1 then 0 else 1
  have hinj : Function.Injective f := fun a b hab ↦ by
    by_cases ha : a = 1 <;> by_cases hb : b = 1
    · exact ha.trans hb.symm
    · simp [f, ha, hb] at hab
    · simp [f, ha, hb] at hab
    · exact huniq a b ha hb
  simpa [Nat.card_fin] using Nat.card_le_card_of_injective f hinj

private lemma card_triangleAut_eq_two_of_le_two {t : DyadicTriangle}
    (hle : Nat.card (TriangleAut t) ≤ 2) {φ : TriangleAut t} (hφ : φ ≠ 1) :
    Nat.card (TriangleAut t) = 2 := by
  let f : Fin 2 → TriangleAut t := fun i ↦ if i = 0 then 1 else φ
  have hinj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hφ | exact absurd hab hφ.symm
  exact le_antisymm hle
    (by simpa [Nat.card_fin] using Nat.card_le_card_of_injective f hinj)

private lemma triangleAut_six_of_cbModeIso {t₁ t₂ : DyadicTriangle}
    (e : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂))
    (h6 : Function.Bijective (autPermHom t₁) ∧ Nonempty (TriangleAut t₁ ≃* Equiv.Perm (Fin 3)) ∧
      Nonempty (TriangleAut t₁ ≃* DihedralGroup 3) ∧ Nat.card (TriangleAut t₁) = 6) :
    Function.Bijective (autPermHom t₂) ∧ Nonempty (TriangleAut t₂ ≃* Equiv.Perm (Fin 3)) ∧
      Nonempty (TriangleAut t₂ ≃* DihedralGroup 3) ∧ Nat.card (TriangleAut t₂) = 6 := by
  rcases h6 with ⟨_, ⟨eP⟩, ⟨eD⟩, hcard⟩
  let ψ := triangleAut_mulEquiv_of_cbModeIso e; let eP2 := ψ.symm.trans eP
  refine ⟨?_, ⟨eP2⟩, ⟨ψ.symm.trans eD⟩, by rw [← Nat.card_congr ψ.toEquiv, hcard]⟩
  rw [show autPermHom t₂ = (autPermHom t₂ ∘ eP2.symm) ∘ eP2 from by ext φ; simp]
  exact (Finite.injective_iff_bijective.mp
    ((autPermHom_injective t₂).comp eP2.symm.injective)).comp eP2.bijective

private lemma mem_dyadicTriangleSet_hat_of_nonneg (i : ℤ) {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (p : DyadicPlane) {w0 w1 w2 : ℝ} (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
    (hsum : w0 + w1 + w2 = 1) (hp0 : (p 0).toReal = w1 * (i : ℝ) + w2 * (m : ℝ))
    (hp1 : (p 1).toReal = w1 * (j : ℝ)) :
    p ∈ dyadicTriangleSet (hatTriangle i j m hj hm) := by
  rw [mem_dyadicTriangleSet_iff]
  let w : Fin 3 → ℝ := fun r ↦ match r with | 0 => w0 | 1 => w1 | 2 => w2
  have hw1 : ∑ r, w r = 1 := by rw [Fin.sum_univ_three]; exact hsum
  refine ⟨w, hw1, forall_fin3 ⟨h0, by linarith⟩ ⟨h1, by linarith⟩ ⟨h2, by linarith⟩, ?_⟩
  rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1, Fin.sum_univ_three]
  refine fin2_ext ?_ ?_ <;> simp [w, toRealVec_apply, toRealTriangle_points, hatTriangle_points,
    hatVertices_zero, hatVertices_one, hatVertices_two, Dyadic.toReal_zero, Dyadic.toReal_intCast,
    Dyadic.toReal_natCast, hp0, hp1]

private lemma exists_mem_of_sum_subset_range_eq_one {t : DyadicTriangle}
    {S : Finset DyadicPlane} (hS : (S : Set DyadicPlane) ⊆ Set.range t.points)
    (f : DyadicPlane → Dyadic) (r₀ : Fin 3)
    (hzero : ∀ r ≠ r₀, t.points r ∈ S → f (t.points r) = 0)
    (hsum : ∑ q ∈ S, f q = 1) : f (t.points r₀) = 1 := by
  have hq0 : ∀ q ∈ S, q ≠ t.points r₀ → f q = 0 := fun q hq hne ↦ by
    rcases hS hq with ⟨r, rfl⟩; exact hzero r (fun h ↦ hne (h ▸ rfl)) hq
  by_cases hr : t.points r₀ ∈ S
  · rw [← hsum, Finset.sum_eq_single (t.points r₀) hq0 (fun h ↦ absurd hr h)]
  · exact absurd (hsum ▸ Finset.sum_eq_zero fun q hq ↦ hq0 q hq (fun h ↦ hr (h ▸ hq)))
      one_ne_zero

private lemma not_odd_nat_dvd_one {n : ℕ} (hn : Odd n) (hgt : 1 < n)
    {d : Dyadic} (hd : d * (n : Dyadic) = 1) : False := by
  have hdvd : ((n : ℤ) : Dyadic) ∣ ((1 : ℤ) : Dyadic) := ⟨d, by simpa [mul_comm] using hd.symm⟩
  have := Int.le_of_dvd (by norm_num) ((Dyadic.dvd_intCast_iff_of_odd (odd_intCast hn)).mp hdvd)
  omega

private lemma triangleAut_hatTriangle_mmm_aux {m : ℕ} (hm : 0 < m) :
    let t := hatTriangle (m : ℤ) m m hm hm
    Function.Bijective (autPermHom t) ∧ Nonempty (TriangleAut t ≃* Equiv.Perm (Fin 3)) ∧
      Nonempty (TriangleAut t ≃* DihedralGroup 3) ∧ Nat.card (TriangleAut t) = 6 := by
  let M₁ : Matrix (Fin 2) (Fin 2) Dyadic := mat2 1 1 0 (-1)
  let M₂ : Matrix (Fin 2) (Fin 2) Dyadic := mat2 (-1) 0 1 1
  obtain ⟨φ₁, hφ₁⟩ := exists_triangleAut_with_perm_of_mat2 (m : ℤ) hm hm (σ := Equiv.swap 1 2)
    M₁ (by rw [det_mat2]; norm_num) 0 (by
      refine forall_fin3_eq_swap 0 2 1 ?_ ?_ ?_ <;> exact fin2_ext (by simp [M₁]) (by simp [M₁]))
  obtain ⟨φ₂, hφ₂⟩ := exists_triangleAut_with_perm_of_mat2 (m : ℤ) hm hm (σ := Equiv.swap 0 2)
    M₂ (by rw [det_mat2]; norm_num) ![(m : Dyadic), 0] (by
      refine forall_fin3_eq_swap 2 1 0 ?_ ?_ ?_ <;> exact fin2_ext (by simp [M₂]) (by simp [M₂]))
  exact triangleAut_bijective_of_two_swaps _ (φ₁ := φ₁) (φ₂ := φ₂)
    (by rw [hφ₁]; exact ⟨1, 2, by decide, rfl⟩)
    (by rw [hφ₂]; exact ⟨0, 2, by decide, rfl⟩) (by rw [hφ₁, hφ₂]; decide)

/-! ### 1. Simplex Uniqueness and Automorphisms of `T_{1,1,1}` and `T_{m,m,m}` -/

/-- A hat `hatTriangle i j m` with `IsAlmostRepParams j m` equals the `Dyadic`-convex hull of its
three vertices if and only if `j = 1` and `m = 1` (Section 5.1, L348–350). -/
theorem dyadicTriangleSet_eq_convexHull_vertices_hatTriangle_iff
    (i : ℤ) {j m : ℕ} (hjm : IsAlmostRepParams j m) :
    dyadicTriangleSet (hatTriangle i j m ((isAlmostRepParams_iff j m).mp hjm).1
        ((isAlmostRepParams_iff j m).mp hjm).2.1) =
      convexHull Dyadic (Set.range (hatTriangle i j m ((isAlmostRepParams_iff j m).mp hjm).1
        ((isAlmostRepParams_iff j m).mp hjm).2.1).points) ↔
    j = 1 ∧ m = 1 := by
  rcases (isAlmostRepParams_iff j m).mp hjm with ⟨hj, hm, hj_odd, hm_odd⟩
  constructor
  · intro heq
    have hm1 : m = 1 := by
      by_contra hm_ne; have hm_gt : 1 < m := by omega
      let p : DyadicPlane := ![(1 : Dyadic), 0]; have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hp_tri : p ∈ dyadicTriangleSet (hatTriangle i j m hj hm) :=
        mem_dyadicTriangleSet_hat_of_nonneg i hj hm p (w0 := 1 - 1 / (m : ℝ)) (w1 := 0)
          (w2 := 1 / (m : ℝ)) (sub_nonneg.mpr ((div_le_one hmR).mpr (by exact_mod_cast hm_gt.le)))
          le_rfl (div_nonneg zero_le_one hmR.le) (by ring)
          (by simp [p, Dyadic.toReal_one, hmR.ne']) (by simp [p, Dyadic.toReal_zero])
      rcases Convex.mem_convexHull_dyadic_iff_exists_finset.mp (heq ▸ hp_tri) with
        ⟨S, w, hw0, _, hS, hwsum⟩
      have hc (idx : Fin 2) : ∑ q ∈ S, w q * q idx = p idx := by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hwsum idx
      have hv1_0 : (hatTriangle i j m hj hm).points 1 ∈ S →
          w ((hatTriangle i j m hj hm).points 1) = 0 := fun hv1 ↦ by
        have hnn : ∀ q ∈ S, 0 ≤ w q * q 1 := fun q hq ↦ by
          rcases hS hq with ⟨r, rfl⟩; refine mul_nonneg (hw0 _ hq) ?_
          rcases fin3_cases r with rfl | rfl | rfl <;>
            simp [hatTriangle_points, hatVertices_zero, hatVertices_one, hatVertices_two]
        have hle := (Finset.single_le_sum hnn hv1).trans_eq (by simpa [p] using hc 1)
        have h0 := hnn _ hv1; rw [hatTriangle_points, hatVertices_one] at hle h0
        exact (mul_eq_zero.mp (le_antisymm (by simpa using hle) (by simpa using h0))).resolve_right
          (Nat.cast_ne_zero.mpr hj.ne')
      have h2 := exists_mem_of_sum_subset_range_eq_one hS (fun q ↦ w q * q 0) 2
        (fun r hr hm' ↦ by rcases fin3_cases r with rfl | rfl | rfl <;>
          first | rw [hv1_0 hm', zero_mul] | exact absurd rfl hr |
            simp [hatTriangle_points, hatVertices_zero]) (by simpa [p] using hc 0)
      rw [hatTriangle_points, hatVertices_two] at h2
      exact not_odd_nat_dvd_one hm_odd hm_gt (by simpa using h2)
    subst hm1; refine ⟨?_, rfl⟩
    by_contra hj_ne; have hj_ge : 3 ≤ j := by rcases hj_odd with ⟨r, rfl⟩; omega
    let k : ℤ := (2 * i + (j : ℤ)) / (j : ℤ); have hjZ : (0 : ℤ) < (j : ℤ) := by omega
    have := Int.emod_nonneg (2 * i + j) hjZ.ne'; have := Int.emod_lt_of_pos (2 * i + j) hjZ
    have := Int.ediv_mul_add_emod (2 * i + j) j
    let p : DyadicPlane := ![(k : Dyadic) * Dyadic.step 1, 1]
    have hjR : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    have hden : (0 : ℝ) < 2 * (j : ℝ) := mul_pos two_pos hjR
    have hp_tri : p ∈ dyadicTriangleSet (hatTriangle i j 1 hj hm) :=
      mem_dyadicTriangleSet_hat_of_nonneg i hj hm p
        (w0 := ((2 * i + 2 * (j : ℤ) - 2 - k * (j : ℤ) : ℤ) : ℝ) / (2 * j)) (w1 := 1 / (j : ℝ))
        (w2 := ((k * (j : ℤ) - 2 * i : ℤ) : ℝ) / (2 * j))
        (div_nonneg (by exact_mod_cast (by dsimp [k]; omega :
          (0 : ℤ) ≤ 2 * i + 2 * (j : ℤ) - 2 - k * (j : ℤ))) hden.le) (by positivity)
        (div_nonneg (by exact_mod_cast (by dsimp [k]; omega : (0 : ℤ) ≤ k * (j : ℤ) - 2 * i))
          hden.le) (by push_cast; field_simp [hjR.ne']; ring)
        (by simp [p, Dyadic.toReal_mul, Dyadic.toReal_intCast, Dyadic.toReal_step_one];
            field_simp [hjR.ne']; ring) (by simp [p, Dyadic.toReal_one, hjR.ne'])
    rcases Convex.mem_convexHull_dyadic_iff_exists_finset.mp (heq ▸ hp_tri) with
      ⟨S, w, _, _, hS, hwsum⟩
    have h1 := exists_mem_of_sum_subset_range_eq_one hS (fun q ↦ w q * q 1) 1
      (fun r hr _ ↦ by rcases fin3_cases r with rfl | rfl | rfl <;>
        first | exact absurd rfl hr | simp [hatTriangle_points, hatVertices_zero, hatVertices_two])
      (by simpa [p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hwsum 1)
    rw [hatTriangle_points, hatVertices_one] at h1
    exact not_odd_nat_dvd_one hj_odd (by omega) (by simpa using h1)
  · rintro ⟨rfl, rfl⟩; apply le_antisymm
    · intro x hx; rw [mem_dyadicTriangleSet_iff] at hx; rcases hx with ⟨w, hw1, hw01, hwx⟩
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1, Fin.sum_univ_three] at hwx
      have h1 : (x 1).toReal = w 1 := by
        simpa [toRealVec_apply, toRealTriangle_points, hatTriangle_points, hatVertices_zero,
          hatVertices_one, hatVertices_two, Dyadic.toReal_zero, Dyadic.toReal_one,
          Dyadic.toReal_natCast] using (congr_fun hwx 1).symm
      have h0 : (x 0).toReal = w 1 * (i : ℝ) + w 2 := by
        simpa [toRealVec_apply, toRealTriangle_points, hatTriangle_points, hatVertices_zero,
          hatVertices_one, hatVertices_two, Dyadic.toReal_zero, Dyadic.toReal_one,
          Dyadic.toReal_intCast, Dyadic.toReal_natCast] using (congr_fun hwx 0).symm
      let d1 : Dyadic := x 1; let d2 : Dyadic := x 0 - (i : Dyadic) * x 1
      let d0 : Dyadic := 1 - d1 - d2
      have hd2 : d2.toReal = w 2 := by
        simp [d2, Dyadic.toReal_sub, Dyadic.toReal_mul, Dyadic.toReal_intCast, h1, h0]; ring
      have hd0 : d0.toReal = w 0 := by
        have hw0 : w 0 = 1 - w 1 - w 2 := by rw [Fin.sum_univ_three] at hw1; linarith
        simp [d0, Dyadic.toReal_sub, Dyadic.toReal_one, d1, h1, hd2, hw0]
      have hnn : ∀ {d : Dyadic} {r : ℝ}, d.toReal = r → 0 ≤ r → 0 ≤ d := fun e h ↦ by
        rwa [← Dyadic.toReal_le_toReal, Dyadic.toReal_zero, e]
      let t := hatTriangle i 1 1 hj hm; let c : Fin 3 → Dyadic := ![d0, d1, d2]
      let wd := Function.extend t.points c 0
      have hwd : ∀ r, wd (t.points r) = c r := t.independent.injective.extend_apply c 0
      have hinj : Set.InjOn t.points (Finset.univ : Finset (Fin 3)) :=
        fun a _ b _ h ↦ t.independent.injective h
      refine Convex.mem_convexHull_dyadic_iff_exists_finset.mpr
        ⟨Finset.univ.image t.points, wd, fun q hq ↦ ?_, ?_,
          by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ], ?_⟩
      · rcases Finset.mem_image.mp hq with ⟨r, _, rfl⟩; rw [hwd]
        rcases fin3_cases r with rfl | rfl | rfl <;>
          [exact hnn hd0 (hw01 0).1; exact hnn h1 (hw01 1).1; exact hnn hd2 (hw01 2).1]
      · rw [Finset.sum_image hinj, Fin.sum_univ_three, hwd, hwd, hwd]; simp [c, d0]; ring
      · rw [Finset.sum_image hinj, Fin.sum_univ_three, hwd, hwd, hwd]; exact fin2_ext
          (by simp [t, hatTriangle_points, hatVertices_zero, hatVertices_one, hatVertices_two,
            c, d0, d1, d2]; ring)
          (by simp [t, hatTriangle_points, hatVertices_zero, hatVertices_one, hatVertices_two,
            c, d1])
    · exact convexHull_min (Set.range_subset_iff.mpr (point_mem_dyadicTriangleSet _))
        (convex_dyadicTriangleSet _)

/-- Among encoding triples `IsEncodingTriple i j m` (`1 ≤ i < 2j`, `i, j, m` odd), `T_{1,1,1}` is
the unique simplex and the unique representative hat isomorphic to `T_{1,1,1}` (L348–350). -/
theorem isSimplex_encodingTriple_iff {i : ℤ} {j m : ℕ} (h : IsEncodingTriple i j m) :
    (dyadicTriangleSet (hatTriangle i j m
        ((isAlmostRepParams_iff j m).mp
          ((isRepParams_iff i j m).mp ((isEncodingTriple_iff i j m).mp h).1).2).1
        ((isAlmostRepParams_iff j m).mp
          ((isRepParams_iff i j m).mp ((isEncodingTriple_iff i j m).mp h).1).2).2.1) =
        convexHull Dyadic (Set.range (hatTriangle i j m
          ((isAlmostRepParams_iff j m).mp
            ((isRepParams_iff i j m).mp ((isEncodingTriple_iff i j m).mp h).1).2).1
          ((isAlmostRepParams_iff j m).mp
            ((isRepParams_iff i j m).mp ((isEncodingTriple_iff i j m).mp h).1).2).2.1).points) ↔
      i = 1 ∧ j = 1 ∧ m = 1) ∧
    (Nonempty (CBModeIso
        (convex_dyadicTriangleSet (hatTriangle i j m
          ((isAlmostRepParams_iff j m).mp
            ((isRepParams_iff i j m).mp ((isEncodingTriple_iff i j m).mp h).1).2).1
          ((isAlmostRepParams_iff j m).mp
            ((isRepParams_iff i j m).mp ((isEncodingTriple_iff i j m).mp h).1).2).2.1))
        (convex_dyadicTriangleSet (hatTriangle 1 1 1 Nat.one_pos Nat.one_pos))) ↔
      i = 1 ∧ j = 1 ∧ m = 1) := by
  have henc := (isEncodingTriple_iff i j m).mp h; have hrep := (isRepParams_iff i j m).mp henc.1
  have halm := (isAlmostRepParams_iff j m).mp hrep.2
  have hi_eq : j = 1 → i = 1 := fun hj1 ↦ by
    have : 1 ≤ i ∧ i < 2 * (1 : ℤ) := by simpa [hj1] using henc.2
    omega
  refine ⟨?_, ⟨?_, fun ⟨hi, hj1, hm1⟩ ↦ by
    clear henc hrep halm; subst hi hj1 hm1; exact ⟨Convex.CommBinaryModeEquiv.refl _⟩⟩⟩
  · rw [dyadicTriangleSet_eq_convexHull_vertices_hatTriangle_iff i hrep.2]
    exact ⟨fun ⟨hj1, hm1⟩ ↦ ⟨hi_eq hj1, hj1, hm1⟩, fun ⟨_, hj1, hm1⟩ ↦ ⟨hj1, hm1⟩⟩
  · rintro ⟨φ⟩
    have harea := (triangleArea_cbModeIso_eq_of_almostRep halm.1 halm.2.1 Nat.one_pos Nat.one_pos
      halm.2.2.1 halm.2.2.2 odd_one odd_one φ).1
    have hj1 : j = 1 := Nat.eq_one_of_mul_eq_one_right (by simpa using harea)
    exact ⟨hi_eq hj1, hj1, Nat.eq_one_of_mul_eq_one_left (by simpa using harea)⟩

/-- The simplex `T_{1,1,1}` is isomorphic to `T_{1,1,2,0}` (L348–349). -/
theorem cbModeIso_hatTriangle_one_one_one_hat_one_one_two :
    Nonempty (CBModeIso (convex_dyadicTriangleSet (hatTriangle 1 1 1 Nat.one_pos Nat.one_pos))
      (convex_dyadicTriangleSet (hatTriangle 1 1 2 Nat.one_pos (by decide)))) := by
  let M : Matrix (Fin 2) (Fin 2) Dyadic := mat2 2 0 (-1) 1
  exact cbModeIso_hatTriangle_of_mat2 _ _ _ _ M
    (by rw [det_mat2, zero_mul, sub_zero]; norm_num; exact Dyadic.isUnit_two) (forall_fin3
      (fin2_ext (by simp [M]) (by simp [M])) (fin2_ext (by simp [M]; norm_num) (by simp [M]))
      (fin2_ext (by simp [M]) (by simp [M])))

/-- The simplex `T_{1,1,1}` is isomorphic to the right hat `T_{1,1}` (L348–349). -/
theorem cbModeIso_hatTriangle_one_one_one_rightHat_one_one :
    Nonempty (CBModeIso (convex_dyadicTriangleSet (hatTriangle 1 1 1 Nat.one_pos Nat.one_pos))
      (convex_dyadicTriangleSet (rightHat 1 1 Nat.one_pos Nat.one_pos))) :=
  cbModeIso_hatTriangle_mmm_rightHat Nat.one_pos

/-- The boundary type of the representative simplex `T_{1,1,1}` is `(1, 1, 1)` (L349). -/
theorem boundaryType_hatTriangle_one_one_one :
    boundaryType (hatTriangle 1 1 1 Nat.one_pos Nat.one_pos) = (1, 1, 1) := by
  rw [boundaryType_hatTriangle 1 Nat.one_pos Nat.one_pos odd_one odd_one]; norm_num

/-- Lemma `L:autssimplex` (L353–362): the representative simplex `T_{1,1,1}` has precisely six
automorphisms, realizing all permutations of its vertices (`S_3 ≃ D_3`). -/
theorem triangleAut_hatTriangle_one_one_one :
    let t := hatTriangle 1 1 1 Nat.one_pos Nat.one_pos
    Function.Bijective (autPermHom t) ∧ Nonempty (TriangleAut t ≃* Equiv.Perm (Fin 3)) ∧
      Nonempty (TriangleAut t ≃* DihedralGroup 3) ∧ Nat.card (TriangleAut t) = 6 :=
  triangleAut_hatTriangle_mmm_aux Nat.one_pos

/-- Isomorphism chain for positive `m` (L364–366):
`T_{m,m,m} ≅ T_{m,m} ≅ T_{0,m,2m,0} ≅ T_{m,m,2m,0}`. -/
theorem cbModeIso_hatTriangle_mmm_chain {m : ℕ} (hm : 0 < m) :
    Nonempty (CBModeIso (convex_dyadicTriangleSet (hatTriangle (m : ℤ) m m hm hm))
      (convex_dyadicTriangleSet (rightHat m m hm hm))) ∧
    Nonempty (CBModeIso (convex_dyadicTriangleSet (rightHat m m hm hm))
      (convex_dyadicTriangleSet (hatTriangle 0 m (2 * m) hm (by omega)))) ∧
    Nonempty (CBModeIso (convex_dyadicTriangleSet (hatTriangle 0 m (2 * m) hm (by omega)))
      (convex_dyadicTriangleSet (hatTriangle (m : ℤ) m (2 * m) hm (by omega)))) := by
  refine ⟨cbModeIso_hatTriangle_mmm_rightHat hm, ?_, ?_⟩
  · rw [rightHat_def]; let M : Matrix (Fin 2) (Fin 2) Dyadic := mat2 2 0 0 1
    exact cbModeIso_hatTriangle_of_mat2 _ _ _ _ M
      (by rw [det_mat2, zero_mul, sub_zero]; norm_num; exact Dyadic.isUnit_two) (forall_fin3
        (fin2_ext (by simp [M]) (by simp [M])) (fin2_ext (by simp [M]) (by simp [M]))
        (fin2_ext (by simp [M]; ring) (by simp [M])))
  · let M : Matrix (Fin 2) (Fin 2) Dyadic := mat2 1 0 1 1
    exact cbModeIso_hatTriangle_of_mat2 _ _ _ _ M (by rw [det_mat2]; norm_num) fun v ↦ by
      rcases fin3_cases v with rfl | rfl | rfl <;> exact fin2_ext (by simp [M]) (by simp [M])

/-- Lemma `L:mmm` (L371–383): for every positive `m`, `T_{m,m,m}` has six automorphisms,
realizing all vertex permutations (`S_3 ≃ D_3`). -/
theorem triangleAut_hatTriangle_mmm {m : ℕ} (hm : 0 < m) :
    let t := hatTriangle (m : ℤ) m m hm hm
    Function.Bijective (autPermHom t) ∧ Nonempty (TriangleAut t ≃* Equiv.Perm (Fin 3)) ∧
      Nonempty (TriangleAut t ≃* DihedralGroup 3) ∧ Nat.card (TriangleAut t) = 6 :=
  triangleAut_hatTriangle_mmm_aux hm

/-! ### 2. Side-Type Constraints on Automorphisms -/

/-- Lemma `L:sidetypes` (L387–396): a nontrivial automorphism forces equal side types; a 3-cycle
equates all three, while a transposition `Equiv.swap u v` fixing `w` equates the two sides
incident to `w`. -/
theorem sideType_eq_of_nontrivial_triangleAut (t : DyadicTriangle) (φ : TriangleAut t)
    (hφ : φ ≠ 1) :
    (sideType (t.points 0) (t.points 1) = sideType (t.points 1) (t.points 2) ∨
      sideType (t.points 1) (t.points 2) = sideType (t.points 2) (t.points 0) ∨
      sideType (t.points 2) (t.points 0) = sideType (t.points 0) (t.points 1)) ∧
    ((∀ v : Fin 3, autPermHom t φ v ≠ v) →
      sideType (t.points 0) (t.points 1) = sideType (t.points 1) (t.points 2) ∧
      sideType (t.points 1) (t.points 2) = sideType (t.points 2) (t.points 0)) ∧
    (∀ u v w : Fin 3, u ≠ v → w ≠ u → w ≠ v → autPermHom t φ = Equiv.swap u v →
      sideType (t.points w) (t.points u) = sideType (t.points w) (t.points v)) := by
  have hsymm a b := sideType_symm (t.points a) (t.points b)
  have hsw : ∀ u v w : Fin 3, u ≠ v → w ≠ u → w ≠ v → autPermHom t φ = Equiv.swap u v →
      sideType (t.points w) (t.points u) = sideType (t.points w) (t.points v) := by
    intro u v w _ hwu hwv hsw
    have hs := sideType_autPermHom_eq φ hwu
    rw [hsw, Equiv.swap_apply_of_ne_of_ne hwu hwv, Equiv.swap_apply_left] at hs; exact hs.symm
  have h3 : (∀ v : Fin 3, autPermHom t φ v ≠ v) →
      sideType (t.points 0) (t.points 1) = sideType (t.points 1) (t.points 2) ∧
      sideType (t.points 1) (t.points 2) = sideType (t.points 2) (t.points 0) := by
    intro hnf; generalize hσ : autPermHom t φ = σ; rw [hσ] at hnf
    have h01 : sideType (t.points (σ 0)) (t.points (σ 1)) = sideType (t.points 0) (t.points 1) :=
      hσ ▸ sideType_autPermHom_eq φ (by decide)
    have h12 : sideType (t.points (σ 1)) (t.points (σ 2)) = sideType (t.points 1) (t.points 2) :=
      hσ ▸ sideType_autPermHom_eq φ (by decide)
    rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;>
      first | exact absurd rfl (hnf 0) | exact absurd (by decide) (hnf 2) |
        exact absurd (by decide) (hnf 1) |
        (rw [ha, hb] at h01; rw [hb, hc] at h12; exact ⟨h01.symm, h12.symm⟩) |
        (rw [ha, hb] at h01; rw [hb, hc] at h12; exact ⟨h12, h12.symm.trans h01.symm⟩)
  refine ⟨?_, h3, hsw⟩
  rcases perm_fin3_cases (autPermHom t φ) with h | h | h | h | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact absurd (autPermHom_injective t (by rw [h, map_one])) hφ
  · refine Or.inr (Or.inl ((hsymm 1 2).trans (hsw 0 1 2 ?_ ?_ ?_ h).symm)) <;> decide
  · refine Or.inl ((hsymm 0 1).trans (hsw 0 2 1 ?_ ?_ ?_ h)) <;> decide
  · refine Or.inr (Or.inr ((hsymm 2 0).trans (hsw 1 2 0 ?_ ?_ ?_ h).symm)) <;> decide
  all_goals exact Or.inl (h3 (forall_fin3 (by simp [h0]) (by simp [h1]) (by simp [h2]))).1

/-- Corollary `C:difftypes` (L399–402): a dyadic triangle with pairwise distinct side types has
only the trivial automorphism. -/
theorem card_triangleAut_eq_one_of_pairwise_ne_sideTypes (t : DyadicTriangle)
    (h01 : sideType (t.points 0) (t.points 1) ≠ sideType (t.points 1) (t.points 2))
    (h12 : sideType (t.points 1) (t.points 2) ≠ sideType (t.points 2) (t.points 0))
    (h20 : sideType (t.points 2) (t.points 0) ≠ sideType (t.points 0) (t.points 1)) :
    Nat.card (TriangleAut t) = 1 ∧ ∀ φ : TriangleAut t, φ = 1 := by
  have hall : ∀ φ : TriangleAut t, φ = 1 := fun φ ↦ by
    by_contra hφ
    rcases (sideType_eq_of_nontrivial_triangleAut t φ hφ).1 with h | h | h <;>
      first | exact h01 h | exact h12 h | exact h20 h
  have : Subsingleton (TriangleAut t) := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
  exact ⟨Nat.card_unique, hall⟩

/-- Corollary `C:twoequal` (L406–412): if two side types incident to `w` are equal and distinct
from the opposite side `[u, v]`, then `TriangleAut t` has order `≤ 2`, and any nontrivial
automorphism fixes `w` and swaps `u, v`. -/
theorem card_triangleAut_le_two_of_two_equal_sideTypes (t : DyadicTriangle)
    {u v w : Fin 3} (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (heq : sideType (t.points w) (t.points u) = sideType (t.points w) (t.points v))
    (hne : sideType (t.points w) (t.points u) ≠ sideType (t.points u) (t.points v)) :
    Nat.card (TriangleAut t) ≤ 2 ∧
      (∀ φ₁ φ₂ : TriangleAut t, φ₁ ≠ 1 → φ₂ ≠ 1 → φ₁ = φ₂) ∧
      (∀ φ : TriangleAut t, φ ≠ 1 → autPermHom t φ = Equiv.swap u v) := by
  have hswap : ∀ φ : TriangleAut t, φ ≠ 1 → autPermHom t φ = Equiv.swap u v := by
    intro φ hφ; let σ := autPermHom t φ
    have hσ1 : σ ≠ 1 := fun h ↦ hφ (autPermHom_injective t (by simpa [σ] using h))
    have hnf_false : ¬ (∀ x : Fin 3, σ x ≠ x) := fun hnofix ↦ by
      obtain ⟨ha, hb⟩ := (sideType_eq_of_nontrivial_triangleAut t φ hφ).2.1 hnofix
      have hall : ∀ a b : Fin 3, a ≠ b →
          sideType (t.points a) (t.points b) = sideType (t.points 2) (t.points 0) := fun a b hab ↦
        by fin_cases a <;> fin_cases b <;> simp_all [sideType_symm (t.points 1) (t.points 0),
          sideType_symm (t.points 0) (t.points 2), sideType_symm (t.points 2) (t.points 1)]
      exact hne ((hall w u hwu).trans (hall u v huv).symm)
    obtain ⟨x, hx⟩ : ∃ x : Fin 3, σ x = x := by by_contra h; push Not at h; exact hnf_false h
    have hxu : x = u ∨ x = v ∨ x = w := by
      fin_cases x <;> fin_cases u <;> fin_cases v <;> fin_cases w <;> revert huv hwu hwv <;> decide
    have hst := (sideType_eq_of_nontrivial_triangleAut t φ hφ).2.2
    rcases hxu with rfl | rfl | rfl
    · exact absurd ((sideType_symm (t.points w) (t.points x)).trans
        (hst w v x hwv hwu.symm huv (perm_fin3_eq_swap_of_fix hwu.symm hwv huv.symm hσ1 hx))) hne
    · exact absurd (heq.trans ((sideType_symm (t.points w) (t.points x)).trans ((hst w u x hwu
        hwv.symm huv.symm (perm_fin3_eq_swap_of_fix hwv.symm hwu huv hσ1 hx)).trans
        (sideType_symm (t.points x) (t.points u))))) hne
    · exact perm_fin3_eq_swap_of_fix hwu huv hwv.symm hσ1 hx
  have huniq : ∀ φ₁ φ₂ : TriangleAut t, φ₁ ≠ 1 → φ₂ ≠ 1 → φ₁ = φ₂ := fun φ₁ φ₂ h1 h2 ↦
    autPermHom_injective t ((hswap φ₁ h1).trans (hswap φ₂ h2).symm)
  exact ⟨card_triangleAut_le_two_of_unique huniq, huniq, hswap⟩

/-! ### 3. Automorphisms of `T_{m,j,2m,0}` and `T_{m,km,2m,0}` -/

/-- Side type of the base `[(0,0), (2m,0)]` for odd `m` equals `m` (Example `Ex:rrm`,
L417–422). -/
theorem sideType_zero_two_mul_odd {m : ℕ} (hm_odd : Odd m) :
    sideType ![0, 0] ![((2 * m : ℕ) : Dyadic), 0] = m := by
  let M : Matrix (Fin 2) (Fin 2) Dyadic := mat2 (Dyadic.step 1) 0 0 1
  have hM : IsUnit M.det := by
    rw [det_mat2, mul_one, zero_mul, sub_zero]; exact Dyadic.isUnit_step 1
  let Φ := rowAffineEquiv M hM 0
  have h0 : Φ ![0, 0] = ![0, 0] := by simp [Φ, rowAffineEquiv_apply, M]
  have h2 : Φ ![((2 * m : ℕ) : Dyadic), 0] = ![(m : Dyadic), 0] := by
    rw [rowAffineEquiv_apply, vadd_eq_add, zero_add]; simp only [M, vecMul_mat2]
    refine fin2_ext ?_ (by simp)
    dsimp; rw [mul_zero, add_zero, Nat.cast_mul, Nat.cast_ofNat, mul_assoc,
      mul_comm (m : Dyadic), ← mul_assoc, Dyadic.two_mul_step_one, one_mul]
  have hne : (![0, 0] : DyadicPlane) ≠ ![((2 * m : ℕ) : Dyadic), 0] := fun h ↦ by
    have hm : 0 < m := hm_odd.pos
    have : 0 = 2 * m := by exact_mod_cast (by simpa using congrArg Dyadic.toRat (congr_fun h 0))
    omega
  have hinv := sideType_affineEquiv_image Φ hne; rw [h0, h2] at hinv; rw [← hinv]
  simpa [Int.gcd_zero_right, Int.natAbs_natCast] using
    sideType_int_vec_of_odd_left ![0, 0] (0 : ℤ) (odd_intCast hm_odd)

/-- Boundary type of `hatTriangle m j (2 * m)` for positive odd `j, m` is `(m.gcd j, m.gcd j, m)`
(Example `Ex:rrm`, L422–423). -/
theorem boundaryType_hatTriangle_m_j_two_mul {m j : ℕ} (hm : 0 < m) (hj : 0 < j)
    (hm_odd : Odd m) (hj_odd : Odd j) :
    boundaryType (hatTriangle (m : ℤ) j (2 * m) hj (by omega)) = (m.gcd j, m.gcd j, m) := by
  rw [boundaryType_def]
  simp only [hatTriangle_points, hatVertices_zero, hatVertices_one, hatVertices_two]
  have h01 : sideType ![0, 0] ![((m : ℤ) : Dyadic), (j : Dyadic)] = m.gcd j := by
    simpa using sideType_int_vec_of_odd_right ![0, 0] (m : ℤ) (odd_intCast hj_odd)
  have h12 : sideType ![((m : ℤ) : Dyadic), (j : Dyadic)] ![((2 * m : ℕ) : Dyadic), 0] =
      m.gcd j := by
    have hv : ![((2 * m : ℕ) : Dyadic), 0] = ![((m : ℤ) : Dyadic), (j : Dyadic)] +
        ![((m : ℤ) : Dyadic), ((-(j : ℤ) : ℤ) : Dyadic)] := fin2_ext
      (by dsimp; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring) (by simp)
    rw [hv, sideType_int_vec_of_odd_right _ (m : ℤ) (odd_intCast hj_odd).neg, Int.gcd_neg]; rfl
  rw [h01, h12, sideType_symm, sideType_zero_two_mul_odd hm_odd]

private lemma triangleAut_eq_two_of_sideTypes_and_swap {t : DyadicTriangle}
    {u v w : Fin 3} (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (heq : sideType (t.points w) (t.points u) = sideType (t.points w) (t.points v))
    (hne : sideType (t.points w) (t.points u) ≠ sideType (t.points u) (t.points v))
    {φ : TriangleAut t} (hφ : autPermHom t φ = Equiv.swap u v) :
    Nat.card (TriangleAut t) = 2 ∧ Nonempty (TriangleAut t ≃* Multiplicative (ZMod 2)) ∧
      ∀ ψ : TriangleAut t, ψ ≠ 1 → ψ = φ := by
  obtain ⟨hle, huniq, _⟩ := card_triangleAut_le_two_of_two_equal_sideTypes t huv hwu hwv heq hne
  have hφ_ne : φ ≠ 1 := fun h1 ↦ by
    have hsw : (Equiv.swap u v) u = u := by rw [← hφ, h1, map_one]; rfl
    exact huv ((Equiv.swap_apply_left u v).symm.trans hsw).symm
  have hcard := card_triangleAut_eq_two_of_le_two hle hφ_ne
  exact ⟨hcard, triangleAut_mulEquiv_zmod_two_of_card_eq_two t hcard,
    fun ψ hψ ↦ huniq ψ φ hψ hφ_ne⟩

/-- Example `Ex:rrm` (L417–426): `hatTriangle m j (2 * m)` always has the reflection automorphism
`φ_B : (x, y) ↦ (2m - x, y)` swapping `A` and `C`; if `m.gcd j ≠ m` then `|Aut| = 2` with
unique nontrivial automorphism `φ_B`, while if `m.gcd j = m` then `j = k * m` (`k > 0` odd) and
its boundary type is `(m, m, m)`. -/
theorem aut_hatTriangle_m_j_two_mul {m j : ℕ} (hm : 0 < m) (hj : 0 < j)
    (hm_odd : Odd m) (hj_odd : Odd j) :
    let t := hatTriangle (m : ℤ) j (2 * m) hj (by omega)
    ∃ φB : TriangleAut t, autPermHom t φB = Equiv.swap 0 2 ∧
      (m.gcd j ≠ m → Nat.card (TriangleAut t) = 2 ∧
        Nonempty (TriangleAut t ≃* Multiplicative (ZMod 2)) ∧
        ∀ ψ : TriangleAut t, ψ ≠ 1 → ψ = φB) ∧
      (m.gcd j = m → (∃ k : ℕ, 0 < k ∧ Odd k ∧ j = k * m) ∧
        boundaryType t = (m, m, m)) := by
  let t := hatTriangle (m : ℤ) j (2 * m) hj (by omega)
  let M : Matrix (Fin 2) (Fin 2) Dyadic := mat2 (-1) 0 0 1
  obtain ⟨φB, hφB⟩ := exists_triangleAut_with_perm_of_mat2 (m : ℤ) hj (by omega : 0 < 2 * m)
    (σ := Equiv.swap 0 2) M (by rw [det_mat2]; norm_num) ![((2 * m : ℕ) : Dyadic), 0]
    (forall_fin3_eq_swap 2 1 0 (fin2_ext (by simp [M]) (by simp [M]))
      (fin2_ext (by simp [M, Nat.cast_mul]; ring) (by simp [M]))
      (fin2_ext (by simp [M]) (by simp [M])))
  refine ⟨φB, hφB, ?_, ?_⟩
  · intro hne
    have hbt := boundaryType_hatTriangle_m_j_two_mul hm hj hm_odd hj_odd
    rw [boundaryType_def] at hbt
    obtain ⟨hs01, hs12, hs20⟩ := by simpa only [Prod.mk.injEq] using hbt
    exact triangleAut_eq_two_of_sideTypes_and_swap (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)
      (by rw [sideType_symm, hs01, hs12]) (by rw [sideType_symm (t.points 1) (t.points 0), hs01,
        sideType_symm (t.points 0) (t.points 2), hs20]; exact hne) hφB
  · intro hgcd
    have hbt := boundaryType_hatTriangle_m_j_two_mul hm hj hm_odd hj_odd; rw [hgcd] at hbt
    rcases hgcd ▸ Nat.gcd_dvd_right m j with ⟨k, rfl⟩
    exact ⟨⟨k, Nat.pos_of_mul_pos_left hj, (Nat.odd_mul.mp hj_odd).2, mul_comm m k⟩, hbt⟩

/-- Proposition `P:sixauts` (L429–432): for positive odd `m, k`, `hatTriangle m (k * m) (2 * m)`
has `6` automorphisms (`≃* S_3 ≃* D_3`) when `k = 1` or `k = 3`, and `2` automorphisms
(`≃* ZMod 2`, generated by `φ_B`) otherwise. -/
theorem triangleAut_hatTriangle_m_km_two_m {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hm_odd : Odd m) (hk_odd : Odd k) :
    let t := hatTriangle (m : ℤ) (k * m) (2 * m) (Nat.mul_pos hk hm) (by omega)
    (k ≠ 1 ∧ k ≠ 3 → Nat.card (TriangleAut t) = 2 ∧
      Nonempty (TriangleAut t ≃* Multiplicative (ZMod 2)) ∧
      ∃ φB : TriangleAut t, autPermHom t φB = Equiv.swap 0 2 ∧
        ∀ ψ : TriangleAut t, ψ ≠ 1 → ψ = φB) ∧
    (k = 1 ∨ k = 3 → Function.Bijective (autPermHom t) ∧
      Nonempty (TriangleAut t ≃* Equiv.Perm (Fin 3)) ∧
      Nonempty (TriangleAut t ≃* DihedralGroup 3) ∧ Nat.card (TriangleAut t) = 6) := by
  let t := hatTriangle (m : ℤ) (k * m) (2 * m) (Nat.mul_pos hk hm) (by omega)
  obtain ⟨φB, hφB, _, _⟩ :=
    aut_hatTriangle_m_j_two_mul hm (Nat.mul_pos hk hm) hm_odd (hk_odd.mul hm_odd)
  have hφB_ne : φB ≠ 1 := fun h1 ↦ absurd (by rw [← hφB, h1, map_one] :
    Equiv.swap (0 : Fin 3) 2 = 1) (by decide)
  constructor
  · rintro ⟨hk1, hk3⟩
    have hnoA : ¬ ∃ φA : TriangleAut t, autPermHom t φA = Equiv.swap 1 2 := by
      rintro ⟨φA, hφA⟩
      let Φ := affineEquivOfCBModeIso φA.toIso; let M := rowMatrixOfAffineEquiv Φ
      have hpts : ∀ v : Fin 3, Φ (t.points v) = t.points (Equiv.swap 1 2 v) := fun v ↦
        (affineEquivOfCBModeIso_apply φA.toIso ⟨t.points v, point_mem_dyadicTriangleSet t v⟩).trans
          (by rw [← hφA]; exact autPermHom_apply t φA v)
      have h0 : Φ 0 = 0 := by
        simpa [t, hatTriangle_points, hatVertices_zero,
          show (![0, 0] : DyadicPlane) = 0 from fin2_ext rfl rfl,
          show (Equiv.swap (1 : Fin 3) 2) 0 = 0 from by decide] using hpts 0
      have hx (v r : Fin 3) (hsw : Equiv.swap (1 : Fin 3) 2 v = r) :
          (Matrix.vecMul (t.points v) M) 0 = (t.points r) 0 := by
        simpa [affineEquiv_apply_eq_vecMul, h0, hsw] using congr_fun (hpts v) 0
      have h2 := hx 2 1 (by decide)
      simp only [t, hatTriangle_points, hatVertices_two, hatVertices_one, Matrix.vecMul,
        dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
        add_zero, Nat.cast_mul, Nat.cast_ofNat] at h2
      have hm_ne : (m : Dyadic) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have h2_0 : 2 * M 0 0 = 1 := mul_left_cancel₀ hm_ne (by linear_combination h2)
      have h1 := hx 1 2 (by decide)
      simp only [t, hatTriangle_points, hatVertices_one, hatVertices_two, Matrix.vecMul,
        dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_mul,
        Nat.cast_ofNat] at h1
      have hk_dvd : ((k : ℤ) : Dyadic) ∣ ((3 : ℤ) : Dyadic) := ⟨2 * M 1 0, by
        simpa using mul_left_cancel₀ hm_ne (by linear_combination -2 * h1 + (m : Dyadic) * h2_0 :
          (m : Dyadic) * 3 = (m : Dyadic) * ((k : Dyadic) * (2 * M 1 0)))⟩
      have hkle := Int.le_of_dvd (by norm_num)
        ((Dyadic.dvd_intCast_iff_of_odd (odd_intCast hk_odd)).mp hk_dvd)
      rcases hk_odd with ⟨r, rfl⟩; omega
    have hall : ∀ ψ : TriangleAut t, ψ ≠ 1 → ψ = φB := fun ψ hψ ↦ by
      by_contra hψB
      rcases perm_fin3_cases (autPermHom t ψ) with h | h | h | h | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact hψ (autPermHom_injective t (by simpa using h))
      · exact hnoA ⟨φB * ψ * φB, by rw [map_mul, map_mul, hφB, h]; decide⟩
      · exact hψB (autPermHom_injective t (by rw [hφB]; exact h))
      · exact hnoA ⟨ψ, h⟩
      · exact hnoA ⟨ψ * φB, by
          rw [map_mul, hφB]; exact perm_fin3_eq (a := 0) (b := 2) (c := 1)
            (by simp [h2]) (by simp [show Equiv.swap (0 : Fin 3) 2 1 = 1 from by decide, h1])
            (by simp [h0])⟩
      · exact hnoA ⟨φB * ψ, by
          rw [map_mul, hφB]; exact perm_fin3_eq (a := 0) (b := 2) (c := 1)
            (by simp [h0]) (by simp [h1])
            (by rw [Equiv.Perm.coe_mul, Function.comp_apply, h2]; decide)⟩
    have hcard := card_triangleAut_eq_two_of_le_two
      (card_triangleAut_le_two_of_unique fun a b ha hb ↦ (hall a ha).trans (hall b hb).symm)
      hφB_ne
    exact ⟨hcard, triangleAut_mulEquiv_zmod_two_of_card_eq_two t hcard, φB, hφB, hall⟩
  · intro hk13
    obtain ⟨b, hkb⟩ : ∃ b : ℕ, k * b = 3 := by
      rcases hk13 with rfl | rfl <;> [exact ⟨3, by norm_num⟩; exact ⟨1, by norm_num⟩]
    let M : Matrix (Fin 2) (Fin 2) Dyadic := mat2 (Dyadic.step 1) ((k : Dyadic) * Dyadic.step 1)
      ((b : Dyadic) * Dyadic.step 1) (-(Dyadic.step 1))
    have hM : IsUnit M.det := by
      rw [show M.det = -1 by
        dsimp [M]; rw [det_mat2]; apply Dyadic.ext
        have hkbQ : (k : ℚ) * (b : ℚ) = 3 := by exact_mod_cast hkb
        simp only [Dyadic.toRat_sub, Dyadic.toRat_mul, Dyadic.toRat_neg, Dyadic.toRat_natCast,
          Dyadic.toRat_step_one, Dyadic.toRat_one]; linear_combination -(1 / 4 : ℚ) * hkbQ]
      exact isUnit_one.neg
    obtain ⟨φA, hφA⟩ := exists_triangleAut_with_perm_of_mat2 (m : ℤ) (Nat.mul_pos hk hm)
      (by omega : 0 < 2 * m) (σ := Equiv.swap 1 2) M hM 0
      (forall_fin3_eq_swap 0 2 1 (fin2_ext (by simp [M]) (by simp [M]))
        (fin2_ext (by
          simp only [zero_add, hatVertices_one, hatVertices_two, M, vecMul_mat2,
            Matrix.cons_val_zero]; apply Dyadic.ext
          simp only [Dyadic.toRat_add, Dyadic.toRat_mul, Dyadic.toRat_natCast,
            Dyadic.toRat_intCast, Dyadic.toRat_step_one, Nat.cast_mul]
          have hkbQ : (k : ℚ) * (b : ℚ) = 3 := by exact_mod_cast hkb
          linear_combination (1 / 2 : ℚ) * (m : ℚ) * hkbQ) (by simp [M]; ring))
        (fin2_ext
          (by
            simp only [zero_add, hatVertices_two, hatVertices_one, M, vecMul_mat2,
              Matrix.cons_val_zero, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast,
              Pi.add_apply, Pi.zero_apply]
            apply Dyadic.ext
            simp only [Dyadic.toRat_add, Dyadic.toRat_mul, Dyadic.toRat_natCast,
              Dyadic.toRat_zero, Dyadic.toRat_step_one, Dyadic.toRat_ofNat]; ring)
          (by
            simp only [zero_add, hatVertices_two, hatVertices_one, M, vecMul_mat2,
              Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_mul, Nat.cast_ofNat,
              Int.cast_natCast, Pi.add_apply, Pi.zero_apply]
            apply Dyadic.ext
            simp only [Dyadic.toRat_add, Dyadic.toRat_mul, Dyadic.toRat_neg,
              Dyadic.toRat_natCast, Dyadic.toRat_zero, Dyadic.toRat_step_one,
              Dyadic.toRat_ofNat]; ring)))
    exact triangleAut_bijective_of_two_swaps _ (φ₁ := φB) (φ₂ := φA)
      (by rw [hφB]; exact ⟨0, 2, by decide, rfl⟩)
      (by rw [hφA]; exact ⟨1, 2, by decide, rfl⟩) (by rw [hφB, hφA]; decide)

private lemma cbModeIso_hatTriangle_m_km_two_m_of_eq {m k : ℕ} {i₂ : ℤ} {c : ℕ}
    (hm : 0 < m) (hk : 0 < k)
    (hi₂ : ((m : ℚ) + (k * m : ℚ) * (c : ℚ)) * (1 / 2 : ℚ) = (i₂ : ℚ)) :
    Nonempty (CBModeIso (convex_dyadicTriangleSet (hatTriangle (m : ℤ) (k * m) (2 * m)
        (Nat.mul_pos hk hm) (by omega)))
      (convex_dyadicTriangleSet (hatTriangle i₂ (k * m) m (Nat.mul_pos hk hm) hm))) := by
  let M : Matrix (Fin 2) (Fin 2) Dyadic :=
    mat2 (Dyadic.step 1) 0 ((c : Dyadic) * Dyadic.step 1) 1
  exact cbModeIso_hatTriangle_of_mat2 _ _ _ _ M
    (by rw [det_mat2, mul_one, zero_mul, sub_zero]; exact Dyadic.isUnit_step 1) (forall_fin3
      (fin2_ext (by simp [M]) (by simp [M]))
      (fin2_ext (by
        simp only [hatVertices_one, M, vecMul_mat2, Matrix.cons_val_zero]; apply Dyadic.ext
        simp only [Dyadic.toRat_add, Dyadic.toRat_mul, Dyadic.toRat_natCast, Dyadic.toRat_intCast,
          Dyadic.toRat_step_one]; push_cast; linear_combination hi₂) (by simp [M]))
      (fin2_ext (by
        simp only [hatVertices_two, M, vecMul_mat2, Matrix.cons_val_zero]; apply Dyadic.ext
        simp [Dyadic.toRat_ofNat, Dyadic.toRat_natCast, Dyadic.toRat_step_one]; ring)
        (by simp [M])))

/-- Remark 5.8 (L476–481, `k = 4 * l + 1`): `T_{m, km, 2m, 0} ≅ T_{(1 + 2l)m, km, m}`. -/
theorem cbModeIso_hatTriangle_m_km_two_m_four_add_one {m k l : ℕ} (hm : 0 < m)
    (hk : k = 4 * l + 1) :
    Nonempty (CBModeIso (convex_dyadicTriangleSet (hatTriangle (m : ℤ) (k * m) (2 * m)
        (Nat.mul_pos (by omega) hm) (by omega)))
      (convex_dyadicTriangleSet (hatTriangle ((1 + 2 * (l : ℤ)) * (m : ℤ)) (k * m) m
        (Nat.mul_pos (by omega) hm) hm))) :=
  cbModeIso_hatTriangle_m_km_two_m_of_eq hm (by omega) (c := 1) (by rw [hk]; push_cast; ring)

/-- Remark 5.8 (L476–481, `k = 4 * l + 3`): `T_{m, km, 2m, 0} ≅ T_{(5 + 6l)m, km, m}`. -/
theorem cbModeIso_hatTriangle_m_km_two_m_four_add_three {m k l : ℕ} (hm : 0 < m)
    (hk : k = 4 * l + 3) :
    Nonempty (CBModeIso (convex_dyadicTriangleSet (hatTriangle (m : ℤ) (k * m) (2 * m)
        (Nat.mul_pos (by omega) hm) (by omega)))
      (convex_dyadicTriangleSet (hatTriangle ((5 + 6 * (l : ℤ)) * (m : ℤ)) (k * m) m
        (Nat.mul_pos (by omega) hm) hm))) :=
  cbModeIso_hatTriangle_m_km_two_m_of_eq hm (by omega) (c := 3) (by rw [hk]; push_cast; ring)

/-! ### 4. Automorphisms of Right Hats `T_{j,m}` (Section 5.2) -/

/-- Boundary type of the right hat `rightHat j m` for positive odd `j, m` is `(j, j.gcd m, m)`
(Section 5.2, L494). -/
theorem boundaryType_rightHat {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hj_odd : Odd j) (hm_odd : Odd m) :
    boundaryType (rightHat j m hj hm) = (j, j.gcd m, m) := by
  rw [rightHat_def, boundaryType_hatTriangle 0 hj hm hj_odd hm_odd]; simp [Int.gcd_comm]

/-- If `j ∣ m` (`j, m > 0`), `rightHat j m` admits a reflection automorphism fixing `B = (0, j)`
and exchanging `A = (0, 0)` and `C = (m, 0)` (L496–527). -/
theorem exists_aut_rightHat_of_dvd {j m : ℕ} (hj : 0 < j) (hm : 0 < m) (hdvd : j ∣ m) :
    ∃ φ : TriangleAut (rightHat j m hj hm),
      autPermHom (rightHat j m hj hm) φ = Equiv.swap 0 2 := by
  rcases hdvd with ⟨k, rfl⟩; rw [rightHat_def]
  let M : Matrix (Fin 2) (Fin 2) Dyadic := mat2 (-1) 0 (-(k : Dyadic)) 1
  refine exists_triangleAut_with_perm_of_mat2 0 hj hm (σ := Equiv.swap 0 2) M
    (by rw [det_mat2]; norm_num) ![((j * k : ℕ) : Dyadic), 0] (forall_fin3_eq_swap 2 1 0
      (fin2_ext (by simp [M]) (by simp [M]))
      (fin2_ext (by simp [M, Nat.cast_mul]) (by simp [M])) (fin2_ext (by simp [M]) (by simp [M])))

/-- Symmetrically, if `m ∣ j` (`j, m > 0`), `rightHat j m` admits an automorphism fixing
`C = (m, 0)` and exchanging `A = (0, 0)` and `B = (0, j)` (L529–530). -/
theorem exists_aut_rightHat_of_dvd_symm {j m : ℕ} (hj : 0 < j) (hm : 0 < m) (hdvd : m ∣ j) :
    ∃ φ : TriangleAut (rightHat j m hj hm),
      autPermHom (rightHat j m hj hm) φ = Equiv.swap 0 1 := by
  rcases hdvd with ⟨k, rfl⟩; rw [rightHat_def]
  let M : Matrix (Fin 2) (Fin 2) Dyadic := mat2 1 (-(k : Dyadic)) 0 (-1)
  refine exists_triangleAut_with_perm_of_mat2 0 hj hm (σ := Equiv.swap 0 1) M
    (by rw [det_mat2]; norm_num) ![0, ((m * k : ℕ) : Dyadic)] (forall_fin3_eq_swap 1 0 2
      (fin2_ext (by simp [M]) (by simp [M]))
      (fin2_ext (by simp [M]) (by simp [M])) (fin2_ext (by simp [M]) (by simp [M, Nat.cast_mul])))

/-- Proposition 5.9 (Section 5.2, L536–540): classification of automorphisms of a right hat
`rightHat j m` (`j, m > 0` odd): `|Aut| = 1` when its three side types are distinct, `|Aut| = 6`
(`≃* S_3 ≃* D_3`) when `j = m`, and `|Aut| = 2` (`≃* ZMod 2`) otherwise. -/
theorem prop_aut_rightHat {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hj_odd : Odd j) (hm_odd : Odd m) :
    (j ≠ m ∧ ¬ j ∣ m ∧ ¬ m ∣ j → Nat.card (TriangleAut (rightHat j m hj hm)) = 1 ∧
      ∀ φ : TriangleAut (rightHat j m hj hm), φ = 1) ∧
    (j = m → Function.Bijective (autPermHom (rightHat j m hj hm)) ∧
      Nonempty (TriangleAut (rightHat j m hj hm) ≃* Equiv.Perm (Fin 3)) ∧
      Nonempty (TriangleAut (rightHat j m hj hm) ≃* DihedralGroup 3) ∧
      Nat.card (TriangleAut (rightHat j m hj hm)) = 6) ∧
    (j ≠ m ∧ (j ∣ m ∨ m ∣ j) → Nat.card (TriangleAut (rightHat j m hj hm)) = 2 ∧
      Nonempty (TriangleAut (rightHat j m hj hm) ≃* Multiplicative (ZMod 2))) := by
  let t := rightHat j m hj hm
  have hbt := boundaryType_rightHat hj hm hj_odd hm_odd; rw [boundaryType_def] at hbt
  obtain ⟨hs01, hs12, hs20⟩ := by simpa only [Prod.mk.injEq] using hbt
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hjm, hndvd1, hndvd2⟩
    exact card_triangleAut_eq_one_of_pairwise_ne_sideTypes t
      (by rw [hs01, hs12]; exact fun h ↦ hndvd1 (Nat.gcd_eq_left_iff_dvd.mp h.symm))
      (by rw [hs12, hs20]; exact fun h ↦ hndvd2 (Nat.gcd_eq_right_iff_dvd.mp h))
      (by rw [hs20, hs01]; exact hjm.symm)
  · rintro rfl
    obtain ⟨⟨e⟩, _, _⟩ := cbModeIso_hatTriangle_mmm_chain hj
    exact triangleAut_six_of_cbModeIso e (triangleAut_hatTriangle_mmm hj)
  · rintro ⟨hjm, hdvd | hdvd⟩
    · obtain ⟨φ, hφ⟩ := exists_aut_rightHat_of_dvd hj hm hdvd
      exact (fun h ↦ ⟨h.1, h.2.1⟩) (triangleAut_eq_two_of_sideTypes_and_swap
        (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)
        (by rw [sideType_symm, hs01, hs12, Nat.gcd_eq_left hdvd])
        (by rw [sideType_symm (t.points 1) (t.points 0), hs01,
          sideType_symm (t.points 0) (t.points 2), hs20]; exact hjm) hφ)
    · obtain ⟨φ, hφ⟩ := exists_aut_rightHat_of_dvd_symm hj hm hdvd
      exact (fun h ↦ ⟨h.1, h.2.1⟩) (triangleAut_eq_two_of_sideTypes_and_swap
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)
        (by rw [hs20, sideType_symm (t.points 2) (t.points 1), hs12, Nat.gcd_eq_right hdvd])
        (by rw [hs20, hs01]; exact hjm.symm) hφ)

end Papers.arxiv_2510_07244
