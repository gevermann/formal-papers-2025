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

public import Papers.arxiv_2510_07244.RepresentativeHats

import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Isomorphisms of Representative Hats (Section 6)

Formalization of Section 6 of `arXiv:2510.07244` under standard Lean axioms:
1. Vertex-permutation API: `MapsVertices`, `mapsVertices_def`, `mapsVertices_iff`,
   `mapsVertices_one_iff`.
2. Example 6.1: `not_iso_3_27_21_39_27_21` ($T_{3,27,21} \not\cong T_{39,27,21}$).
3. Equivalent representations & $\kappa$ parity: `prop_equivrepr`,
   `isEvenRepParams_sub_of_isRepParams`, `isRepParams_sub_of_isEvenRepParams`, `kappaIso_points`.
4. Theorem `\label{T:arhathat}` (discrepancy + sharp repair):
   `theorem_arhathat_literal_counterexample`, `arhathat_case_a`–`arhathat_case_f`,
   `theorem_arhathat_of_cbModeIso`, `theorem_arhathat`.
5. Example 6.4 & Figure `\label{F:2}`: `example_iso_1_3_5`.

## Source correspondence & errata (`AMAR2_GDP2__ArXiv.tex` L879–1082)

- `\label{S:isomorphisms}`: Example 6.1 (L889–893), `\label{P:equivrepr}` (L900–910), $\kappa$
  (L913–917), `\label{T:arhathat}` (L922–1031), Example 6.4 & `\label{F:2}` (L1033–1082).
- **Statement discrepancy on `\label{T:arhathat}` (L922–949)**: the source states the six-case
  equivalence for an arbitrary vertex-bijective map $\iota : T \to T'$. As
  `theorem_arhathat_literal_counterexample` shows on $T = T' = T_{1,3,5}$, a vertex-fixing
  bijection swapping two edge midpoints satisfies all stated hypotheses without being a
  $\mathcal{CB}$-mode homomorphism. The sharp repair (`arhathat_case_a`–`arhathat_case_f`,
  `theorem_arhathat_of_cbModeIso`, `theorem_arhathat`) characterizes $\mathcal{CB}$-mode
  isomorphisms realizing each vertex permutation and derives boundary-type and area invariance.
-/

public section

namespace Papers.arxiv_2510_07244

open scoped Dyadic

private lemma fin3_cases (v : Fin 3) : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> tauto

private lemma odd_nat_cast_int {n : ℕ} (hn : Odd n) : Odd (n : ℤ) := by
  rcases hn with ⟨r, rfl⟩; exact ⟨r, by push_cast; ring⟩

private lemma mul_eq_intCast_div {m : ℕ} (hm : 0 < m) (hm_odd : Odd (m : ℤ))
    {x : Dyadic} {k : ℤ} (hx : (m : Dyadic) * x = (k : Dyadic)) :
    ∃ a : ℤ, x = (a : Dyadic) ∧ k = (m : ℤ) * a := by
  obtain ⟨a, ha⟩ := (Dyadic.dvd_intCast_iff_of_odd hm_odd).mp ⟨x, hx.symm⟩
  exact ⟨a, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') (by rw [hx]; exact_mod_cast ha), ha⟩

private lemma vecMul_eq_entry0 {a b c d : Dyadic} {M : Matrix (Fin 2) (Fin 2) Dyadic}
    (h : Matrix.vecMul ![a, b] M = ![c, d]) : a * M 0 0 + b * M 1 0 = c := by
  simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congr_fun h 0

private lemma vecMul_eq_entry1 {a b c d : Dyadic} {M : Matrix (Fin 2) (Fin 2) Dyadic}
    (h : Matrix.vecMul ![a, b] M = ![c, d]) : a * M 0 1 + b * M 1 1 = d := by
  simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congr_fun h 1

private lemma perm_fin3_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
    σ = (Equiv.swap 0 2).trans (Equiv.swap 1 2) ∨
    σ = (Equiv.swap 1 2).trans (Equiv.swap 0 2) ∨ σ = Equiv.swap 0 1 := by
  revert σ; decide

/-! ### 1. Vertex-Permutation Predicate and Affine Helpers -/

/-- Predicate asserting that a `CBModeIso` maps the vertices of `t₁` to those of `t₂` according
to the permutation `σ : Equiv.Perm (Fin 3)`. -/
def MapsVertices {t₁ t₂ : DyadicTriangle}
    (φ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂))
    (σ : Equiv.Perm (Fin 3)) : Prop :=
  ∀ v : Fin 3, (φ ⟨t₁.points v, point_mem_dyadicTriangleSet t₁ v⟩).1 = t₂.points (σ v)

/-- Unapplied unfolding of `MapsVertices`. -/
theorem mapsVertices_def {t₁ t₂ : DyadicTriangle} :
    @MapsVertices t₁ t₂ = fun φ σ ↦
      ∀ v : Fin 3, (φ ⟨t₁.points v, point_mem_dyadicTriangleSet t₁ v⟩).1 = t₂.points (σ v) := by rfl

/-- Characterization of `MapsVertices`. -/
theorem mapsVertices_iff {t₁ t₂ : DyadicTriangle}
    (φ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂))
    (σ : Equiv.Perm (Fin 3)) :
    MapsVertices φ σ ↔
      ∀ v : Fin 3, (φ ⟨t₁.points v, point_mem_dyadicTriangleSet t₁ v⟩).1 = t₂.points (σ v) := by rfl

/-- `MapsVertices φ 1` holds if and only if `φ` is a pointed oriented isomorphism. -/
theorem mapsVertices_one_iff {t₁ t₂ : DyadicTriangle}
    (φ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂)) :
    MapsVertices φ 1 ↔ IsPointedOrientedIso φ := by
  simp only [mapsVertices_iff, isPointedOrientedIso_iff, Equiv.Perm.one_apply]

private lemma mapsVertices_trans {t₁ t₂ t₃ : DyadicTriangle}
    {φ₁ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂)}
    {φ₂ : CBModeIso (convex_dyadicTriangleSet t₂) (convex_dyadicTriangleSet t₃)}
    {σ₁ σ₂ : Equiv.Perm (Fin 3)} (h₁ : MapsVertices φ₁ σ₁) (h₂ : MapsVertices φ₂ σ₂) :
    MapsVertices (φ₁.trans φ₂) (σ₁.trans σ₂) := by
  rw [mapsVertices_iff] at h₁ h₂ ⊢; intro v
  have h1' : φ₁ ⟨t₁.points v, point_mem_dyadicTriangleSet t₁ v⟩ =
      ⟨t₂.points (σ₁ v), point_mem_dyadicTriangleSet t₂ (σ₁ v)⟩ := Subtype.ext (h₁ v)
  exact (congrArg (fun x ↦ (φ₂ x).1) h1').trans (h₂ (σ₁ v))

private lemma mapsVertices_symm {t₁ t₂ : DyadicTriangle}
    {φ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂)}
    {σ : Equiv.Perm (Fin 3)} (h : MapsVertices φ σ) :
    MapsVertices φ.symm σ.symm := by
  rw [mapsVertices_iff] at h ⊢; intro v
  have hv := h (σ.symm v); rw [σ.apply_symm_apply] at hv
  have heq : φ ⟨t₁.points (σ.symm v), point_mem_dyadicTriangleSet t₁ (σ.symm v)⟩ =
      ⟨t₂.points v, point_mem_dyadicTriangleSet t₂ v⟩ := Subtype.ext hv
  exact (congrArg Subtype.val ((φ.symm_apply_apply _).symm.trans (congrArg φ.symm heq))).symm

private lemma vecMul_rowMatrix_eq_of_mapsVertices {i k : ℤ} {j m l n : ℕ}
    {hj : 0 < j} {hm : 0 < m} {hl : 0 < l} {hn : 0 < n}
    (φ : CBModeIso
      (convex_dyadicTriangleSet (hatTriangle i j m hj hm))
      (convex_dyadicTriangleSet (hatTriangle k l n hl hn)))
    {σ : Equiv.Perm (Fin 3)} (hφ : MapsVertices φ σ) (hσ0 : σ 0 = 0) :
    let M := rowMatrixOfAffineEquiv (affineEquivOfCBModeIso φ)
    Matrix.vecMul ![(i : Dyadic), (j : Dyadic)] M = hatVertices k l n (σ 1) ∧
    Matrix.vecMul ![(m : Dyadic), 0] M = hatVertices k l n (σ 2) := by
  rw [mapsVertices_iff] at hφ
  let Φ := affineEquivOfCBModeIso φ
  have hpt : ∀ v : Fin 3, Φ (hatVertices i j m v) = hatVertices k l n (σ v) := fun v ↦ by
    have h := affineEquivOfCBModeIso_apply φ
      ⟨(hatTriangle i j m hj hm).points v, point_mem_dyadicTriangleSet _ v⟩
    have hv := hφ v; simp only [hatTriangle_points] at h hv; exact h.trans hv
  have hz : (0 : DyadicPlane) = ![0, 0] := by ext c; fin_cases c <;> rfl
  have hΦ0 : Φ 0 = 0 := by
    have h0 := hpt 0; rw [hσ0, hatVertices_zero, hatVertices_zero, ← hz] at h0; exact h0
  have hvec : ∀ x : DyadicPlane, Φ x = Matrix.vecMul x (rowMatrixOfAffineEquiv Φ) := fun x ↦ by
    rw [affineEquiv_apply_eq_vecMul Φ x, hΦ0, zero_add]
  exact ⟨by rw [← hvec, ← hatVertices_one i j m]; exact hpt 1,
    by rw [← hvec, ← hatVertices_two i j m]; exact hpt 2⟩

private lemma exists_cbModeIso_of_mat2 {i k : ℤ} {j m l n : ℕ}
    (hj : 0 < j) (hm : 0 < m) (hl : 0 < l) (hn : 0 < n)
    (M : Matrix (Fin 2) (Fin 2) Dyadic) (hM : IsUnit M.det)
    (σ : Equiv.Perm (Fin 3)) (hσ0 : σ 0 = 0)
    (h1 : Matrix.vecMul ![(i : Dyadic), (j : Dyadic)] M = hatVertices k l n (σ 1))
    (h2 : Matrix.vecMul ![(m : Dyadic), 0] M = hatVertices k l n (σ 2)) :
    ∃ φ : CBModeIso
      (convex_dyadicTriangleSet (hatTriangle i j m hj hm))
      (convex_dyadicTriangleSet (hatTriangle k l n hl hn)),
      MapsVertices φ σ := by
  let Φ : DyadicAffineGroup := rowAffineEquiv M hM 0
  have hpts : ∀ v : Fin 3, Φ (hatVertices i j m v) = hatVertices k l n (σ v) := fun v ↦ by
    rcases fin3_cases v with rfl | rfl | rfl
    · rw [hσ0, rowAffineEquiv_apply, vadd_eq_add, zero_add, hatVertices_zero, hatVertices_zero]
      ext c; fin_cases c <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · rw [rowAffineEquiv_apply, vadd_eq_add, zero_add, hatVertices_one]; exact h1
    · rw [rowAffineEquiv_apply, vadd_eq_add, zero_add, hatVertices_two]; exact h2
  have him : Φ '' dyadicTriangleSet (hatTriangle i j m hj hm) =
      dyadicTriangleSet (hatTriangle k l n hl hn) :=
    dyadicTriangleSet_image_eq_of_map_points Φ _ _ σ fun v ↦ by
      simpa [hatTriangle_points] using hpts v
  refine ⟨cbModeIsoOfAffine _ _ Φ him, fun v ↦ ?_⟩
  rw [cbModeIsoOfAffine_coe]
  change Φ ((hatTriangle i j m hj hm).points v) = (hatTriangle k l n hl hn).points (σ v)
  rw [hatTriangle_points, hatTriangle_points]; exact hpts v

/-! ### 2. Non-Isomorphic Pair with Equal Boundary Type and Area -/

/-- The representative hats $T_{3,27,21}$ and $T_{39,27,21}$ share boundary type `(3, 9, 21)` and
convex $\mathbb{R}$-hull area `21 * 27 / 2`, yet admit no $\mathcal{CB}$-mode isomorphism. -/
theorem not_iso_3_27_21_39_27_21 :
    boundaryType (hatTriangle 3 27 21 (by decide) (by decide)) = (3, 9, 21) ∧
    boundaryType (hatTriangle 39 27 21 (by decide) (by decide)) = (3, 9, 21) ∧
    triangleArea (hatTriangle 3 27 21 (by decide) (by decide)) = 21 * 27 / 2 ∧
    triangleArea (hatTriangle 39 27 21 (by decide) (by decide)) = 21 * 27 / 2 ∧
    IsEmpty (CBModeIso
      (convex_dyadicTriangleSet (hatTriangle 3 27 21 (by decide) (by decide)))
      (convex_dyadicTriangleSet (hatTriangle 39 27 21 (by decide) (by decide)))) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨fun φ ↦ ?_⟩⟩
  · rw [boundaryType_hatTriangle 3 (by decide) (by decide) (by decide) (by decide)]; decide
  · rw [boundaryType_hatTriangle 39 (by decide) (by decide) (by decide) (by decide)]; decide
  · rw [triangleArea_hatTriangle]; norm_num
  · rw [triangleArea_hatTriangle]; norm_num
  · obtain ⟨σ, hσ, _⟩ := cbModeIso_perm_points φ
    have h01 := sideType_cbModeIso_eq φ hσ (by decide : (0 : Fin 3) ≠ 1)
    have h20 := sideType_cbModeIso_eq φ hσ (by decide : (2 : Fin 3) ≠ 0)
    have hbt1 := @boundaryType_hatTriangle 3 27 21 (by decide) (by decide) (by decide) (by decide)
    have hbt2 := @boundaryType_hatTriangle 39 27 21 (by decide) (by decide) (by decide) (by decide)
    simp only [boundaryType_def, hatTriangle_points] at hbt1 hbt2
    have hst1_01 : sideType (hatVertices 3 27 21 0) (hatVertices 3 27 21 1) = 3 :=
      (congrArg Prod.fst hbt1).trans (by decide)
    have hst1_20 : sideType (hatVertices 3 27 21 2) (hatVertices 3 27 21 0) = 21 :=
      (congrArg (Prod.snd ∘ Prod.snd) hbt1).trans (by decide)
    have hst2_12 : sideType (hatVertices 39 27 21 1) (hatVertices 39 27 21 2) = 9 :=
      (congrArg (Prod.fst ∘ Prod.snd) hbt2).trans (by decide)
    have hst2_20 : sideType (hatVertices 39 27 21 2) (hatVertices 39 27 21 0) = 21 :=
      (congrArg (Prod.snd ∘ Prod.snd) hbt2).trans (by decide)
    rw [hatTriangle_points, hatTriangle_points, hst1_01] at h01
    rw [hatTriangle_points, hatTriangle_points, hst1_20] at h20
    have hσ_eq : σ = 1 := by
      rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rw [show (Equiv.swap (0 : Fin 3) 2) 0 = 2 from rfl,
          show (Equiv.swap (0 : Fin 3) 2) 1 = 1 from rfl, sideType_symm, hst2_12] at h01; omega
      · rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 from rfl,
          show (Equiv.swap (1 : Fin 3) 2) 1 = 2 from rfl, sideType_symm, hst2_20] at h01; omega
      · rw [show ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2)) 0 = 1 from rfl,
          show ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2)) 1 = 2 from rfl,
          hst2_12] at h01; omega
      · rw [show ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 2)) 0 = 2 from rfl,
          show ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 2)) 1 = 0 from rfl,
          hst2_20] at h01; omega
      · rw [show (Equiv.swap (0 : Fin 3) 1) 2 = 2 from rfl,
          show (Equiv.swap (0 : Fin 3) 1) 0 = 1 from rfl, sideType_symm, hst2_12] at h20; omega
    obtain ⟨hM1, hM2⟩ := vecMul_rowMatrix_eq_of_mapsVertices φ (fun v ↦ hσ v) (by rw [hσ_eq]; rfl)
    rw [hσ_eq, Equiv.Perm.one_apply, hatVertices_one] at hM1
    rw [hσ_eq, Equiv.Perm.one_apply, hatVertices_two] at hM2
    let M := rowMatrixOfAffineEquiv (affineEquivOfCBModeIso φ)
    have hM00 : M 0 0 = 1 := mul_left_cancel₀ (by norm_num : (21 : Dyadic) ≠ 0) (by
      have h : (21 : Dyadic) * M 0 0 + 0 * M 1 0 = 21 := vecMul_eq_entry0 hM2
      linear_combination h)
    have hM10 : (27 : Dyadic) * M 1 0 = 36 := by
      have h : (3 : Dyadic) * M 0 0 + 27 * M 1 0 = 39 := vecMul_eq_entry0 hM1
      rw [hM00, mul_one] at h; linarith
    have hdvd : (27 : ℤ) ∣ 36 :=
      (Dyadic.dvd_intCast_iff_of_odd (by decide : Odd (27 : ℤ))).mp
        ⟨M 1 0, by exact_mod_cast hM10.symm⟩
    omega

/-! ### 3. Equivalent Hat Representations and $\kappa$ Parity -/

/-- Every hat $T_{i', j', m', 0}$ ($i' \in \mathbb{Z}$, $j', m' > 0$) is isomorphic as a
$\mathcal{CB}$-mode to a hat $T_{i, j, m, 0}$ satisfying each of:
(a) `Odd j ∧ Odd (Int.gcd i m)`, (b) `IsRepParams i j m`, and
(c) `IsEvenRepParams i j m`. -/
theorem prop_equivrepr (i' : ℤ) {j' m' : ℕ} (hj' : 0 < j') (hm' : 0 < m') :
    (∃ (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m), Odd j ∧ Odd (Int.gcd i m) ∧
      Nonempty (CBModeIso
        (convex_dyadicTriangleSet (hatTriangle i' j' m' hj' hm'))
        (convex_dyadicTriangleSet (hatTriangle i j m hj hm)))) ∧
    (∃ (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m), IsRepParams i j m ∧
      Nonempty (CBModeIso
        (convex_dyadicTriangleSet (hatTriangle i' j' m' hj' hm'))
        (convex_dyadicTriangleSet (hatTriangle i j m hj hm)))) ∧
    (∃ (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m), IsEvenRepParams i j m ∧
      Nonempty (CBModeIso
        (convex_dyadicTriangleSet (hatTriangle i' j' m' hj' hm'))
        (convex_dyadicTriangleSet (hatTriangle i j m hj hm)))) := by
  obtain ⟨i₁, j₁, m₁, hj₁, hm₁, hrep, Φ₁, _, hΦ₁⟩ := exists_repHat_of_hatTriangle i' hj' hm'
  obtain ⟨i₂, j₂, m₂, hj₂, hm₂, heven, Φ₂, hΦ₂⟩ := exists_evenRepHat_of_hatTriangle i' hj' hm'
  have hrep' := (isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep).2
  have hdvd : Int.gcd i₁ m₁ ∣ m₁ := Int.ofNat_dvd.mp (Int.gcd_dvd_right i₁ (m₁ : ℤ))
  exact ⟨⟨i₁, j₁, m₁, hj₁, hm₁, hrep'.2.2.1, hrep'.2.2.2.of_dvd_nat hdvd,
      ⟨cbModeIsoOfAffine _ _ Φ₁ hΦ₁⟩⟩,
    ⟨i₁, j₁, m₁, hj₁, hm₁, hrep, ⟨cbModeIsoOfAffine _ _ Φ₁ hΦ₁⟩⟩,
    ⟨i₂, j₂, m₂, hj₂, hm₂, heven, ⟨cbModeIsoOfAffine _ _ Φ₂ hΦ₂⟩⟩⟩

/-- The flip $\kappa : \overline{T}_{i,j,m} \to \overline{T}_{m-i,j,m}$ maps odd representative
parameters to even representative parameters. -/
theorem isEvenRepParams_sub_of_isRepParams {i : ℤ} {j m : ℕ} (h : IsRepParams i j m) :
    IsEvenRepParams ((m : ℤ) - i) j m := by
  rw [isRepParams_iff, isAlmostRepParams_iff] at h
  rw [isEvenRepParams_iff, isAlmostRepParams_iff]
  exact ⟨(odd_nat_cast_int h.2.2.2.2).sub_odd h.1, h.2⟩

/-- The flip $\kappa : \overline{T}_{i,j,m} \to \overline{T}_{m-i,j,m}$ maps even representative
parameters to odd representative parameters. -/
theorem isRepParams_sub_of_isEvenRepParams {i : ℤ} {j m : ℕ} (h : IsEvenRepParams i j m) :
    IsRepParams ((m : ℤ) - i) j m := by
  rw [isEvenRepParams_iff, isAlmostRepParams_iff] at h
  rw [isRepParams_iff, isAlmostRepParams_iff]
  exact ⟨(odd_nat_cast_int h.2.2.2.2).sub_even h.1, h.2⟩

/-- The isomorphism `kappaIso` sends the vertices `(0, 1, 2)` of $\overline{T}_{i,j,m}$ to
`(2, 1, 0)` of $\overline{T}_{m-i,j,m}$, realizing `Equiv.swap 0 2`. -/
theorem kappaIso_points (i : ℤ) {j m : ℕ} (hj : 0 < j) (hm : 0 < m) (v : Fin 3) :
    (kappaIso i hj hm ⟨hatVertices i j m v,
      hatTriangle_points i j m hj hm ▸ point_mem_dyadicTriangleSet _ v⟩).1 =
      hatVertices ((m : ℤ) - i) j m (Equiv.swap 0 2 v) := by
  rw [kappaIso_coe]
  rcases fin3_cases v with rfl | rfl | rfl
  · rw [show (Equiv.swap (0 : Fin 3) 2) 0 = 2 from rfl]; simp [hatVertices_zero, hatVertices_two]
  · rw [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 from rfl]; simp [hatVertices_one]
  · rw [show (Equiv.swap (0 : Fin 3) 2) 2 = 0 from rfl]; simp [hatVertices_two, hatVertices_zero]

private lemma mapsVertices_kappaIso (i : ℤ) {j m : ℕ} (hj : 0 < j) (hm : 0 < m) :
    MapsVertices (kappaIso i hj hm) (Equiv.swap 0 2) := by
  rw [mapsVertices_iff]; intro v; simpa [hatTriangle_points] using kappaIso_points i hj hm v

/-! ### 4. Literal Counterexample and Sharp Six-Case Isomorphism Classification -/

/-- Counterexample showing that for $T = T_{1,3,5}$, even when $T$ and $T$ share boundary type
`(1, 1, 5)`, area `15 / 2`, and all arithmetic conditions of the identity permutation, there exists
a bijection `ι : dyadicTriangleSet T → dyadicTriangleSet T` fixing all vertices while swapping two
edge midpoints, so `ι` fails to be a $\mathcal{CB}$-mode homomorphism. -/
theorem theorem_arhathat_literal_counterexample :
    let T := hatTriangle 1 3 5 (by decide) (by decide)
    IsRepParams 1 3 5 ∧ boundaryType T = (1, 1, 5) ∧ triangleArea T = 15 / 2 ∧
    EqualOrOppTriple (boundaryType T) (boundaryType T) ∧ triangleArea T = triangleArea T ∧
    (3 : ℕ) = 3 ∧ (5 : ℕ) = 5 ∧ (∃ p : ℤ, (1 : ℤ) = 1 + 3 * p) ∧
    ∃ ι : dyadicTriangleSet T → dyadicTriangleSet T, Function.Bijective ι ∧
      (∀ v : Fin 3, (ι ⟨hatVertices 1 3 5 v,
        hatTriangle_points 1 3 5 (by decide) (by decide) ▸
          point_mem_dyadicTriangleSet T v⟩).1 = hatVertices 1 3 5 v) ∧
      ¬ Convex.IsCommBinaryModeHom
        (subtypeMidpoint (convex_dyadicTriangleSet T))
        (subtypeMidpoint (convex_dyadicTriangleSet T)) ι := by
  intro T
  have hrep : IsRepParams 1 3 5 := by
    rw [isRepParams_iff, isAlmostRepParams_iff]
    exact ⟨⟨0, rfl⟩, by decide, by decide, ⟨1, rfl⟩, ⟨2, rfl⟩⟩
  have hbt : boundaryType T = (1, 1, 5) := by
    rw [boundaryType_hatTriangle 1 (by decide) (by decide) (by decide) (by decide)]; decide
  refine ⟨hrep, hbt, by rw [triangleArea_hatTriangle]; norm_num,
    equalOrOppTriple_refl _, rfl, rfl, rfl, ⟨0, by ring⟩, ?_⟩
  let pt (v : Fin 3) : dyadicTriangleSet T := ⟨hatVertices 1 3 5 v,
    hatTriangle_points 1 3 5 (by decide) (by decide) ▸ point_mem_dyadicTriangleSet T v⟩
  let p1 := subtypeMidpoint (convex_dyadicTriangleSet T) (pt 0) (pt 1)
  let p2 := subtypeMidpoint (convex_dyadicTriangleSet T) (pt 0) (pt 2)
  have hp1_two : (2 : Dyadic) • p1.1 = ![(1 : Dyadic), 3] := by
    dsimp [p1]; rw [subtypeMidpoint_coe, Convex.two_smul_midpoint_dyadic]
    ext c; fin_cases c <;> simp [pt, hatVertices_zero, hatVertices_one]
  have hp2_two : (2 : Dyadic) • p2.1 = ![(5 : Dyadic), 0] := by
    dsimp [p2]; rw [subtypeMidpoint_coe, Convex.two_smul_midpoint_dyadic]
    ext c; fin_cases c <;> simp [pt, hatVertices_zero, hatVertices_two]
  have hp1_ne : ∀ v : Fin 3, pt v ≠ p1 := fun v hv ↦ by
    have hq := congr_fun (congrArg toRatVec
      ((congrArg (fun x : dyadicTriangleSet T ↦ (2 : Dyadic) • x.1) hv).trans hp1_two)) 1
    rcases fin3_cases v with rfl | rfl | rfl <;>
      simp [pt, toRatVec_apply, hatVertices_zero, hatVertices_one,
        hatVertices_two, Dyadic.toRat_zero, Dyadic.toRat_ofNat] at hq
  have hp2_ne : ∀ v : Fin 3, pt v ≠ p2 := fun v hv ↦ by
    have hq := congr_fun (congrArg toRatVec
      ((congrArg (fun x : dyadicTriangleSet T ↦ (2 : Dyadic) • x.1) hv).trans hp2_two)) 0
    rcases fin3_cases v with rfl | rfl | rfl <;>
      simp [pt, toRatVec_apply, hatVertices_zero, hatVertices_one,
        hatVertices_two, Dyadic.toRat_zero, Dyadic.toRat_ofNat] at hq
  have hp12 : p1 ≠ p2 := fun h ↦ by
    have hq := congr_fun (congrArg toRatVec (hp1_two.symm.trans
      ((congrArg (fun x : dyadicTriangleSet T ↦ (2 : Dyadic) • x.1) h).trans hp2_two))) 1
    simp [toRatVec_apply, Dyadic.toRat_zero, Dyadic.toRat_ofNat] at hq
  let ι : dyadicTriangleSet T → dyadicTriangleSet T := Equiv.swap p1 p2
  refine ⟨ι, (Equiv.swap p1 p2).bijective, fun v ↦ ?_, fun hhom ↦ ?_⟩
  · exact congrArg Subtype.val (Equiv.swap_apply_of_ne_of_ne (hp1_ne v) (hp2_ne v))
  · have hmap := (Convex.isCommBinaryModeHom_iff.mp hhom) (pt 0) (pt 1)
    dsimp only [ι] at hmap
    rw [Equiv.swap_apply_of_ne_of_ne (hp1_ne 0) (hp2_ne 0),
      Equiv.swap_apply_of_ne_of_ne (hp1_ne 1) (hp2_ne 1)] at hmap
    change Equiv.swap p1 p2 p1 = p1 at hmap
    rw [Equiv.swap_apply_left] at hmap
    exact hp12 hmap.symm

/-- Between almost representative hats $\overline{T}_{i,j,m}$ and $\overline{T}_{k,l,n}$, an
isomorphism realizing `0 ↦ 0, 1 ↦ 1, 2 ↦ 2` exists iff $l = j$, $n = m$, and $k = i + j p$ for
some $p \in \mathbb{Z}$. -/
theorem arhathat_case_a {i k : ℤ} {j m l n : ℕ}
    (hj : 0 < j) (hm : 0 < m) (hl : 0 < l) (hn : 0 < n)
    (hjm : IsAlmostRepParams j m) (hln : IsAlmostRepParams l n) :
    (∃ φ : CBModeIso
        (convex_dyadicTriangleSet (hatTriangle i j m hj hm))
        (convex_dyadicTriangleSet (hatTriangle k l n hl hn)),
      MapsVertices φ 1) ↔
      l = j ∧ n = m ∧ ∃ p : ℤ, k = i + (j : ℤ) * p := by
  rcases (isAlmostRepParams_iff _ _).mp hjm with ⟨_, _, hj_odd, hm_odd⟩
  rcases (isAlmostRepParams_iff _ _).mp hln with ⟨_, _, hl_odd, hn_odd⟩
  have hjZ := odd_nat_cast_int hj_odd
  have hmZ := odd_nat_cast_int hm_odd
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨hM1, hM2⟩ := vecMul_rowMatrix_eq_of_mapsVertices φ hφ rfl
    simp only [Equiv.Perm.one_apply, hatVertices_one, hatVertices_two] at hM1 hM2
    let M := rowMatrixOfAffineEquiv (affineEquivOfCBModeIso φ)
    have hm00 : (m : Dyadic) * M 0 0 = (n : Dyadic) := by
      have h : (m : Dyadic) * M 0 0 + 0 * M 1 0 = (n : Dyadic) := vecMul_eq_entry0 hM2
      linear_combination h
    have hm01 : M 0 1 = 0 := by
      have h : (m : Dyadic) * M 0 1 + 0 * M 1 1 = 0 := vecMul_eq_entry1 hM2
      rw [zero_mul, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hm.ne')
    have hj11 : (j : Dyadic) * M 1 1 = (l : Dyadic) := by
      have h : (i : Dyadic) * M 0 1 + (j : Dyadic) * M 1 1 = (l : Dyadic) := vecMul_eq_entry1 hM1
      rw [hm01, mul_zero, zero_add] at h; exact h
    obtain ⟨q1, _, hq1⟩ := mul_eq_intCast_div hm hmZ hm00
    obtain ⟨q2, _, hq2⟩ := mul_eq_intCast_div hj hjZ hj11
    have harea := (triangleArea_cbModeIso_eq_of_almostRep hj hm hl hn
      hj_odd hm_odd hl_odd hn_odd φ).1
    have hq_mul : ((j * m : ℕ) : ℤ) * (q1 * q2) = ((j * m : ℕ) : ℤ) := by
      calc ((j * m : ℕ) : ℤ) * (q1 * q2) = ((j : ℤ) * q2) * ((m : ℤ) * q1) := by push_cast; ring
        _ = (l : ℤ) * (n : ℤ) := by rw [← hq2, ← hq1]
        _ = ((j * m : ℕ) : ℤ) := by exact_mod_cast harea.symm
    have hq12 : q1 * q2 = 1 :=
      mul_left_cancel₀ (Int.ofNat_ne_zero.mpr (mul_pos hj hm).ne') (by simpa using hq_mul)
    have hq1_pos : 0 < q1 := by nlinarith [show (0 : ℤ) < n by omega]
    have hq2_pos : 0 < q2 := by nlinarith [show (0 : ℤ) < l by omega]
    have hq_one : q1 = 1 ∧ q2 = 1 := ⟨by nlinarith, by nlinarith⟩
    have hnm : n = m := by rw [hq_one.1, mul_one] at hq1; exact_mod_cast hq1
    have hlj : l = j := by rw [hq_one.2, mul_one] at hq2; exact_mod_cast hq2
    have hM00_1 : M 0 0 = 1 :=
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') (by simpa [hnm] using hm00)
    have hj10 : (j : Dyadic) * M 1 0 = ((k - i : ℤ) : Dyadic) := by
      have h : (i : Dyadic) * M 0 0 + (j : Dyadic) * M 1 0 = (k : Dyadic) := vecMul_eq_entry0 hM1
      rw [hM00_1, mul_one] at h; push_cast; linear_combination h
    obtain ⟨p, _, hp⟩ := mul_eq_intCast_div hj hjZ hj10
    exact ⟨hlj, hnm, p, by linarith⟩
  · rintro ⟨hlj, hnm, p, hk_eq⟩
    refine exists_cbModeIso_of_mat2 hj hm hl hn (mat2 1 0 (p : Dyadic) 1)
      (by rw [det_mat2]; norm_num) 1 rfl ?_ ?_
    · rw [Equiv.Perm.one_apply, hatVertices_one, vecMul_mat2]
      ext c; fin_cases c <;> dsimp
      · rw [mul_one]; exact_mod_cast (by linarith [hk_eq] : i + (j : ℤ) * p = k)
      · rw [mul_zero, zero_add, mul_one]; exact_mod_cast hlj.symm
    · rw [Equiv.Perm.one_apply, hatVertices_two, vecMul_mat2]
      ext c; fin_cases c <;> dsimp
      · rw [mul_one, zero_mul, add_zero]; exact_mod_cast hnm.symm
      · ring

/-- Between almost representative hats $\overline{T}_{i,j,m}$ and $\overline{T}_{k,l,n}$, an
isomorphism realizing `0 ↦ 2, 1 ↦ 1, 2 ↦ 0` (`Equiv.swap 0 2`) exists iff $l = j$, $n = m$, and
$k = m - i + j p$ for some $p \in \mathbb{Z}$. -/
theorem arhathat_case_b {i k : ℤ} {j m l n : ℕ}
    (hj : 0 < j) (hm : 0 < m) (hl : 0 < l) (hn : 0 < n)
    (hjm : IsAlmostRepParams j m) (hln : IsAlmostRepParams l n) :
    (∃ φ : CBModeIso
        (convex_dyadicTriangleSet (hatTriangle i j m hj hm))
        (convex_dyadicTriangleSet (hatTriangle k l n hl hn)),
      MapsVertices φ (Equiv.swap 0 2)) ↔
      l = j ∧ n = m ∧ ∃ p : ℤ, k = (m : ℤ) - i + (j : ℤ) * p := by
  have hswap : ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 2)) = 1 :=
    Equiv.ext fun x ↦ by fin_cases x <;> decide
  have h1s : ((Equiv.swap (0 : Fin 3) 2).trans (1 : Equiv.Perm (Fin 3))) = Equiv.swap 0 2 :=
    Equiv.ext fun x ↦ by fin_cases x <;> decide
  constructor
  · rintro ⟨φ, hφ⟩
    have hψ : MapsVertices ((kappaIso i hj hm).symm.trans φ) 1 := by
      simpa [Equiv.symm_swap, hswap] using
        mapsVertices_trans (mapsVertices_symm (mapsVertices_kappaIso i hj hm)) hφ
    exact (arhathat_case_a hj hm hl hn hjm hln).mp ⟨_, hψ⟩
  · intro hcond
    obtain ⟨ψ, hψ⟩ := (arhathat_case_a hj hm hl hn hjm hln).mpr hcond
    exact ⟨_, by simpa [h1s] using mapsVertices_trans (mapsVertices_kappaIso i hj hm) hψ⟩

/-- Between almost representative hats $\overline{T}_{i,j,m}$ and $\overline{T}_{k,l,n}$, an
isomorphism realizing `0 ↦ 0, 1 ↦ 2, 2 ↦ 1` (`Equiv.swap 1 2`) exists iff $n = \gcd(i, j)$,
$l = m j / n$, and there is $a \in \mathbb{Z}$ with $k = a m$ and $a i \equiv n \pmod{j}$. -/
theorem arhathat_case_c {i k : ℤ} {j m l n : ℕ}
    (hj : 0 < j) (hm : 0 < m) (hl : 0 < l) (hn : 0 < n)
    (hjm : IsAlmostRepParams j m) (hln : IsAlmostRepParams l n) :
    (∃ φ : CBModeIso
        (convex_dyadicTriangleSet (hatTriangle i j m hj hm))
        (convex_dyadicTriangleSet (hatTriangle k l n hl hn)),
      MapsVertices φ (Equiv.swap 1 2)) ↔
      n = Int.gcd i j ∧ l = m * j / n ∧
        ∃ a : ℤ, k = a * (m : ℤ) ∧ a * i ≡ (n : ℤ) [ZMOD (j : ℤ)] := by
  rcases (isAlmostRepParams_iff _ _).mp hjm with ⟨_, _, hj_odd, hm_odd⟩
  rcases (isAlmostRepParams_iff _ _).mp hln with ⟨_, _, hl_odd, hn_odd⟩
  have hjZ := odd_nat_cast_int hj_odd
  have hmZ := odd_nat_cast_int hm_odd
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨hM1, hM2⟩ := vecMul_rowMatrix_eq_of_mapsVertices φ hφ rfl
    rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 from rfl, hatVertices_two] at hM1
    rw [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 from rfl, hatVertices_one] at hM2
    let M := rowMatrixOfAffineEquiv (affineEquivOfCBModeIso φ)
    have hm00 : (m : Dyadic) * M 0 0 = (k : Dyadic) := by
      have h : (m : Dyadic) * M 0 0 + 0 * M 1 0 = (k : Dyadic) := vecMul_eq_entry0 hM2
      linear_combination h
    have hm01 : (m : Dyadic) * M 0 1 = (l : Dyadic) := by
      have h : (m : Dyadic) * M 0 1 + 0 * M 1 1 = (l : Dyadic) := vecMul_eq_entry1 hM2
      linear_combination h
    have hi0 : (i : Dyadic) * M 0 0 + (j : Dyadic) * M 1 0 = (n : Dyadic) := vecMul_eq_entry0 hM1
    have hi1 : (i : Dyadic) * M 0 1 + (j : Dyadic) * M 1 1 = 0 := vecMul_eq_entry1 hM1
    obtain ⟨a, hM00, ha⟩ := mul_eq_intCast_div hm hmZ hm00
    obtain ⟨b, hM01, _⟩ := mul_eq_intCast_div hm hmZ hm01
    obtain ⟨c, hM10, hc⟩ := mul_eq_intCast_div hj hjZ (by
      rw [hM00] at hi0; push_cast; linear_combination hi0 :
      (j : Dyadic) * M 1 0 = (((n : ℤ) - a * i : ℤ) : Dyadic))
    obtain ⟨d, hM11, hd⟩ := mul_eq_intCast_div hj hjZ (by
      rw [hM01] at hi1; push_cast; linear_combination hi1 :
      (j : Dyadic) * M 1 1 = ((-(i * b) : ℤ) : Dyadic))
    obtain ⟨hjm_area, _, hdet⟩ := triangleArea_cbModeIso_eq_of_almostRep hj hm hl hn
      hj_odd hm_odd hl_odd hn_odd φ
    have hdet_eq : M.det = ((a * d - b * c : ℤ) : Dyadic) := by
      rw [Matrix.det_fin_two, hM00, hM01, hM10, hM11]; push_cast; ring
    have hdet_pm : a * d - b * c = 1 ∨ a * d - b * c = -1 := by
      rw [hdet_eq, Dyadic.toReal_intCast, abs_eq zero_le_one] at hdet
      rcases hdet with h | h <;> [exact Or.inl (by exact_mod_cast h);
        exact Or.inr (by exact_mod_cast h)]
    have h1 : a * i + (j : ℤ) * c = (n : ℤ) := by linarith
    have h2 : i * b + (j : ℤ) * d = 0 := by linarith
    have hni_eq : (a * d - b * c) * i = (n : ℤ) * d := by linear_combination d * h1 - c * h2
    have hnj_eq : (a * d - b * c) * (j : ℤ) = (n : ℤ) * (-b) := by
      linear_combination a * h2 - b * h1
    have hndvd_i : (n : ℤ) ∣ i := by
      rcases hdet_pm with h | h <;> rw [h] at hni_eq <;>
        [exact ⟨d, by linarith⟩; exact ⟨-d, by linarith⟩]
    have hndvd_j : (n : ℤ) ∣ (j : ℤ) := by
      rcases hdet_pm with h | h <;> rw [h] at hnj_eq <;>
        [exact ⟨-b, by linarith⟩; exact ⟨b, by linarith⟩]
    have hgdvd_n : (Int.gcd i j : ℤ) ∣ (n : ℤ) := by
      rw [show (n : ℤ) = a * i + c * (j : ℤ) by linarith]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left i j) a)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right i j) c)
    have hn_eq : n = Int.gcd i j :=
      Nat.dvd_antisymm (Int.dvd_gcd hndvd_i hndvd_j) (Int.ofNat_dvd.mp hgdvd_n)
    have hl_eq : l = m * j / n := by rw [← mul_comm j m, hjm_area, Nat.mul_div_left l hn]
    exact ⟨hn_eq, hl_eq, a, by linarith, Int.modEq_iff_dvd.mpr ⟨c, hc⟩⟩
  · rintro ⟨hn_eq, hl_eq, a, hk_eq, hmod⟩
    have hn_dvd_i : (n : ℤ) ∣ i := hn_eq ▸ Int.gcd_dvd_left i j
    have hn_dvd_j : n ∣ j := Int.ofNat_dvd.mp (hn_eq ▸ Int.gcd_dvd_right i (j : ℤ))
    rcases hn_dvd_i with ⟨i0, hi0⟩
    let b : ℤ := ((j / n : ℕ) : ℤ)
    have hnb : (n : ℤ) * b = (j : ℤ) := by dsimp [b]; exact_mod_cast Nat.mul_div_cancel' hn_dvd_j
    have hmb : (l : ℤ) = (m : ℤ) * b := by
      dsimp [b]; exact_mod_cast show l = m * (j / n) by rw [hl_eq, Nat.mul_div_assoc m hn_dvd_j]
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod
    have hdetZ : a * (-i0) - b * c = -1 := mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hn.ne') <| by
      calc (n : ℤ) * (a * (-i0) - b * c) = -(a * ((n : ℤ) * i0) + ((n : ℤ) * b) * c) := by ring
        _ = -(a * i + (j : ℤ) * c) := by rw [← hi0, hnb]
        _ = (n : ℤ) * (-1) := by linarith [hc]
    have hM : IsUnit (mat2 (a : Dyadic) b c (-i0 : ℤ)).det := by
      rw [det_mat2, show (a : Dyadic) * ((-i0 : ℤ) : Dyadic) - b * c = -1 by exact_mod_cast hdetZ]
      exact isUnit_one.neg
    refine exists_cbModeIso_of_mat2 hj hm hl hn (mat2 a b c (-i0 : ℤ)) hM (Equiv.swap 1 2) rfl
      ?_ ?_
    · rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 from rfl, hatVertices_two, vecMul_mat2]
      ext r; fin_cases r <;> dsimp
      · exact_mod_cast (by linarith [hc] : i * a + (j : ℤ) * c = (n : ℤ))
      · exact_mod_cast (show i * b + (j : ℤ) * (-i0) = 0 by rw [hi0, ← hnb]; ring)
    · rw [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 from rfl, hatVertices_one, vecMul_mat2]
      ext r; fin_cases r <;> dsimp
      · exact_mod_cast (by linarith [hk_eq] : (m : ℤ) * a + 0 * c = k)
      · exact_mod_cast (by linarith [hmb] : (m : ℤ) * b + 0 * (-i0) = (l : ℤ))

/-- Between almost representative hats $\overline{T}_{i,j,m}$ and $\overline{T}_{k,l,n}$, an
isomorphism realizing `0 ↦ 1, 1 ↦ 2, 2 ↦ 0` (`(Equiv.swap 0 2).trans (Equiv.swap 1 2)`) exists iff
$n = \gcd(m - i, j)$, $l = m j / n$, and there is $a \in \mathbb{Z}$ with $k = a m$ and
$a (m - i) \equiv n \pmod{j}$. -/
theorem arhathat_case_d {i k : ℤ} {j m l n : ℕ}
    (hj : 0 < j) (hm : 0 < m) (hl : 0 < l) (hn : 0 < n)
    (hjm : IsAlmostRepParams j m) (hln : IsAlmostRepParams l n) :
    (∃ φ : CBModeIso
        (convex_dyadicTriangleSet (hatTriangle i j m hj hm))
        (convex_dyadicTriangleSet (hatTriangle k l n hl hn)),
      MapsVertices φ ((Equiv.swap 0 2).trans (Equiv.swap 1 2))) ↔
      n = Int.gcd ((m : ℤ) - i) j ∧ l = m * j / n ∧
        ∃ a : ℤ, k = a * (m : ℤ) ∧ a * ((m : ℤ) - i) ≡ (n : ℤ) [ZMOD (j : ℤ)] := by
  have hperm : ((Equiv.swap (0 : Fin 3) 2).trans
      ((Equiv.swap 0 2).trans (Equiv.swap 1 2))) = Equiv.swap 1 2 :=
    Equiv.ext fun x ↦ by fin_cases x <;> decide
  constructor
  · rintro ⟨φ, hφ⟩
    have hψ : MapsVertices ((kappaIso i hj hm).symm.trans φ) (Equiv.swap 1 2) := by
      simpa [Equiv.symm_swap, hperm] using
        mapsVertices_trans (mapsVertices_symm (mapsVertices_kappaIso i hj hm)) hφ
    exact (arhathat_case_c hj hm hl hn hjm hln).mp ⟨_, hψ⟩
  · intro hcond
    obtain ⟨ψ, hψ⟩ := (arhathat_case_c hj hm hl hn hjm hln).mpr hcond
    exact ⟨_, mapsVertices_trans (mapsVertices_kappaIso i hj hm) hψ⟩

/-- Between almost representative hats $\overline{T}_{i,j,m}$ and $\overline{T}_{k,l,n}$, an
isomorphism realizing `0 ↦ 2, 1 ↦ 0, 2 ↦ 1` (`(Equiv.swap 1 2).trans (Equiv.swap 0 2)`) exists iff
$n = \gcd(i, j)$, $l = m j / n$, and there is $a \in \mathbb{Z}$ with $k = n - a m$ and
$a i \equiv n \pmod{j}$. -/
theorem arhathat_case_e {i k : ℤ} {j m l n : ℕ}
    (hj : 0 < j) (hm : 0 < m) (hl : 0 < l) (hn : 0 < n)
    (hjm : IsAlmostRepParams j m) (hln : IsAlmostRepParams l n) :
    (∃ φ : CBModeIso
        (convex_dyadicTriangleSet (hatTriangle i j m hj hm))
        (convex_dyadicTriangleSet (hatTriangle k l n hl hn)),
      MapsVertices φ ((Equiv.swap 1 2).trans (Equiv.swap 0 2))) ↔
      n = Int.gcd i j ∧ l = m * j / n ∧
        ∃ a : ℤ, k = (n : ℤ) - a * (m : ℤ) ∧ a * i ≡ (n : ℤ) [ZMOD (j : ℤ)] := by
  have hperm1 : (((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 2)) =
      Equiv.swap 1 2 := Equiv.ext fun x ↦ by fin_cases x <;> decide
  constructor
  · rintro ⟨φ, hφ⟩
    have hψ : MapsVertices (φ.trans (kappaIso k hl hn)) (Equiv.swap 1 2) := by
      simpa [hperm1] using mapsVertices_trans hφ (mapsVertices_kappaIso k hl hn)
    rcases (arhathat_case_c (i := i) (k := (n : ℤ) - k) hj hm hl hn hjm hln).mp ⟨_, hψ⟩ with
      ⟨hn', hl', a, hk', hmod⟩
    exact ⟨hn', hl', a, by linarith, hmod⟩
  · rintro ⟨hn', hl', a, hk', hmod⟩
    obtain ⟨ψ, hψ⟩ := (arhathat_case_c (i := i) (k := (n : ℤ) - k) hj hm hl hn hjm hln).mpr
      ⟨hn', hl', a, by linarith, hmod⟩
    exact ⟨_, by simpa [Equiv.symm_swap] using
      mapsVertices_trans hψ (mapsVertices_symm (mapsVertices_kappaIso k hl hn))⟩

/-- Between almost representative hats $\overline{T}_{i,j,m}$ and $\overline{T}_{k,l,n}$, an
isomorphism realizing `0 ↦ 1, 1 ↦ 0, 2 ↦ 2` (`Equiv.swap 0 1`) exists iff $n = \gcd(m - i, j)$,
$l = m j / n$, and there is $a \in \mathbb{Z}$ with $k = n - a m$ and
$a (m - i) \equiv n \pmod{j}$. -/
theorem arhathat_case_f {i k : ℤ} {j m l n : ℕ}
    (hj : 0 < j) (hm : 0 < m) (hl : 0 < l) (hn : 0 < n)
    (hjm : IsAlmostRepParams j m) (hln : IsAlmostRepParams l n) :
    (∃ φ : CBModeIso
        (convex_dyadicTriangleSet (hatTriangle i j m hj hm))
        (convex_dyadicTriangleSet (hatTriangle k l n hl hn)),
      MapsVertices φ (Equiv.swap 0 1)) ↔
      n = Int.gcd ((m : ℤ) - i) j ∧ l = m * j / n ∧
        ∃ a : ℤ, k = (n : ℤ) - a * (m : ℤ) ∧ a * ((m : ℤ) - i) ≡ (n : ℤ) [ZMOD (j : ℤ)] := by
  have hperm1 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)) =
      ((Equiv.swap 0 2).trans (Equiv.swap 1 2)) := Equiv.ext fun x ↦ by fin_cases x <;> decide
  have hperm2 : (((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2)).trans (Equiv.swap 0 2)) =
      Equiv.swap 0 1 := Equiv.ext fun x ↦ by fin_cases x <;> decide
  constructor
  · rintro ⟨φ, hφ⟩
    have hψ : MapsVertices (φ.trans (kappaIso k hl hn))
        ((Equiv.swap 0 2).trans (Equiv.swap 1 2)) := by
      simpa [hperm1] using mapsVertices_trans hφ (mapsVertices_kappaIso k hl hn)
    rcases (arhathat_case_d (i := i) (k := (n : ℤ) - k) hj hm hl hn hjm hln).mp ⟨_, hψ⟩ with
      ⟨hn', hl', a, hk', hmod⟩
    exact ⟨hn', hl', a, by linarith, hmod⟩
  · rintro ⟨hn', hl', a, hk', hmod⟩
    obtain ⟨ψ, hψ⟩ := (arhathat_case_d (i := i) (k := (n : ℤ) - k) hj hm hl hn hjm hln).mpr
      ⟨hn', hl', a, by linarith, hmod⟩
    exact ⟨_, by simpa [Equiv.symm_swap, hperm2] using
      mapsVertices_trans hψ (mapsVertices_symm (mapsVertices_kappaIso k hl hn))⟩

/-- Sharp classification for any given isomorphism $\varphi : \overline{T}_{i,j,m} \simeq
\overline{T}_{k,l,n}$ between almost representative hats: $\varphi$ realizes one of the six
vertex permutations together with its corresponding arithmetic characterization, and preserves
boundary types (up to orientation) and convex $\mathbb{R}$-hull area. -/
theorem theorem_arhathat_of_cbModeIso {i k : ℤ} {j m l n : ℕ}
    {hj : 0 < j} {hm : 0 < m} {hl : 0 < l} {hn : 0 < n}
    (hjm : IsAlmostRepParams j m) (hln : IsAlmostRepParams l n)
    (φ : CBModeIso (convex_dyadicTriangleSet (hatTriangle i j m hj hm))
      (convex_dyadicTriangleSet (hatTriangle k l n hl hn))) :
    EqualOrOppTriple
        (boundaryType (hatTriangle i j m hj hm)) (boundaryType (hatTriangle k l n hl hn)) ∧
      triangleArea (hatTriangle i j m hj hm) = triangleArea (hatTriangle k l n hl hn) ∧
      ((MapsVertices φ 1 ∧ l = j ∧ n = m ∧ ∃ p : ℤ, k = i + (j : ℤ) * p) ∨
      (MapsVertices φ (Equiv.swap 0 2) ∧
        l = j ∧ n = m ∧ ∃ p : ℤ, k = (m : ℤ) - i + (j : ℤ) * p) ∨
      (MapsVertices φ (Equiv.swap 1 2) ∧
        n = Int.gcd i j ∧ l = m * j / n ∧
          ∃ a : ℤ, k = a * (m : ℤ) ∧ a * i ≡ (n : ℤ) [ZMOD (j : ℤ)]) ∨
      (MapsVertices φ ((Equiv.swap 0 2).trans (Equiv.swap 1 2)) ∧
        n = Int.gcd ((m : ℤ) - i) j ∧ l = m * j / n ∧
          ∃ a : ℤ, k = a * (m : ℤ) ∧ a * ((m : ℤ) - i) ≡ (n : ℤ) [ZMOD (j : ℤ)]) ∨
      (MapsVertices φ ((Equiv.swap 1 2).trans (Equiv.swap 0 2)) ∧
        n = Int.gcd i j ∧ l = m * j / n ∧
          ∃ a : ℤ, k = (n : ℤ) - a * (m : ℤ) ∧ a * i ≡ (n : ℤ) [ZMOD (j : ℤ)]) ∨
      (MapsVertices φ (Equiv.swap 0 1) ∧
        n = Int.gcd ((m : ℤ) - i) j ∧ l = m * j / n ∧
          ∃ a : ℤ, k = (n : ℤ) - a * (m : ℤ) ∧ a * ((m : ℤ) - i) ≡ (n : ℤ) [ZMOD (j : ℤ)])) := by
  rcases (isAlmostRepParams_iff _ _).mp hjm with ⟨_, _, hj_odd, hm_odd⟩
  rcases (isAlmostRepParams_iff _ _).mp hln with ⟨_, _, hl_odd, hn_odd⟩
  refine ⟨boundaryType_cbModeIso_equalOrOpp φ,
    (triangleArea_cbModeIso_eq_of_almostRep hj hm hl hn hj_odd hm_odd hl_odd hn_odd φ).2.1, ?_⟩
  obtain ⟨σ, hσ, _⟩ := cbModeIso_perm_points φ
  have hmaps : MapsVertices φ σ := fun v ↦ hσ v
  rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hmaps, (arhathat_case_a hj hm hl hn hjm hln).mp ⟨φ, hmaps⟩⟩
  · exact Or.inr (Or.inl ⟨hmaps, (arhathat_case_b hj hm hl hn hjm hln).mp ⟨φ, hmaps⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hmaps, (arhathat_case_c hj hm hl hn hjm hln).mp ⟨φ, hmaps⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hmaps, (arhathat_case_d hj hm hl hn hjm hln).mp ⟨φ, hmaps⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hmaps, (arhathat_case_e hj hm hl hn hjm hln).mp ⟨φ, hmaps⟩⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hmaps, (arhathat_case_f hj hm hl hn hjm hln).mp ⟨φ, hmaps⟩⟩))))

/-- Sharp isomorphism classification for almost representative hats $\overline{T}_{i,j,m}$ and
$\overline{T}_{k,l,n}$: unconditionally, $\overline{T}_{i,j,m} \simeq \overline{T}_{k,l,n}$ iff one
of the six arithmetic conditions `(a)`–`(f)` holds (which automatically forces equal or opposite
boundary types and equal convex $\mathbb{R}$-hull areas), and each of the six vertex permutations
is realized by a $\mathcal{CB}$-mode isomorphism iff its arithmetic condition holds. -/
theorem theorem_arhathat {i k : ℤ} {j m l n : ℕ}
    (hj : 0 < j) (hm : 0 < m) (hl : 0 < l) (hn : 0 < n)
    (hjm : IsAlmostRepParams j m) (hln : IsAlmostRepParams l n) :
    (Nonempty (CBModeIso (convex_dyadicTriangleSet (hatTriangle i j m hj hm))
        (convex_dyadicTriangleSet (hatTriangle k l n hl hn))) →
      EqualOrOppTriple
        (boundaryType (hatTriangle i j m hj hm)) (boundaryType (hatTriangle k l n hl hn)) ∧
      triangleArea (hatTriangle i j m hj hm) = triangleArea (hatTriangle k l n hl hn)) ∧
    (Nonempty (CBModeIso (convex_dyadicTriangleSet (hatTriangle i j m hj hm))
        (convex_dyadicTriangleSet (hatTriangle k l n hl hn))) ↔
      (l = j ∧ n = m ∧ ∃ p : ℤ, k = i + (j : ℤ) * p) ∨
      (l = j ∧ n = m ∧ ∃ p : ℤ, k = (m : ℤ) - i + (j : ℤ) * p) ∨
      (n = Int.gcd i j ∧ l = m * j / n ∧
        ∃ a : ℤ, k = a * (m : ℤ) ∧ a * i ≡ (n : ℤ) [ZMOD (j : ℤ)]) ∨
      (n = Int.gcd ((m : ℤ) - i) j ∧ l = m * j / n ∧
        ∃ a : ℤ, k = a * (m : ℤ) ∧ a * ((m : ℤ) - i) ≡ (n : ℤ) [ZMOD (j : ℤ)]) ∨
      (n = Int.gcd i j ∧ l = m * j / n ∧
        ∃ a : ℤ, k = (n : ℤ) - a * (m : ℤ) ∧ a * i ≡ (n : ℤ) [ZMOD (j : ℤ)]) ∨
      (n = Int.gcd ((m : ℤ) - i) j ∧ l = m * j / n ∧
        ∃ a : ℤ, k = (n : ℤ) - a * (m : ℤ) ∧ a * ((m : ℤ) - i) ≡ (n : ℤ) [ZMOD (j : ℤ)])) ∧
    ((∃ φ : CBModeIso (convex_dyadicTriangleSet (hatTriangle i j m hj hm))
        (convex_dyadicTriangleSet (hatTriangle k l n hl hn)), MapsVertices φ 1) ↔
        l = j ∧ n = m ∧ ∃ p : ℤ, k = i + (j : ℤ) * p) ∧
    ((∃ φ : CBModeIso (convex_dyadicTriangleSet (hatTriangle i j m hj hm))
        (convex_dyadicTriangleSet (hatTriangle k l n hl hn)), MapsVertices φ (Equiv.swap 0 2)) ↔
        l = j ∧ n = m ∧ ∃ p : ℤ, k = (m : ℤ) - i + (j : ℤ) * p) ∧
    ((∃ φ : CBModeIso (convex_dyadicTriangleSet (hatTriangle i j m hj hm))
        (convex_dyadicTriangleSet (hatTriangle k l n hl hn)), MapsVertices φ (Equiv.swap 1 2)) ↔
        n = Int.gcd i j ∧ l = m * j / n ∧
          ∃ a : ℤ, k = a * (m : ℤ) ∧ a * i ≡ (n : ℤ) [ZMOD (j : ℤ)]) ∧
    ((∃ φ : CBModeIso (convex_dyadicTriangleSet (hatTriangle i j m hj hm))
        (convex_dyadicTriangleSet (hatTriangle k l n hl hn)),
      MapsVertices φ ((Equiv.swap 0 2).trans (Equiv.swap 1 2))) ↔
        n = Int.gcd ((m : ℤ) - i) j ∧ l = m * j / n ∧
          ∃ a : ℤ, k = a * (m : ℤ) ∧ a * ((m : ℤ) - i) ≡ (n : ℤ) [ZMOD (j : ℤ)]) ∧
    ((∃ φ : CBModeIso (convex_dyadicTriangleSet (hatTriangle i j m hj hm))
        (convex_dyadicTriangleSet (hatTriangle k l n hl hn)),
      MapsVertices φ ((Equiv.swap 1 2).trans (Equiv.swap 0 2))) ↔
        n = Int.gcd i j ∧ l = m * j / n ∧
          ∃ a : ℤ, k = (n : ℤ) - a * (m : ℤ) ∧ a * i ≡ (n : ℤ) [ZMOD (j : ℤ)]) ∧
    ((∃ φ : CBModeIso (convex_dyadicTriangleSet (hatTriangle i j m hj hm))
        (convex_dyadicTriangleSet (hatTriangle k l n hl hn)), MapsVertices φ (Equiv.swap 0 1)) ↔
        n = Int.gcd ((m : ℤ) - i) j ∧ l = m * j / n ∧
          ∃ a : ℤ, k = (n : ℤ) - a * (m : ℤ) ∧ a * ((m : ℤ) - i) ≡ (n : ℤ) [ZMOD (j : ℤ)]) := by
  refine ⟨fun ⟨φ⟩ ↦ ⟨(theorem_arhathat_of_cbModeIso hjm hln φ).1,
      (theorem_arhathat_of_cbModeIso hjm hln φ).2.1⟩, ⟨?_, ?_⟩,
    arhathat_case_a hj hm hl hn hjm hln, arhathat_case_b hj hm hl hn hjm hln,
    arhathat_case_c hj hm hl hn hjm hln, arhathat_case_d hj hm hl hn hjm hln,
    arhathat_case_e hj hm hl hn hjm hln, arhathat_case_f hj hm hl hn hjm hln⟩
  · rintro ⟨φ⟩
    rcases (theorem_arhathat_of_cbModeIso hjm hln φ).2.2 with
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · rintro (h | h | h | h | h | h)
    · obtain ⟨φ, _⟩ := (arhathat_case_a hj hm hl hn hjm hln).mpr h; exact ⟨φ⟩
    · obtain ⟨φ, _⟩ := (arhathat_case_b hj hm hl hn hjm hln).mpr h; exact ⟨φ⟩
    · obtain ⟨φ, _⟩ := (arhathat_case_c hj hm hl hn hjm hln).mpr h; exact ⟨φ⟩
    · obtain ⟨φ, _⟩ := (arhathat_case_d hj hm hl hn hjm hln).mpr h; exact ⟨φ⟩
    · obtain ⟨φ, _⟩ := (arhathat_case_e hj hm hl hn hjm hln).mpr h; exact ⟨φ⟩
    · obtain ⟨φ, _⟩ := (arhathat_case_f hj hm hl hn hjm hln).mpr h; exact ⟨φ⟩

/-! ### 5. Concrete Realizations from $T_{1,3,5}$ -/

/-- Starting from $T_{1,3,5}$, all six isomorphism vertex permutations are realized by
$T_{4,3,5}$ `(a)`, $T_{7,3,5}$ `(b)`, $T_{5,15,1}$ `(c)` and `(d)`, and $T_{11,15,1}$
`(e)` and `(f)`. -/
theorem example_iso_1_3_5 :
    (∃ φ : CBModeIso (convex_dyadicTriangleSet (hatTriangle 1 3 5 (by decide) (by decide)))
        (convex_dyadicTriangleSet (hatTriangle 4 3 5 (by decide) (by decide))),
      MapsVertices φ 1) ∧
    (∃ φ : CBModeIso (convex_dyadicTriangleSet (hatTriangle 1 3 5 (by decide) (by decide)))
        (convex_dyadicTriangleSet (hatTriangle 7 3 5 (by decide) (by decide))),
      MapsVertices φ (Equiv.swap 0 2)) ∧
    (∃ φ : CBModeIso (convex_dyadicTriangleSet (hatTriangle 1 3 5 (by decide) (by decide)))
        (convex_dyadicTriangleSet (hatTriangle 5 15 1 (by decide) (by decide))),
      MapsVertices φ (Equiv.swap 1 2)) ∧
    (∃ φ : CBModeIso (convex_dyadicTriangleSet (hatTriangle 1 3 5 (by decide) (by decide)))
        (convex_dyadicTriangleSet (hatTriangle 5 15 1 (by decide) (by decide))),
      MapsVertices φ ((Equiv.swap 0 2).trans (Equiv.swap 1 2))) ∧
    (∃ φ : CBModeIso (convex_dyadicTriangleSet (hatTriangle 1 3 5 (by decide) (by decide)))
        (convex_dyadicTriangleSet (hatTriangle 11 15 1 (by decide) (by decide))),
      MapsVertices φ ((Equiv.swap 1 2).trans (Equiv.swap 0 2))) ∧
    (∃ φ : CBModeIso (convex_dyadicTriangleSet (hatTriangle 1 3 5 (by decide) (by decide)))
        (convex_dyadicTriangleSet (hatTriangle 11 15 1 (by decide) (by decide))),
      MapsVertices φ (Equiv.swap 0 1)) := by
  have h35 : IsAlmostRepParams 3 5 :=
    (isAlmostRepParams_iff _ _).mpr ⟨by decide, by decide, ⟨1, rfl⟩, ⟨2, rfl⟩⟩
  have h151 : IsAlmostRepParams 15 1 :=
    (isAlmostRepParams_iff _ _).mpr ⟨by decide, by decide, ⟨7, rfl⟩, ⟨0, rfl⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (arhathat_case_a (by decide) (by decide) (by decide) (by decide) h35 h35).mpr
      ⟨rfl, rfl, 1, by ring⟩
  · exact (arhathat_case_b (by decide) (by decide) (by decide) (by decide) h35 h35).mpr
      ⟨rfl, rfl, 1, by ring⟩
  · exact (arhathat_case_c (by decide) (by decide) (by decide) (by decide) h35 h151).mpr
      ⟨by decide, by decide, 1, by ring, Int.modEq_iff_dvd.mpr ⟨0, by ring⟩⟩
  · exact (arhathat_case_d (by decide) (by decide) (by decide) (by decide) h35 h151).mpr
      ⟨by decide, by decide, 1, by ring, Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩⟩
  · exact (arhathat_case_e (by decide) (by decide) (by decide) (by decide) h35 h151).mpr
      ⟨by decide, by decide, -2, by ring, Int.modEq_iff_dvd.mpr ⟨1, by ring⟩⟩
  · exact (arhathat_case_f (by decide) (by decide) (by decide) (by decide) h35 h151).mpr
      ⟨by decide, by decide, -2, by ring, Int.modEq_iff_dvd.mpr ⟨3, by ring⟩⟩

end Papers.arxiv_2510_07244
