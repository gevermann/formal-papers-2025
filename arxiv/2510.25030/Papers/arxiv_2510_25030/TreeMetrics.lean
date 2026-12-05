module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daoji Huang, June Huh, Daniel Soskin,
   Botong Wang, "Bounded ratios for Lorentzian matrices", arXiv:2510.25030,
   https://arxiv.org/abs/2510.25030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2510_25030.BoundedRatios
public import Papers.arxiv_2510_25030.LorentzianMatrix

/-! # Triangular Hyperfield Inclusions, Phylogenetic Tree Metrics, and Cut Cones

This module formalizes the first half of Section 3 of *Bounded ratios for Lorentzian matrices*
(`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`):

- **`δ`-hyperbolic metrics and Gromov products** (`IsDeltaHyperbolic`, `gromovProd`) together with
  cherry leaf-peeling for `0`-hyperbolic metrics;
- **Proposition 3.1**: the inclusions `Δ_n(𝕋_0) ⊆ 𝕃_n ⊆ Δ_n(𝕋_2)`
  (`isLorentzian_of_isTriangularZeroMatrix`, `isTriangularMatrix_two_of_isLorentzian`) and their
  positive-entry counterparts (`posTriangularZero_subset_posLorentzian`,
  `posLorentzian_subset_posTriangularTwo`, `posTriangularZero_subset_posTriangular`);
- **Phylogenetic tree metrics and Lemma 3.2**: equivalence between
  `0`-hyperbolic metrics and phylogenetic tree metrics
  (`zeroHyperbolic_iff_phylogeneticTreeMetric`), identification of `\log \underline{Δ}_n^+(𝕋_0)`
  with tree metrics (`log_normPosTriangularZero_eq`, `log_normPosTriangularZero_eq_treeMetrics`),
  the convex hull identity `\mathrm{conv}(\log \underline{Δ}_n^+(𝕋_0)) = \mathrm{Cut}_n`
  (`convexHull_log_normPosTriangularZero_eq_cutCone`), and the duality
  `\underline{\mathrm{BR}}(Δ_n^+(𝕋_0)) = \mathrm{Cut}_n^\vee`
  (`reducedBoundedRatios_posTriangularZero_eq_dualCutCone`).

All results are proved under standard Lean axioms.

## Main declarations

- `IsDeltaHyperbolic`, `gromovProd`, `symmExt`
- `isLorentzian_of_mem_posTriangularZero`, `isLorentzian_of_isTriangularZeroMatrix`,
  `isTriangularMatrix_two_of_isLorentzian`, `posTriangularZero_subset_posLorentzian`,
  `posLorentzian_subset_posTriangularTwo`, `posTriangularZero_subset_posTriangular`
- `PhylogeneticTreeMetric`, `isDeltaHyperbolic_zero_of_phylogeneticTreeMetric`,
  `phylogeneticTreeMetric_of_isDeltaHyperbolic_zero`, `zeroHyperbolic_iff_phylogeneticTreeMetric`
- `log_normPosTriangularZero_eq`, `log_normPosTriangularZero_eq_treeMetrics`,
  `convexHull_log_normPosTriangularZero_eq_cutCone`,
  `reducedBoundedRatios_posTriangularZero_eq_dualCutCone`

## Source correspondence

- Section 1 (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`, lines 444–477): inclusions among
  `\underline{Δ}_n^+(𝕋_0)`, `\underline{𝕃}_n^+`, `\underline{Δ}_n^+(𝕋_2)`, and `Δ_n^+(𝕋_p)`.
- Section 3 (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`,
  lines 908–953): Proposition 3.1
  (`isLorentzian_of_isTriangularZeroMatrix`, `isTriangularMatrix_two_of_isLorentzian`).
- Section 3 (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`,
  lines 962–1008): Lemma 3.2
  (`zeroHyperbolic_iff_phylogeneticTreeMetric`, `log_normPosTriangularZero_eq`,
  `log_normPosTriangularZero_eq_treeMetrics`, `convexHull_log_normPosTriangularZero_eq_cutCone`,
  `reducedBoundedRatios_posTriangularZero_eq_dualCutCone`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_25030

open Matrix Finset Filter SimpleGraph

/-! ### Auxiliary Leaf-Collapsing Reindexing -/

private noncomputable def leafPred {m : ℕ} (u : Fin (m + 2)) (v₀ : Fin (m + 1))
    (i : Fin (m + 2)) : Fin (m + 1) :=
  if h : i = u then v₀ else (Fin.exists_succAbove_eq h).choose

private lemma leafPred_self {m : ℕ} (u : Fin (m + 2)) (v₀ : Fin (m + 1)) :
    leafPred u v₀ u = v₀ := by simp [leafPred]

private lemma succAbove_leafPred {m : ℕ} (u : Fin (m + 2)) (v₀ : Fin (m + 1))
    {z : Fin (m + 2)} (hz : z ≠ u) : u.succAbove (leafPred u v₀ z) = z := by
  rw [show leafPred u v₀ z = (Fin.exists_succAbove_eq hz).choose from
    dite_eq_right fun h ↦ False.elim (hz h)]
  exact (Fin.exists_succAbove_eq hz).choose_spec

private lemma leafPred_eq_v₀ {m : ℕ} {u v : Fin (m + 2)} {v₀ : Fin (m + 1)}
    (huv : u ≠ v) (hv₀ : u.succAbove v₀ = v) : leafPred u v₀ v = v₀ :=
  u.succAbove_right_injective ((succAbove_leafPred u v₀ huv.symm).trans hv₀.symm)

private lemma leafPred_ne_v₀ {m : ℕ} {u v : Fin (m + 2)} {v₀ : Fin (m + 1)}
    (hv₀ : u.succAbove v₀ = v) {z : Fin (m + 2)} (hzu : z ≠ u) (hzv : z ≠ v) :
    leafPred u v₀ z ≠ v₀ :=
  fun h ↦ hzv (by rw [← succAbove_leafPred u v₀ hzu, h, hv₀])

/-! ### `δ`-Hyperbolic Metrics, Gromov Product, and Cherry Leaf-Peeling -/

/-- A pseudometric `d : Fin n → Fin n → ℝ` (zero diagonal, symmetric, nonnegative, satisfying the
triangle inequality) is *`δ`-hyperbolic* if
`d i j + d k l ≤ max (d i k + d j l + 2 * δ) (d i l + d j k + 2 * δ)` for all `i, j, k, l : Fin n`.
-/
def IsDeltaHyperbolic {n : ℕ} (δ : ℝ) (d : Fin n → Fin n → ℝ) : Prop :=
  (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i) ∧ (∀ i j, 0 ≤ d i j) ∧
    (∀ i j k, d i k ≤ d i j + d j k) ∧
    ∀ i j k l : Fin n, d i j + d k l ≤ max (d i k + d j l + 2 * δ) (d i l + d j k + 2 * δ)

lemma isDeltaHyperbolic_iff {n : ℕ} {δ : ℝ} {d : Fin n → Fin n → ℝ} :
    IsDeltaHyperbolic δ d ↔
      (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i) ∧ (∀ i j, 0 ≤ d i j) ∧
        (∀ i j k, d i k ≤ d i j + d j k) ∧
        ∀ i j k l : Fin n, d i j + d k l ≤ max (d i k + d j l + 2 * δ) (d i l + d j k + 2 * δ) :=
  by rfl

lemma IsDeltaHyperbolic.diag {n : ℕ} {δ : ℝ} {d : Fin n → Fin n → ℝ}
    (hd : IsDeltaHyperbolic δ d) (i : Fin n) : d i i = 0 := hd.1 i

lemma IsDeltaHyperbolic.symm {n : ℕ} {δ : ℝ} {d : Fin n → Fin n → ℝ}
    (hd : IsDeltaHyperbolic δ d) (i j : Fin n) : d i j = d j i := hd.2.1 i j

lemma IsDeltaHyperbolic.nonneg {n : ℕ} {δ : ℝ} {d : Fin n → Fin n → ℝ}
    (hd : IsDeltaHyperbolic δ d) (i j : Fin n) : 0 ≤ d i j := hd.2.2.1 i j

lemma IsDeltaHyperbolic.triangle {n : ℕ} {δ : ℝ} {d : Fin n → Fin n → ℝ}
    (hd : IsDeltaHyperbolic δ d) (i j k : Fin n) : d i k ≤ d i j + d j k := hd.2.2.2.1 i j k

lemma IsDeltaHyperbolic.four_point {n : ℕ} {δ : ℝ} {d : Fin n → Fin n → ℝ}
    (hd : IsDeltaHyperbolic δ d) (i j k l : Fin n) :
    d i j + d k l ≤ max (d i k + d j l + 2 * δ) (d i l + d j k + 2 * δ) := hd.2.2.2.2 i j k l

/-- For `δ = 0`, zero diagonal, symmetry, and the four-point condition automatically imply
nonnegativity and the triangle inequality. -/
lemma isDeltaHyperbolic_zero_mk {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hdiag : ∀ i, d i i = 0) (hsymm : ∀ i j, d i j = d j i)
    (h4 : ∀ i j k l : Fin n, d i j + d k l ≤ max (d i k + d j l) (d i l + d j k)) :
    IsDeltaHyperbolic 0 d := by
  have htri : ∀ i j k : Fin n, d i k ≤ d i j + d j k := fun i j k ↦ by
    have h := h4 i k j j; rw [hdiag j, add_zero, hsymm k j, max_self] at h; exact h
  have hnonneg : ∀ i j : Fin n, 0 ≤ d i j := fun i j ↦ by
    have h := htri i j i; rw [hdiag i, hsymm j i] at h; linarith
  refine ⟨hdiag, hsymm, hnonneg, htri, fun i j k l ↦ ?_⟩
  simp only [mul_zero, add_zero]; exact h4 i j k l

/-- The Gromov product `(x | y)_r := (d(r, x) + d(r, y) - d(x, y)) / 2` with basepoint `r`. -/
noncomputable def gromovProd {n : ℕ} (d : Fin n → Fin n → ℝ) (r x y : Fin n) : ℝ :=
  (d r x + d r y - d x y) / 2

lemma gromovProd_def {n : ℕ} (d : Fin n → Fin n → ℝ) (r x y : Fin n) :
    gromovProd d r x y = (d r x + d r y - d x y) / 2 := by rfl

lemma gromovProd_self {n : ℕ} {δ : ℝ} {d : Fin n → Fin n → ℝ}
    (hd : IsDeltaHyperbolic δ d) (r x : Fin n) : gromovProd d r x x = d r x := by
  simp only [gromovProd, hd.diag x]; ring

lemma gromovProd_symm {n : ℕ} {δ : ℝ} {d : Fin n → Fin n → ℝ}
    (hd : IsDeltaHyperbolic δ d) (r x y : Fin n) : gromovProd d r x y = gromovProd d r y x := by
  simp only [gromovProd, hd.symm x y]; ring

lemma gromovProd_le_left {n : ℕ} {δ : ℝ} {d : Fin n → Fin n → ℝ}
    (hd : IsDeltaHyperbolic δ d) (r x y : Fin n) : gromovProd d r x y ≤ d r x := by
  have htri := hd.triangle r x y; simp only [gromovProd]; linarith

lemma dist_eq_of_gromovProd {n : ℕ} (d : Fin n → Fin n → ℝ) (r x y : Fin n) :
    d x y = d r x + d r y - 2 * gromovProd d r x y := by
  simp only [gromovProd]; ring

lemma gromovProd_approx_ultrametric {n : ℕ} {δ : ℝ} {d : Fin n → Fin n → ℝ}
    (hd : IsDeltaHyperbolic δ d) (r x y z : Fin n) :
    min (gromovProd d r x z) (gromovProd d r z y) - δ ≤ gromovProd d r x y := by
  have h4 := hd.four_point x y r z
  rw [hd.symm x r, hd.symm y r, hd.symm y z] at h4
  simp only [gromovProd]
  rcases le_max_iff.mp h4 with h1 | h2
  · exact le_trans (sub_le_sub_right (min_le_right _ _) δ) (by linarith)
  · exact le_trans (sub_le_sub_right (min_le_left _ _) δ) (by linarith)

private lemma gromovProd_ultrametric {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hd : IsDeltaHyperbolic 0 d) (r x y z : Fin n) :
    min (gromovProd d r x z) (gromovProd d r z y) ≤ gromovProd d r x y := by
  simpa using gromovProd_approx_ultrametric hd r x y z

/-- Pairwise sum inequality deduced from the min-ultrametric inequality. -/
lemma ultrametric_four_point_sum {n : ℕ} {g : Fin n → Fin n → ℝ}
    (hgs : ∀ a b, g a b = g b a) (hultra : ∀ x y z, min (g x z) (g z y) ≤ g x y)
    (a b c e : Fin n) : min (g a c + g b e) (g a e + g b c) ≤ g a b + g c e := by
  wlog h_ac_bc : g a c ≤ g b c generalizing a b
  · have hrec := this b a (le_of_not_ge h_ac_bc)
    rwa [hgs b a, add_comm (g b e), add_comm (g b c), min_comm] at hrec
  have hac_ab : g a c ≤ g a b := by
    have h1 := hultra a b c; rw [hgs c b, min_eq_left h_ac_bc] at h1; exact h1
  rcases le_total (g b c) (g b e) with h_bc_be | h_be_bc
  · have hbc_ce : g b c ≤ g c e := by
      have h1 := hultra c e b; rw [hgs c b, min_eq_left h_bc_be] at h1; exact h1
    have h2 := hultra a b e; rw [hgs e b] at h2
    rcases min_le_iff.mp h2 with hae_ab | hbe_ab
    · exact le_trans (min_le_right _ _) (add_le_add hae_ab hbc_ce)
    · exact le_trans (min_le_left _ _) (by linarith [le_trans h_ac_bc hbc_ce, hbe_ab])
  · have hbe_ce : g b e ≤ g c e := by
      have h1 := hultra c e b; rw [hgs c b, min_eq_right h_be_bc] at h1; exact h1
    exact le_trans (min_le_left _ _) (add_le_add hac_ab hbe_ce)

private lemma isDeltaHyperbolic_zero_of_gromovProd {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hdiag : ∀ i, d i i = 0) (hsymm : ∀ i j, d i j = d j i) (r : Fin n)
    (hultra : ∀ x y z, min (gromovProd d r x z) (gromovProd d r z y) ≤ gromovProd d r x y) :
    IsDeltaHyperbolic 0 d := by
  refine isDeltaHyperbolic_zero_mk hdiag hsymm fun i j k l ↦ ?_
  have hsum := ultrametric_four_point_sum
    (fun a b ↦ by simp only [gromovProd, hsymm a b]; ring) hultra i j k l
  simp only [gromovProd] at hsum
  rcases min_le_iff.mp hsum with hl | hr
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

private lemma exists_cherry_leaf_peeling {m : ℕ} {d : Fin (m + 2) → Fin (m + 2) → ℝ}
    (hd : IsDeltaHyperbolic 0 d) :
    ∃ (u v : Fin (m + 2)) (_ : u ≠ v) (ℓ_u ℓ_v : ℝ) (v₀ : Fin (m + 1))
      (d_w : Fin (m + 1) → Fin (m + 1) → ℝ),
      u.succAbove v₀ = v ∧ 0 ≤ ℓ_u ∧ 0 ≤ ℓ_v ∧ IsDeltaHyperbolic 0 d_w ∧
      ∀ a b : Fin (m + 2), a ≠ b → d a b = (if a = u then ℓ_u else if a = v then ℓ_v else 0) +
        (if b = u then ℓ_u else if b = v then ℓ_v else 0) +
        d_w (leafPred u v₀ a) (leafPred u v₀ b) := by
  let r : Fin (m + 2) := 0
  let g := gromovProd d r
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ :=
    (Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) ↦ p.1 ≠ p.2).exists_max_image
      (fun p ↦ g p.1 p.2) ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.zero_ne_one⟩⟩
  let u := p₀.1; let v := p₀.2
  have huv : u ≠ v := (Finset.mem_filter.mp hp₀_mem).2
  have hmax : ∀ x y, x ≠ y → g x y ≤ g u v := fun x y hxy ↦
    hp₀_max (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
  have hg_eq : ∀ k, k ≠ u → k ≠ v → g u k = g v k := fun k hku hkv ↦ by
    have h1 := gromovProd_ultrametric hd r u k v; rw [min_eq_right (hmax v k hkv.symm)] at h1
    have h2 := gromovProd_ultrametric hd r v k u
    rw [gromovProd_symm hd r v u, min_eq_right (hmax u k hku.symm)] at h2
    exact le_antisymm h2 h1
  let ℓ_u := (d u v + d r u - d r v) / 2
  let ℓ_v := (d u v + d r v - d r u) / 2
  have hℓu_nonneg : 0 ≤ ℓ_u := by have h := hd.triangle r u v; simp only [ℓ_u]; linarith
  have hℓv_nonneg : 0 ≤ ℓ_v := by
    have h := hd.triangle r v u; rw [hd.symm v u] at h; simp only [ℓ_v]; linarith
  obtain ⟨v₀, hv₀⟩ := Fin.exists_succAbove_eq (x := v) (y := u) huv.symm
  let ι := u.succAbove
  let d_w : Fin (m + 1) → Fin (m + 1) → ℝ := fun j₁ j₂ ↦
    if j₁ = j₂ then 0 else if j₁ = v₀ then d v (ι j₂) - ℓ_v
    else if j₂ = v₀ then d (ι j₁) v - ℓ_v else d (ι j₁) (ι j₂)
  have hdw_diag : ∀ j, d_w j j = 0 := fun j ↦ by simp [d_w]
  have hdw_symm : ∀ j₁ j₂, d_w j₁ j₂ = d_w j₂ j₁ := fun j₁ j₂ ↦ by
    simp only [d_w]; split_ifs <;> simp_all [hd.symm]
  have hvw_pair : ∀ x y, x ≠ v₀ → y ≠ v₀ → d (ι x) (ι y) + 2 * ℓ_v ≤ d v (ι x) + d v (ι y) :=
    fun x y hx hy ↦ by
      have hgx := hmax v (ι x) fun h ↦ hx (u.succAbove_right_injective (h.symm.trans hv₀.symm))
      have hgy := hmax v (ι y) fun h ↦ hy (u.succAbove_right_injective (h.symm.trans hv₀.symm))
      have h4 := hd.four_point (ι x) (ι y) r v
      rw [hd.symm (ι x) r, hd.symm (ι y) r, hd.symm (ι x) v, hd.symm (ι y) v,
        mul_zero, add_zero] at h4
      simp only [g, gromovProd, ℓ_v] at hgx hgy ⊢
      rcases le_max_iff.mp h4 with hl | hr <;> linarith
  have hgw_eq : ∀ x y : Fin (m + 1), gromovProd d_w v₀ x y =
      if x = v₀ ∨ y = v₀ then 0 else gromovProd d v (ι x) (ι y) - ℓ_v := fun x y ↦ by
    by_cases hx : x = v₀; · subst hx; simp [gromovProd, hdw_diag]
    by_cases hy : y = v₀; · subst hy; simp [gromovProd, hx, hdw_diag, hdw_symm]
    by_cases hxy : x = y; · subst hxy; simp [gromovProd, d_w, hx, Ne.symm hx, hd.diag]
    simp only [gromovProd, d_w, hx, hy, Ne.symm hx, Ne.symm hy, hxy, or_self, ↓reduceIte]; ring
  have hgw_nonneg : ∀ x y : Fin (m + 1), 0 ≤ gromovProd d_w v₀ x y := fun x y ↦ by
    rw [hgw_eq]; split_ifs with h; · exact le_rfl
    push Not at h; have hp := hvw_pair x y h.1 h.2; simp only [gromovProd]; linarith
  have hdw_4pt : IsDeltaHyperbolic 0 d_w :=
    isDeltaHyperbolic_zero_of_gromovProd hdw_diag hdw_symm v₀ fun x y z ↦ by
      by_cases hxz : x = v₀ ∨ z = v₀
      · rw [hgw_eq x z, ite_eq_left_iff.mpr fun h ↦ False.elim (h hxz)]
        exact le_trans (min_le_left _ _) (hgw_nonneg _ _)
      by_cases hy : y = v₀
      · rw [hgw_eq z y, ite_eq_left_iff.mpr fun h ↦ False.elim (h (Or.inr hy))]
        exact le_trans (min_le_right _ _) (hgw_nonneg _ _)
      push Not at hxz
      simp only [hgw_eq, hxz.1, hxz.2, hy, or_self, ↓reduceIte]
      have hu := gromovProd_ultrametric hd v (ι x) (ι y) (ι z)
      rcases le_total (gromovProd d v (ι x) (ι z)) (gromovProd d v (ι z) (ι y)) with hle | hge
      · rw [min_eq_left hle] at hu; exact le_trans (min_le_left _ _) (by linarith)
      · rw [min_eq_right hge] at hu; exact le_trans (min_le_right _ _) (by linarith)
  have h_u_any : ∀ b, u ≠ b →
      d u b = ℓ_u + (if b = v then ℓ_v else 0) + d_w v₀ (leafPred u v₀ b) := fun b hub ↦ by
    by_cases hbv : b = v
    · subst hbv; simp only [↓reduceIte, leafPred_eq_v₀ huv hv₀, hdw_diag, ℓ_u, ℓ_v]; ring
    have hgk := hg_eq b (Ne.symm hub) hbv
    have hne := leafPred_ne_v₀ hv₀ (Ne.symm hub) hbv
    simp only [g, gromovProd] at hgk
    simp only [d_w, hne.symm, ↓reduceIte, hbv, ℓ_u, ℓ_v]
    rw [show ι (leafPred u v₀ b) = b from succAbove_leafPred u v₀ (Ne.symm hub)]; linarith
  have h_v_any : ∀ c, c ≠ u → c ≠ v → d v c = ℓ_v + d_w v₀ (leafPred u v₀ c) := fun c hcu hcv ↦ by
    have hne := leafPred_ne_v₀ hv₀ hcu hcv
    simp only [d_w, hne.symm, ↓reduceIte]
    rw [show ι (leafPred u v₀ c) = c from succAbove_leafPred u v₀ hcu]; ring
  refine ⟨u, v, huv, ℓ_u, ℓ_v, v₀, d_w, hv₀, hℓu_nonneg, hℓv_nonneg, hdw_4pt, fun a b hab ↦ ?_⟩
  by_cases hau : a = u; · subst hau; simp [hab.symm, leafPred_self, h_u_any b hab]
  by_cases hbu : b = u
  · subst hbu; rw [hd.symm a u, hdw_symm]; simp [hau, leafPred_self, h_u_any a hab.symm, add_comm]
  by_cases hav : a = v
  · subst hav; simp [huv.symm, hab.symm, hbu, leafPred_eq_v₀ huv hv₀, h_v_any b hbu hab.symm]
  by_cases hbv : b = v
  · subst hbv; rw [hd.symm a v, hdw_symm]
    simp [hau, hav, huv.symm, leafPred_eq_v₀ huv hv₀, h_v_any a hau hab]
  simp only [hau, hav, hbu, hbv, ↓reduceIte, zero_add, d_w, ι,
    leafPred_ne_v₀ hv₀ hau hav, leafPred_ne_v₀ hv₀ hbu hbv]
  split_ifs with hp
  · exact False.elim (hab ((succAbove_leafPred u v₀ hau).symm.trans
      ((congrArg u.succAbove hp).trans (succAbove_leafPred u v₀ hbu))))
  · rw [succAbove_leafPred u v₀ hau, succAbove_leafPred u v₀ hbu]

private lemma log_add_le_max_of_mul {a b c d e f : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h : a * b ≤ max (c * d) (e * f)) :
    Real.log a + Real.log b ≤ max (Real.log c + Real.log d) (Real.log e + Real.log f) := by
  rw [← Real.log_mul (ne_of_gt ha) (ne_of_gt hb)]
  rcases le_max_iff.mp h with hl | hr
  · rw [← Real.log_mul (ne_of_gt hc) (ne_of_gt hd)]
    exact le_max_of_le_left (Real.log_le_log (mul_pos ha hb) hl)
  · rw [← Real.log_mul (ne_of_gt he) (ne_of_gt hf)]
    exact le_max_of_le_right (Real.log_le_log (mul_pos ha hb) hr)

private lemma zeroHyperbolic_log_of_normPosTriangularZero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ normPosTriangularSet n 0) : IsDeltaHyperbolic 0 (fun i j ↦ Real.log (M i j)) := by
  rw [mem_normPosTriangularSet, mem_posTriangularSet_zero] at hM
  obtain ⟨⟨⟨hSymm, _, h4⟩, hPos⟩, hDiag⟩ := hM
  exact isDeltaHyperbolic_zero_mk (fun i ↦ by simp [hDiag i])
    (fun i j ↦ congrArg Real.log (hSymm.apply j i))
    fun i j k l ↦ log_add_le_max_of_mul (hPos i j) (hPos k l)
      (hPos i k) (hPos j l) (hPos i l) (hPos j k) (h4 i j k l).1

/-- Entrywise exponential of a `0`-hyperbolic metric belongs to `posTriangularSet n 0`. -/
lemma exp_mem_posTriangularZero_of_zeroHyperbolic {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hd : IsDeltaHyperbolic 0 d) :
    (Matrix.of fun i j ↦ Real.exp (d i j)) ∈ posTriangularSet n 0 := by
  rw [mem_posTriangularSet_zero]
  have hstep : ∀ a b c e : Fin n, Real.exp (d a b) * Real.exp (d c e) ≤
      max (Real.exp (d a c) * Real.exp (d b e)) (Real.exp (d a e) * Real.exp (d b c)) := by
    intro a b c e; simp only [← Real.exp_add]
    have h4 := hd.four_point a b c e; simp only [mul_zero, add_zero] at h4
    rcases le_max_iff.mp h4 with hl | hr
    · exact le_max_of_le_left (Real.exp_le_exp.mpr hl)
    · exact le_max_of_le_right (Real.exp_le_exp.mpr hr)
  refine ⟨⟨by ext i j; simp [hd.symm i j], fun _ _ ↦ Real.exp_nonneg _, fun i j k l ↦ ?_⟩,
    fun _ _ ↦ Real.exp_pos _⟩
  simp only [Matrix.of_apply]
  exact ⟨hstep i j k l, by simpa only [hd.symm k j] using hstep i k j l,
    by simpa only [hd.symm l k, hd.symm l j] using hstep i l j k⟩

/-! ### Inclusions `Δ_n(𝕋_0) ⊆ 𝕃_n ⊆ Δ_n(𝕋_2)` -/

private lemma isLorentzian_of_normPos_zeroHyperbolic : ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ},
      M.IsSymm → (∀ i j, 0 < M i j) → (∀ i, M i i = 1) →
      IsDeltaHyperbolic 0 (fun i j ↦ Real.log (M i j)) → IsLorentzian M
  | 0, M, _, _, _, _ => by rw [Subsingleton.elim M 0]; exact IsLorentzian.zero 0
  | 1, M, hSymm, hPos, _, _ => by
      rw [isLorentzian_iff_exists_linearMap_nonpos hSymm (fun i j ↦ le_of_lt (hPos i j))]
      exact ⟨⟨⟨fun x ↦ x 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun x hfx ↦ by
        simp [dotProduct, Matrix.mulVec, show x 0 = 0 from hfx]⟩
  | m + 2, M, hSymm, hPos, hDiag, hd => by
      obtain ⟨u, v, huv, ℓ_u, ℓ_v, v₀, d_w, hv₀, hℓu, hℓv, hdw, hdecomp⟩ :=
        exists_cherry_leaf_peeling hd
      let N_w : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun j₁ j₂ ↦ Real.exp (d_w j₁ j₂)
      have hNw_symm : N_w.IsSymm := by ext j₁ j₂; simp [N_w, hdw.symm j₁ j₂]
      have hNw_lor := isLorentzian_of_normPos_zeroHyperbolic hNw_symm (fun _ _ ↦ Real.exp_pos _)
        (fun j ↦ by simp [N_w, hdw.diag j]) (by simpa [N_w] using hdw)
      let a := Real.exp ℓ_u; let b := Real.exp ℓ_v
      have ha1 : 1 ≤ a := Real.one_le_exp hℓu
      have hb1 : 1 ≤ b := Real.one_le_exp hℓv
      let predU := leafPred u v₀
      let wU : Fin (m + 2) → ℝ := fun i ↦ if i = u then a else if i = v then b else 1
      let B : Matrix (Fin (m + 1)) (Fin (m + 2)) ℝ :=
        Matrix.of fun j i ↦ if predU i = j then wU i else 0
      let M'' := Bᵀ * N_w * B
      have hM''_entry : ∀ i k, M'' i k = wU i * wU k * N_w (predU i) (predU k) := fun i k ↦ by
        simp only [M'', Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply]
        rw [Finset.sum_eq_single (predU k) (fun j _ hj ↦ by simp [Ne.symm hj])
          (fun h ↦ False.elim (h (Finset.mem_univ _))),
          Finset.sum_eq_single (predU i) (fun j _ hj ↦ by simp [Ne.symm hj])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp only [↓reduceIte]; ring
      have hM''_symm : M''.IsSymm := by
        ext i j; simp only [transpose_apply, hM''_entry, hNw_symm.apply]; ring
      have hM''_nonneg : ∀ i j, 0 ≤ M'' i j := fun i j ↦ by
        rw [hM''_entry]; simp only [wU, N_w, Matrix.of_apply]; split_ifs <;> positivity
      have hM''_lor : IsLorentzian M'' := by
        rw [isLorentzian_iff_exists_linearMap_nonpos hM''_symm hM''_nonneg]
        obtain ⟨f, hf⟩ := (isLorentzian_iff_exists_linearMap_nonpos hNw_symm
          (fun _ _ ↦ Real.exp_nonneg _)).mp hNw_lor
        refine ⟨f.comp (Matrix.mulVecLin B), fun x hfx ↦ ?_⟩
        rw [show dotProduct x (M'' *ᵥ x) = dotProduct (B *ᵥ x) (N_w *ᵥ (B *ᵥ x)) by
          simp only [M'', ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose]]
        exact hf (B *ᵥ x) hfx
      let d_sub : Fin (m + 2) → ℝ := fun i ↦
        if i = u then a ^ 2 - 1 else if i = v then b ^ 2 - 1 else 0
      have hM_eq_sub : M = M'' - Matrix.diagonal d_sub := by
        ext i j; change M i j = M'' i j - Matrix.diagonal d_sub i j
        by_cases hij : i = j
        · subst i; rw [Matrix.diagonal_apply_eq, hM''_entry]; dsimp only [predU]
          by_cases hiu : j = u
          · subst j; simp [wU, d_sub, leafPred_self, N_w, hdw.diag v₀, hDiag u, sq]
          by_cases hiv : j = v
          · subst j
            simp [wU, d_sub, Ne.symm huv, leafPred_eq_v₀ huv hv₀, N_w, hdw.diag v₀, hDiag v, sq]
          · simp [wU, d_sub, hiu, hiv, N_w, hdw.diag, hDiag j]
        · rw [Matrix.diagonal_apply_ne _ hij, sub_zero, hM''_entry, ← Real.exp_log (hPos i j),
            hdecomp i j hij, Real.exp_add, Real.exp_add]
          have hw_exp : ∀ x, Real.exp (if x = u then ℓ_u else if x = v then ℓ_v else 0) = wU x :=
            fun x ↦ by
              by_cases hxu : x = u; · simp [wU, hxu, a]
              by_cases hxv : x = v; · simp [wU, huv.symm, hxv, b]
              simp [wU, hxu, hxv]
          rw [hw_exp i, hw_exp j]; simp only [N_w, Matrix.of_apply, predU]
      rw [hM_eq_sub]
      exact hM''_lor.sub_diagonal_nonneg d_sub
        (fun i ↦ by simp only [d_sub]; split_ifs <;> nlinarith)
        fun i ↦ by rw [← hM_eq_sub]; exact le_of_lt (hPos i i)

/-- Every strictly positive matrix in `Δ_n(𝕋_0)` is Lorentzian. -/
theorem isLorentzian_of_mem_posTriangularZero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ posTriangularSet n 0) : IsLorentzian M := by
  rw [mem_posTriangularSet_zero] at hM
  obtain ⟨⟨hSymm, _, h4⟩, hPos⟩ := hM
  let c : Fin n → ℝ := fun i ↦ (M i i)⁻¹.sqrt
  have hc : ∀ i, 0 < c i := fun i ↦ Real.sqrt_pos.mpr (inv_pos.mpr (hPos i i))
  let M' := Matrix.diagonal c * M * Matrix.diagonal c
  have hM'_symm : M'.IsSymm := by
    ext i j; simp only [M', transpose_apply, diagonal_mul, mul_diagonal]; rw [hSymm.apply j i]; ring
  have hM'_pos : ∀ i j, 0 < M' i j := fun i j ↦ by
    simp only [M', diagonal_mul, mul_diagonal]; exact mul_pos (mul_pos (hc i) (hPos i j)) (hc j)
  have hM'_diag : ∀ i, M' i i = 1 := fun i ↦ by
    simp only [M', diagonal_mul, mul_diagonal, c]
    rw [mul_right_comm, ← sq, Real.sq_sqrt (inv_nonneg.mpr (le_of_lt (hPos i i))),
      inv_mul_cancel₀ (ne_of_gt (hPos i i))]
  have hM'_mem : M' ∈ normPosTriangularSet n 0 := by
    rw [mem_normPosTriangularSet, mem_posTriangularSet_zero]
    refine ⟨⟨⟨hM'_symm, fun i j ↦ le_of_lt (hM'_pos i j), fun i j k l ↦ ?_⟩, hM'_pos⟩, hM'_diag⟩
    have hstep : ∀ a b c' e : Fin n, M a b * M c' e ≤ max (M a c' * M b e) (M a e * M b c') →
        M' a b * M' c' e ≤ max (M' a c' * M' b e) (M' a e * M' b c') := fun a b c' e h ↦ by
      dsimp only [M']; simp only [diagonal_mul, mul_diagonal]
      have hnn : 0 ≤ c a * c b * c c' * c e := by
        have := hc a; have := hc b; have := hc c'; have := hc e; positivity
      rcases le_max_iff.mp h with hl | hr
      · exact le_max_of_le_left (by have := mul_le_mul_of_nonneg_left hl hnn; linarith)
      · exact le_max_of_le_right (by have := mul_le_mul_of_nonneg_left hr hnn; linarith)
    exact ⟨hstep i j k l (h4 i j k l).1,
      by simpa only [hM'_symm.apply k j] using hstep i k j l (h4 i k j l).1,
      by simpa only [hM'_symm.apply l k, hM'_symm.apply l j] using hstep i l j k (h4 i l j k).1⟩
  have hM'_lor := isLorentzian_of_normPos_zeroHyperbolic hM'_symm hM'_pos hM'_diag
    (zeroHyperbolic_log_of_normPosTriangularZero hM'_mem)
  rw [← show Matrix.diagonal (fun i ↦ (c i)⁻¹) * M' * Matrix.diagonal (fun i ↦ (c i)⁻¹) = M by
    ext i j; simp only [M', diagonal_mul, mul_diagonal]
    have hci := ne_of_gt (hc i); have hcj := ne_of_gt (hc j); field_simp [hci, hcj]]
  exact hM'_lor.diagScaling fun i ↦ inv_nonneg.mpr (le_of_lt (hc i))

private lemma tendsto_finset_sum_seq {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ) (l : ι → ℝ)
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (nhds (l i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, g i k) atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma isLorentzian_of_tendsto {n : ℕ} {Mseq : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hL : ∀ k, IsLorentzian (Mseq k))
    (htend : ∀ i j, Tendsto (fun k ↦ Mseq k i j) atTop (nhds (M i j))) : IsLorentzian M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim M 0]; exact IsLorentzian.zero 0
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  classical
  have hSymm : M.IsSymm := by
    ext i j; exact tendsto_nhds_unique (htend j i)
      (by simpa only [(hL _).isSymm.apply i j] using htend i j)
  have hNonneg : ∀ i j, 0 ≤ M i j := fun i j ↦ ge_of_tendsto' (htend i j) fun k ↦ (hL k).nonneg i j
  rw [isLorentzian_iff_exists_linearMap_nonpos hSymm hNonneg]
  choose f₀ hf₀ using fun k ↦
    (isLorentzian_iff_exists_linearMap_nonpos (hL k).isSymm (hL k).nonneg).mp (hL k)
  let e₀ : Fin n := ⟨0, hn⟩
  let f : ℕ → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun k ↦
    if f₀ k = 0 then ⟨⟨fun x ↦ x e₀, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ else f₀ k
  have hf : ∀ k x, f k x = 0 → dotProduct x (Mseq k *ᵥ x) ≤ 0 := fun k x hfx ↦ by
    dsimp only [f] at hfx; split_ifs at hfx with h0
    · exact hf₀ k x (by simp [h0])
    · exact hf₀ k x hfx
  let cvec : ℕ → Fin n → ℝ := fun k i ↦ f k (Pi.single i 1)
  have hc_ne : ∀ k, ∃ i, cvec k i ≠ 0 := fun k ↦ by
    by_contra hall; push Not at hall
    have hfk0 : f k = 0 := LinearMap.ext fun v ↦ by
      rw [show v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) by ext l; simp [Pi.single_apply]]
      simp [map_sum, map_smul, cvec, hall]
    dsimp only [f] at hfk0; split_ifs at hfk0 with h0
    · have h1 := congrArg (fun g : (Fin n → ℝ) →ₗ[ℝ] ℝ ↦ g (Pi.single e₀ 1)) hfk0; simp at h1
    · exact h0 hfk0
  have hpeak : ∀ k, ∃ i₀ : Fin n, cvec k i₀ ≠ 0 ∧ ∀ i, |cvec k i| ≤ |cvec k i₀| := fun k ↦ by
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_max_image Finset.univ (fun i ↦ |cvec k i|) Finset.univ_nonempty
    obtain ⟨j, hj⟩ := hc_ne k
    refine ⟨i₀, fun h0 ↦ hj (abs_eq_zero.mp ?_), fun i ↦ hi₀ i (Finset.mem_univ i)⟩
    exact le_antisymm (by simpa [h0] using hi₀ j (Finset.mem_univ j)) (abs_nonneg _)
  choose idx hidx_ne hidx_max using hpeak
  let u : ℕ → Fin n → ℝ := fun k i ↦ cvec k i / cvec k (idx k)
  have hu_mem : ∀ k, u k ∈ Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) := fun k i _ ↦ by
    rw [Set.mem_Icc, ← abs_le, abs_div]
    exact (div_le_one (abs_pos.mpr (hidx_ne k))).mpr (hidx_max k i)
  have hu_orth : ∀ k (x : Fin n → ℝ), dotProduct (u k) x = 0 → dotProduct x (Mseq k *ᵥ x) ≤ 0 :=
    fun k x hux ↦ hf k x <| by
      rw [show x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) by ext j; simp [Pi.single_apply]]
      simp only [map_sum, map_smul, smul_eq_mul]
      have hmul : (∑ i : Fin n, x i * cvec k i) / cvec k (idx k) = 0 := by
        simpa [dotProduct, u, mul_div_assoc, mul_comm, Finset.sum_div] using hux
      exact (div_eq_zero_iff.mp hmul).resolve_right (hidx_ne k)
  obtain ⟨u₀, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).tendsto_subseq hu_mem
  obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber fun m ↦ idx (φ m)
  have hi₀ : u₀ i₀ ≠ 0 := fun h0 ↦ by
    have ht : Tendsto (fun m ↦ u (φ m) i₀) atTop (nhds 0) := h0 ▸ tendsto_pi_nhds.mp hφ_tend i₀
    rw [Metric.tendsto_atTop] at ht; obtain ⟨N, hN⟩ := ht 1 zero_lt_one
    obtain ⟨m, hm_eq, hm_gt⟩ := (Set.infinite_coe_iff.mp hi₀_inf).exists_gt N
    have h := hN m (le_of_lt hm_gt)
    have h1 : u (φ m) i₀ = 1 := by
      dsimp only [u]; rw [← show idx (φ m) = i₀ from hm_eq]; exact div_self (hidx_ne (φ m))
    rw [h1, Real.dist_eq, sub_zero, abs_one] at h; exact lt_irrefl 1 h
  refine ⟨⟨⟨fun x ↦ dotProduct u₀ x, fun x y ↦ dotProduct_add u₀ x y⟩,
      fun c x ↦ dotProduct_smul c u₀ x⟩, fun x hfx ↦ ?_⟩
  let xk : ℕ → Fin n → ℝ := fun k ↦ x - (dotProduct (u (φ k)) x / u (φ k) i₀) • Pi.single i₀ 1
  have h_ui₀_tend := tendsto_pi_nhds.mp hφ_tend i₀
  have h_dot_tend : Tendsto (fun k ↦ dotProduct (u (φ k)) x) atTop (nhds (dotProduct u₀ x)) :=
    tendsto_finset_sum_seq Finset.univ _ _ fun i _ ↦ (tendsto_pi_nhds.mp hφ_tend i).mul_const _
  have h_coeff_tend : Tendsto (fun k ↦ dotProduct (u (φ k)) x / u (φ k) i₀) atTop (nhds 0) := by
    rw [show (0 : ℝ) = dotProduct u₀ x / u₀ i₀ by rw [show dotProduct u₀ x = 0 from hfx, zero_div]]
    exact h_dot_tend.div h_ui₀_tend hi₀
  have hxk_tend : ∀ i, Tendsto (fun k ↦ xk k i) atTop (nhds (x i)) := fun i ↦ by
    simp only [xk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simpa using tendsto_const_nhds.sub (h_coeff_tend.mul_const _)
  have h_quad_tend : Tendsto (fun k ↦ dotProduct (xk k) (Mseq (φ k) *ᵥ xk k)) atTop
      (nhds (dotProduct x (M *ᵥ x))) :=
    tendsto_finset_sum_seq Finset.univ _ _ fun i _ ↦ (hxk_tend i).mul
      (tendsto_finset_sum_seq Finset.univ _ _ fun j _ ↦
        ((htend i j).comp hφ_mono.tendsto_atTop).mul (hxk_tend j))
  refine le_of_tendsto h_quad_tend ((h_ui₀_tend.eventually (isOpen_ne.mem_nhds hi₀)).mono
    fun k hk_ne ↦ hu_orth (φ k) (xk k) ?_)
  simp only [xk, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    show dotProduct (u (φ k)) (Pi.single i₀ (1 : ℝ)) = u (φ k) i₀ by
      simp [dotProduct, Pi.single_apply, eq_comm]]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (show u (φ k) i₀ ≠ 0 from hk_ne)).symm

private def fwPivot {n : ℕ} (ε : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (p : Fin n) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦ max (W a b) (ε * W a p * W p b)

private lemma fwPivot_step_left {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsTriangularZeroMatrix W) {ε : ℝ} (hε : 0 ≤ ε) (p a b c e : Fin n)
    (h1 : W a b ≤ ε * W a p * W p b) :
    fwPivot ε W p a b * fwPivot ε W p c e ≤
      max (fwPivot ε W p a c * fwPivot ε W p b e) (fwPivot ε W p a e * fwPivot ε W p b c) := by
  let W' := fwPivot ε W p; have hW0 := hW.2.1
  have hge : ∀ x y, W x y ≤ W' x y := fun _ _ ↦ le_max_left _ _
  have hpiv : ∀ x y, ε * W x p * W p y ≤ W' x y := fun _ _ ↦ le_max_right _ _
  have hW'0 : ∀ x y, 0 ≤ W' x y := fun x y ↦ le_trans (hW0 x y) (hge x y)
  change W' a b * W' c e ≤ max (W' a c * W' b e) (W' a e * W' b c)
  rw [show W' a b = ε * W a p * W p b from max_eq_right h1]
  rcases le_total (W c e) (ε * W c p * W p e) with h2 | h2
  · rw [show W' c e = ε * W c p * W p e from max_eq_right h2]; apply le_max_of_le_left
    have hm := mul_le_mul (hpiv a c) (hpiv b e)
      (mul_nonneg (mul_nonneg hε (hW0 b p)) (hW0 p e)) (hW'0 a c)
    rw [hW.1.apply p b, hW.1.apply c p] at hm
    linarith [show (ε * W a p * W p b) * (ε * W c p * W p e) =
      (ε * W a p * W c p) * (ε * W p b * W p e) by ring]
  · rw [show W' c e = W c e from max_eq_left h2]
    rcases le_max_iff.mp (hW.2.2 p b c e).1 with hl | hr
    · apply le_max_of_le_left
      have hm := mul_le_mul_of_nonneg_left hl (mul_nonneg hε (hW0 a p))
      have hm2 := mul_le_mul (hpiv a c) (hge b e) (hW0 b e) (hW'0 a c)
      linarith [show ε * W a p * (W p b * W c e) = (ε * W a p * W p b) * W c e by ring,
        show ε * W a p * (W p c * W b e) = (ε * W a p * W p c) * W b e by ring]
    · apply le_max_of_le_right
      have hm := mul_le_mul_of_nonneg_left hr (mul_nonneg hε (hW0 a p))
      have hm2 := mul_le_mul (hpiv a e) (hge b c) (hW0 b c) (hW'0 a e)
      linarith [show ε * W a p * (W p b * W c e) = (ε * W a p * W p b) * W c e by ring,
        show ε * W a p * (W p e * W b c) = (ε * W a p * W p e) * W b c by ring]

private lemma fwPivot_triZero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsTriangularZeroMatrix W) {ε : ℝ} (hε : 0 ≤ ε) (p : Fin n) :
    IsTriangularZeroMatrix (fwPivot ε W p) := by
  let W' := fwPivot ε W p; have hW0 := hW.2.1
  have hge : ∀ x y, W x y ≤ W' x y := fun _ _ ↦ le_max_left _ _
  have hW'0 : ∀ x y, 0 ≤ W' x y := fun x y ↦ le_trans (hW0 x y) (hge x y)
  have hsym : ∀ a b, W' a b = W' b a := fun a b ↦ by
    simp only [W', fwPivot, Matrix.of_apply, hW.1.apply b a, hW.1.apply p a, hW.1.apply b p]
    congr 1; ring
  have hstep : ∀ a b c e, W' a b * W' c e ≤ max (W' a c * W' b e) (W' a e * W' b c) := by
    intro a b c e
    rcases le_total (W a b) (ε * W a p * W p b) with h1 | h1
    · exact fwPivot_step_left hW hε p a b c e h1
    rcases le_total (W c e) (ε * W c p * W p e) with h2 | h2
    · have h := fwPivot_step_left hW hε p c e a b h2
      change W' c e * W' a b ≤ max (W' c a * W' e b) (W' c b * W' e a) at h
      rwa [mul_comm (W' c e) (W' a b), hsym c a, hsym e b, hsym c b, hsym e a,
        mul_comm (W' b c) (W' a e)] at h
    rw [show W' a b = W a b from max_eq_left h1, show W' c e = W c e from max_eq_left h2]
    rcases le_max_iff.mp (hW.2.2 a b c e).1 with hl | hr
    · exact le_max_of_le_left (le_trans hl (mul_le_mul (hge a c) (hge b e) (hW0 b e) (hW'0 a c)))
    · exact le_max_of_le_right (le_trans hr (mul_le_mul (hge a e) (hge b c) (hW0 b c) (hW'0 a e)))
  refine ⟨by ext a b; exact hsym b a, hW'0, fun a b c e ↦ ⟨hstep a b c e, ?_, ?_⟩⟩
  · simpa only [hsym c b] using hstep a c b e
  · simpa only [hsym e c, hsym e b] using hstep a e b c

private def fwAll {n : ℕ} (ε : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (L : List (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := L.foldr (fun p W ↦ fwPivot ε W p) M

private lemma fwAll_props {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsTriangularZeroMatrix M)
    {B : ℝ} (hB_ge : ∀ a b, M a b ≤ B) {ε : ℝ} (hε : 0 ≤ ε) (hεB : ε * B ≤ 1) :
    ∀ L : List (Fin n), IsTriangularZeroMatrix (fwAll ε M L) ∧
      (∀ a b, M a b ≤ fwAll ε M L a b) ∧ (∀ a b, fwAll ε M L a b ≤ B) ∧
      (∀ a b, fwAll ε M L a b ≤ M a b + ε * B ^ 2) ∧
      (∀ p ∈ L, ∀ a b, ε * M a p * M p b ≤ fwAll ε M L a b)
  | [] => ⟨hM, fun _ _ ↦ le_rfl, hB_ge,
      fun _ _ ↦ le_add_of_nonneg_right (mul_nonneg hε (sq_nonneg B)), fun _ h ↦ nomatch h⟩
  | p :: L => by
      obtain ⟨hW, hge, hWB, hWadd, hpiv⟩ := fwAll_props hM hB_ge hε hεB L
      have hB0 : 0 ≤ B := le_trans (hM.2.1 p p) (hB_ge p p)
      have hprod : ∀ a b, ε * fwAll ε M L a p * fwAll ε M L p b ≤ ε * B ^ 2 := fun a b ↦ by
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hWB a p) hε) (hWB p b)
          (hW.2.1 p b) (mul_nonneg hε hB0)
        linarith [show ε * B * B = ε * B ^ 2 by ring]
      refine ⟨fwPivot_triZero hW hε p, fun a b ↦ le_trans (hge a b) (le_max_left _ _),
        fun a b ↦ ?_, fun a b ↦ ?_, fun q hq a b ↦ ?_⟩
      · change max (fwAll ε M L a b) (ε * fwAll ε M L a p * fwAll ε M L p b) ≤ B
        exact max_le (hWB a b) (by linarith [hprod a b, mul_le_mul_of_nonneg_right hεB hB0,
          show ε * B ^ 2 = (ε * B) * B by ring])
      · change max (fwAll ε M L a b) (ε * fwAll ε M L a p * fwAll ε M L p b) ≤ M a b + ε * B ^ 2
        exact max_le (hWadd a b) (by linarith [hprod a b, hM.2.1 a b])
      · rcases List.mem_cons.mp hq with rfl | hq'
        · exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (hge a q) hε) (hge q b)
            (hM.2.1 q b) (mul_nonneg hε (hW.2.1 a q))) (le_max_right _ _)
        · exact le_trans (hpiv q hq' a b) (le_max_left _ _)

/-- Every matrix in `Δ_n(𝕋_0)` is Lorentzian (`Δ_n(𝕋_0) ⊆ 𝕃_n`). -/
theorem isLorentzian_of_isTriangularZeroMatrix :
    ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}, IsTriangularZeroMatrix M → IsLorentzian M
  | 0, M, _ => by rw [Subsingleton.elim M 0]; exact IsLorentzian.zero 0
  | m + 1, M, ⟨hSymm, hNonneg, h4⟩ => by
      by_cases hrow0 : ∃ i₀ : Fin (m + 1), ∀ j : Fin (m + 1), M i₀ j = 0
      · obtain ⟨i₀, hi₀⟩ := hrow0; let ι := i₀.succAbove; let M_sub := M.submatrix ι ι
        have hM_sub : IsTriangularZeroMatrix M_sub :=
          ⟨hSymm.submatrix ι, fun a b ↦ hNonneg (ι a) (ι b),
            fun a b c d ↦ h4 (ι a) (ι b) (ι c) (ι d)⟩
        rw [isLorentzian_iff_exists_linearMap_nonpos hSymm hNonneg]
        obtain ⟨f, hf⟩ := (isLorentzian_iff_exists_linearMap_nonpos hM_sub.1 hM_sub.2.1).mp
          (isLorentzian_of_isTriangularZeroMatrix hM_sub)
        let restr : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
          ⟨⟨fun x a ↦ x (ι a), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
        refine ⟨f.comp restr, fun x hfx ↦ ?_⟩
        rw [show dotProduct x (M *ᵥ x) = dotProduct (restr x) (M_sub *ᵥ restr x) by
          simp only [dotProduct, Matrix.mulVec, M_sub, submatrix_apply, restr, LinearMap.coe_mk,
            AddHom.coe_mk]
          rw [Fin.sum_univ_succAbove (fun j : Fin (m + 1) ↦ x j * ∑ l, M j l * x l) i₀,
            show x i₀ * ∑ l : Fin (m + 1), M i₀ l * x l = 0 by simp [hi₀], zero_add]
          refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 1
          rw [Fin.sum_univ_succAbove (fun l : Fin (m + 1) ↦ M (ι a) l * x l) i₀,
            hSymm.apply i₀ (ι a), hi₀ (ι a), zero_mul, zero_add]]
        exact hf (restr x) hfx
      · push Not at hrow0
        have hex_pos : ∀ i : Fin (m + 1), ∃ j : Fin (m + 1), 0 < M i j := fun i ↦ by
          obtain ⟨j, hj⟩ := hrow0 i; exact ⟨j, lt_of_le_of_ne (hNonneg i j) (Ne.symm hj)⟩
        let B := 1 + Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩
          fun p : Fin (m + 1) × Fin (m + 1) ↦ M p.1 p.2
        have hB_ge : ∀ a b, M a b ≤ B := fun a b ↦ le_add_of_nonneg_of_le zero_le_one
          (Finset.le_sup' (fun p : Fin (m + 1) × Fin (m + 1) ↦ M p.1 p.2) (Finset.mem_univ (a, b)))
        have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
          (le_trans (hNonneg 0 0) (Finset.le_sup'
            (fun p : Fin (m + 1) × Fin (m + 1) ↦ M p.1 p.2) (Finset.mem_univ ((0, 0) : _)))))
        let εseq : ℕ → ℝ := fun k ↦ min B⁻¹ ((k + 1 : ℝ)⁻¹)
        have hε_pos : ∀ k, 0 < εseq k := fun k ↦ lt_min (inv_pos.mpr hB_pos) (by positivity)
        have hεB_le : ∀ k, εseq k * B ≤ 1 := fun k ↦
          le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hB_pos))
            (by rw [inv_mul_cancel₀ (ne_of_gt hB_pos)])
        let L0 := List.finRange (m + 1)
        let Mseq : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun k ↦ fwAll (εseq k) M L0
        have hprops := fun k ↦
          fwAll_props ⟨hSymm, hNonneg, h4⟩ hB_ge (le_of_lt (hε_pos k)) (hεB_le k) L0
        refine @isLorentzian_of_tendsto (m + 1) Mseq M (fun k ↦ ?_) (fun a b ↦ ?_)
        · obtain ⟨hW, hge, _, _, hpiv⟩ := hprops k
          refine isLorentzian_of_mem_posTriangularZero ?_; rw [mem_posTriangularSet_zero]
          refine ⟨hW, fun a b ↦ ?_⟩
          obtain ⟨j, hj⟩ := hex_pos a; obtain ⟨l, hl⟩ := hex_pos b
          rcases le_max_iff.mp (h4 a j b l).1 with h1 | h2
          · exact lt_of_lt_of_le (pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos hj hl) h1)
              (hNonneg j l)) (hge a b)
          · have hal : 0 < M a l :=
              pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos hj hl) h2) (hNonneg j b)
            exact lt_of_lt_of_le (mul_pos (mul_pos (hε_pos k) hal) (hSymm.apply b l ▸ hl))
              (hpiv l (List.mem_finRange l) a b)
        · have ht_zero : Tendsto (fun k : ℕ ↦ M a b + (k + 1 : ℝ)⁻¹ * B ^ 2)
              atTop (nhds (M a b)) := by
            simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const (B ^ 2))
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_zero
            (fun k ↦ (hprops k).2.1 a b) fun k ↦ ?_
          have h2 : εseq k * B ^ 2 ≤ (k + 1 : ℝ)⁻¹ * B ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg B)
          linarith [(hprops k).2.2.2.1 a b]

private lemma det_four_symm_zeroDiag {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hSymm : A.IsSymm) (hDiag : ∀ r : Fin 4, A r r = 0) :
    A.det = (A 0 1 * A 2 3) ^ 2 + (A 0 2 * A 1 3) ^ 2 + (A 0 3 * A 1 2) ^ 2 -
      2 * (A 0 1 * A 2 3) * (A 0 2 * A 1 3) -
      2 * (A 0 1 * A 2 3) * (A 0 3 * A 1 2) -
      2 * (A 0 2 * A 1 3) * (A 0 3 * A 1 2) := by
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have hc2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
  have hv1 : (1 : Fin 4).val = 1 := rfl
  have hv2 : (2 : Fin 4).val = 2 := rfl
  have hv3 : (3 : Fin 4).val = 3 := rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.isValue,
    Fin.castSucc_zero, Fin.castSucc_one, hc2, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2,
    Fin.reduceLT, ↓reduceIte, Nat.reduceAdd, Fin.val_zero, hv1, hv2, hv3,
    hDiag 0, hDiag 1, hDiag 2, hDiag 3,
    hSymm.apply 0 1, hSymm.apply 0 2, hSymm.apply 0 3,
    hSymm.apply 1 2, hSymm.apply 1 3, hSymm.apply 2 3]
  ring

private lemma sqrt_triangle_of_heron_nonpos {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hdet : a ^ 4 + b ^ 4 + c ^ 4 - 2 * a ^ 2 * b ^ 2 - 2 * a ^ 2 * c ^ 2 - 2 * b ^ 2 * c ^ 2 ≤ 0) :
    a ≤ b + c := by
  have hfac : (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) =
      -(a ^ 4 + b ^ 4 + c ^ 4 - 2 * a ^ 2 * b ^ 2 - 2 * a ^ 2 * c ^ 2 - 2 * b ^ 2 * c ^ 2) := by
    ring
  by_contra hgt; push Not at hgt
  have h12 : (a + b + c) * (-a + b + c) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have h34 : 0 < (a - b + c) * (a + b - c) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- Every Lorentzian matrix belongs to `Δ_n(𝕋_2)` (`𝕃_n ⊆ Δ_n(𝕋_2)`). -/
theorem isTriangularMatrix_two_of_isLorentzian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsLorentzian M) : IsTriangularMatrix 2 M := by
  refine ⟨hM.isSymm, hM.nonneg, fun i j k l ↦ ?_⟩
  have hSymm := hM.isSymm; have hNonneg := hM.nonneg
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hdiag_case : ∀ p q r : Fin n,
      Real.sqrt (M p p * M q r) ≤ 2 * Real.sqrt (M p q * M p r) := fun p q r ↦ by
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun u v : Fin 3 ↦
      if u = v ∧ u ∈ ({0, 1} : Finset (Fin 3)) then 0 else M (![q, r, p] u) (![q, r, p] v)
    have hB_det : 0 ≤ B.det :=
      ((hM.submatrix ![q, r, p]).zeroDiagOn {0, 1}).three_by_three_det_nonneg
    have h00 : B 0 0 = 0 := rfl
    have h11 : B 1 1 = 0 := rfl
    have h22 : B 2 2 = M p p := rfl
    have h01 : B 0 1 = M q r := rfl
    have h10 : B 1 0 = M q r := hSymm.apply q r
    have h02 : B 0 2 = M p q := hSymm.apply p q
    have h20 : B 2 0 = M p q := rfl
    have h12 : B 1 2 = M p r := hSymm.apply p r
    have h21 : B 2 1 = M p r := rfl
    have hB_det_eq : B.det = M q r * (2 * M p q * M p r - M q r * M p p) := by
      rw [Matrix.det_fin_three, h00, h11, h22, h01, h10, h02, h20, h12, h21]; ring
    rw [hB_det_eq] at hB_det
    have hle4 : M p p * M q r ≤ 4 * (M p q * M p r) := by
      by_cases hqr0 : M q r = 0
      · simp only [hqr0, mul_zero]; have := hNonneg p q; have := hNonneg p r; positivity
      have hqr_pos := lt_of_le_of_ne (hNonneg q r) (Ne.symm hqr0)
      have hdiff : 0 ≤ 2 * M p q * M p r - M q r * M p p := by nlinarith
      have := hNonneg p q; have := hNonneg p r; nlinarith
    calc Real.sqrt (M p p * M q r) ≤ Real.sqrt (4 * (M p q * M p r)) := Real.sqrt_le_sqrt hle4
      _ = 2 * Real.sqrt (M p q * M p r) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
  by_cases hik : i = k
  · subst i; rw [hSymm.apply k j, mul_comm (M k l) (M k j)]
    linarith [Real.sqrt_nonneg (M k k * M j l)]
  by_cases hjl : j = l
  · subst j; rw [hSymm.apply l k]; linarith [Real.sqrt_nonneg (M i k * M l l)]
  by_cases hil : i = l
  · subst i; rw [hSymm.apply l k, hSymm.apply l j, mul_comm (M l j) (M l k)]
    linarith [Real.sqrt_nonneg (M l l * M j k)]
  by_cases hjk : j = k; · subst j; linarith [Real.sqrt_nonneg (M i l * M k k)]
  by_cases hij : i = j; · subst i; rw [mul_comm (M j l) (M j k)]; linarith [hdiag_case j k l]
  by_cases hkl : k = l
  · subst k; rw [hSymm.apply l i, hSymm.apply l j, mul_comm (M i j) (M l l)]
    linarith [hdiag_case l i j]
  let A₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r s : Fin 4 ↦
    if r = s then 0 else M.submatrix ![i, j, k, l] ![i, j, k, l] r s
  have hALor : IsLorentzian A₀ := (hM.submatrix ![i, j, k, l]).zeroDiag
  have hA_det : A₀.det ≤ 0 := hALor.four_by_four_det_nonpos
  rw [det_four_symm_zeroDiag hALor.isSymm (fun r ↦ by simp [A₀])] at hA_det
  have h01 : A₀ 0 1 = M i j := rfl
  have h23 : A₀ 2 3 = M k l := rfl
  have h02 : A₀ 0 2 = M i k := rfl
  have h13 : A₀ 1 3 = M j l := rfl
  have h03 : A₀ 0 3 = M i l := rfl
  have h12 : A₀ 1 2 = M j k := rfl
  rw [h01, h23, h02, h13, h03, h12] at hA_det
  let a := Real.sqrt (M i j * M k l)
  let b := Real.sqrt (M i k * M j l)
  let c := Real.sqrt (M i l * M j k)
  have ha2 : M i j * M k l = a ^ 2 := (Real.sq_sqrt (mul_nonneg (hNonneg i j) (hNonneg k l))).symm
  have hb2 : M i k * M j l = b ^ 2 := (Real.sq_sqrt (mul_nonneg (hNonneg i k) (hNonneg j l))).symm
  have hc2 : M i l * M j k = c ^ 2 := (Real.sq_sqrt (mul_nonneg (hNonneg i l) (hNonneg j k))).symm
  rw [ha2, hb2, hc2] at hA_det
  exact sqrt_triangle_of_heron_nonpos (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by linarith)

/-- Positive-entry inclusion `Δ_n^+(𝕋_0) ⊆ 𝕃_n^+`. -/
theorem posTriangularZero_subset_posLorentzian (n : ℕ) :
    posTriangularSet n 0 ⊆ posLorentzianSet n :=
  fun _ hM ↦ ⟨isLorentzian_of_mem_posTriangularZero hM, (mem_posTriangularSet_zero.mp hM).2⟩

/-- Positive-entry inclusion `𝕃_n^+ ⊆ Δ_n^+(𝕋_2)`. -/
theorem posLorentzian_subset_posTriangularTwo (n : ℕ) :
    posLorentzianSet n ⊆ posTriangularSet n 2 := fun _ hM ↦ by
  rw [mem_posTriangularSet_of_ne (by norm_num)]
  exact ⟨isTriangularMatrix_two_of_isLorentzian hM.1, hM.2⟩

/-- For every `0 ≤ p`, `Δ_n^+(𝕋_0) ⊆ Δ_n^+(𝕋_p)`. -/
theorem posTriangularZero_subset_posTriangular (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    posTriangularSet n 0 ⊆ posTriangularSet n p := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos; · exact Set.Subset.rfl
  intro M hM
  rw [mem_posTriangularSet_zero] at hM; rw [mem_posTriangularSet_of_ne (ne_of_gt hp_pos)]
  obtain ⟨⟨hSymm, hNonneg, h4⟩, hPos⟩ := hM
  refine ⟨⟨hSymm, hNonneg, fun i j k l ↦ ?_⟩, hPos⟩
  have hp_inv : 0 ≤ p⁻¹ := inv_nonneg.mpr (le_of_lt hp_pos)
  have hnn_ij : 0 ≤ M i j * M k l := mul_nonneg (hNonneg i j) (hNonneg k l)
  rcases le_max_iff.mp (h4 i j k l).1 with hl | hr
  · exact le_trans (Real.rpow_le_rpow hnn_ij hl hp_inv)
      (le_add_of_nonneg_right (Real.rpow_nonneg (mul_nonneg (hNonneg i l) (hNonneg j k)) _))
  · exact le_trans (Real.rpow_le_rpow hnn_ij hr hp_inv)
      (le_add_of_nonneg_left (Real.rpow_nonneg (mul_nonneg (hNonneg i k) (hNonneg j l)) _))

/-! ### Phylogenetic Tree Metrics and Equivalence with `0`-Hyperbolic Metrics -/

/-- A function `d : Fin n → Fin n → ℝ` is a *phylogenetic tree metric* on `n` leaves if there
exists a finite tree `T` with leaf embedding `ι : Fin n ↪ V` (every labeled vertex has degree at
most `1`, no vertex has degree `2`, and for `n > 0` every unlabeled vertex has degree at least `3`)
and nonnegative edge weights `w : Sym2 V → ℝ` such that `d i j` equals the sum of `w` along the
unique path in `T` between `ι i` and `ι j`. -/
def PhylogeneticTreeMetric (n : ℕ) (d : Fin n → Fin n → ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : SimpleGraph V)
    (_ : DecidableRel T.Adj), T.IsTree ∧
    ∃ (ι : Fin n ↪ V) (w : Sym2 V → ℝ),
      (∀ e, 0 ≤ w e) ∧ (∀ i : Fin n, T.degree (ι i) ≤ 1) ∧
      (∀ v : V, v ∉ Set.range ι → T.degree v ≠ 2 ∧ (0 < n → 3 ≤ T.degree v)) ∧
      ∀ (i j : Fin n) (p : T.Walk (ι i) (ι j)), p.IsPath → d i j = (p.edges.map w).sum

private def attachTwoLeaves {V : Type} (T : SimpleGraph V) (x₀ : V) :
    SimpleGraph (V ⊕ Fin 2) where
  Adj a b := match a, b with
    | Sum.inl u, Sum.inl v => T.Adj u v | Sum.inl u, Sum.inr _ => u = x₀
    | Sum.inr _, Sum.inl v => v = x₀ | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun a b ↦ by cases a <;> cases b <;> first | exact id | exact fun h ↦ T.symm.symm _ _ h⟩
  loopless := ⟨fun a ↦ by cases a <;> first | exact T.loopless.irrefl _ | exact id⟩

private lemma attachTwoLeaves_isTree {V : Type} {T : SimpleGraph V} (hT : T.IsTree) (x₀ : V) :
    (attachTwoLeaves T x₀).IsTree := by
  classical
  let G := attachTwoLeaves T x₀
  let emb : T ↪g G := { toFun := Sum.inl, inj' := Sum.inl_injective, map_rel_iff' := Iff.rfl }
  refine ⟨⟨fun a b ↦ ?_⟩, fun u c hc ↦ ?_⟩
  · have h_to_x₀ : ∀ z : V ⊕ Fin 2, G.Reachable z (Sum.inl x₀) := fun z ↦ by
      rcases z with u | k
      · exact (hT.connected u x₀).map emb.toHom
      · exact Adj.reachable (show G.Adj (Sum.inr k) (Sum.inl x₀) from rfl)
    exact (h_to_x₀ a).trans (h_to_x₀ b).symm
  · have h_adj_inr : ∀ (k : Fin 2) (z : V ⊕ Fin 2), G.Adj (Sum.inr k) z → z = Sum.inl x₀ :=
      fun k z hadj ↦ by
        cases z with
        | inl w => exact congrArg Sum.inl (show w = x₀ from hadj)
        | inr _ => nomatch hadj
    have hno_inr : ∀ k : Fin 2, Sum.inr k ∉ c.support := fun k hk ↦ by
      have hlen3 := (hc.rotate hk).three_le_length; have hc' := hc.rotate hk
      generalize hc'_eq : c.rotate (Sum.inr k) hk = c₀ at hlen3 hc'
      cases c₀ with
      | nil => rw [Walk.length_nil] at hlen3; omega
      | cons hadj rest =>
        have hne : ¬(Walk.cons hadj rest).Nil := Walk.not_nil_cons
        exact hc'.snd_ne_penultimate ((h_adj_inr k _ ((Walk.cons hadj rest).adj_snd hne)).trans
          (h_adj_inr k _ (G.symm.symm _ _ ((Walk.cons hadj rest).adj_penultimate hne))).symm)
    have hlift : ∀ {x y : V ⊕ Fin 2} (w : G.Walk x y), (∀ k : Fin 2, Sum.inr k ∉ w.support) →
        ∀ (a b : V) (hx : Sum.inl a = x) (hy : Sum.inl b = y),
          ∃ w₀ : T.Walk a b, (w₀.map emb.toHom).copy hx hy = w := by
      intro x y w; induction w with
      | nil =>
        intro _ a b hx hy; obtain rfl : a = b := Sum.inl.inj (hx.trans hy.symm)
        cases hx; exact ⟨.nil, rfl⟩
      | @cons x y z hadj rest ih =>
        intro hw a b hx hy; obtain rfl : x = Sum.inl a := hx.symm
        obtain rfl : z = Sum.inl b := hy.symm
        rcases y with y₀ | k
        · obtain ⟨w₀, hw₀⟩ := ih (fun k hk ↦ hw k (List.mem_cons_of_mem _ hk)) y₀ b rfl rfl
          simp only [Walk.copy_rfl_rfl] at hw₀
          refine ⟨.cons (show T.Adj a y₀ from hadj) w₀, ?_⟩
          rw [Walk.copy_rfl_rfl, Walk.map_cons, hw₀]
        · exact False.elim (hw k (List.mem_cons_of_mem _ (Walk.start_mem_support _)))
    rcases u with u₀ | k
    · obtain ⟨c₀, hc₀⟩ := hlift c hno_inr u₀ u₀ rfl rfl
      simp only [Walk.copy_rfl_rfl] at hc₀; rw [← hc₀] at hc
      exact hT.isAcyclic c₀ (Walk.IsCycle.of_map hc)
    · exact hno_inr k (Walk.start_mem_support c)

private lemma attachTwoLeaves_degree_inr {V : Type} [Fintype V]
    (T : SimpleGraph V) (x₀ : V) (k : Fin 2) [DecidableRel (attachTwoLeaves T x₀).Adj] :
    (attachTwoLeaves T x₀).degree (Sum.inr k) = 1 := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  refine Fintype.card_eq_one_iff.mpr ⟨⟨Sum.inl x₀, rfl⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  cases z with
  | inl w => have hw : w = x₀ := hz; subst hw; rfl
  | inr _ => exact False.elim hz

private lemma attachTwoLeaves_degree_inl {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (x₀ : V) (v : V)
    [DecidableRel (attachTwoLeaves T x₀).Adj] :
    (attachTwoLeaves T x₀).degree (Sum.inl v) = T.degree v + if v = x₀ then 2 else 0 := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  let e : (attachTwoLeaves T x₀).neighborSet (Sum.inl v) ≃
      T.neighborSet v ⊕ { _k : Fin 2 // v = x₀ } :=
    { toFun := fun ⟨z, hz⟩ ↦ match z with
        | Sum.inl w => Sum.inl ⟨w, hz⟩ | Sum.inr k => Sum.inr ⟨k, hz⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨w, hw⟩ => ⟨Sum.inl w, hw⟩ | Sum.inr ⟨k, hk⟩ => ⟨Sum.inr k, hk⟩
      left_inv := fun ⟨z, _⟩ ↦ by cases z <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum]; congr 1; by_cases hv : v = x₀ <;> simp [hv]

private noncomputable def commonPrefixWeight {V : Type} {T : SimpleGraph V} (w : Sym2 V → ℝ) :
    ∀ {a b c : V}, T.Walk a b → T.Walk a c → ℝ
  | _, _, _, .nil, _ | _, _, _, _, .nil => 0
  | _, _, _, Walk.cons (u := a) (v := x₁) _ r₁, Walk.cons (v := x₂) _ r₂ => by
      classical exact if h : x₁ = x₂ then w s(a, x₁) + commonPrefixWeight w r₁ (h ▸ r₂) else 0

private lemma commonPrefixWeight_nonneg {V : Type} {T : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e, 0 ≤ w e) :
    ∀ {a b c : V} (p : T.Walk a b) (q : T.Walk a c), 0 ≤ commonPrefixWeight w p q
  | _, _, _, .nil, _ | _, _, _, .cons _ _, .nil => le_rfl
  | _, _, _, Walk.cons _ r₁, Walk.cons _ r₂ => by
      classical dsimp only [commonPrefixWeight]; split_ifs with h
      · exact add_nonneg (hw _) (commonPrefixWeight_nonneg hw r₁ (h ▸ r₂))
      · exact le_rfl

private lemma commonPrefixWeight_ultrametric {V : Type} {T : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e, 0 ≤ w e) :
    ∀ {a b c e : V} (p₁ : T.Walk a b) (p₂ : T.Walk a c) (p₃ : T.Walk a e),
      min (commonPrefixWeight w p₁ p₂) (commonPrefixWeight w p₂ p₃) ≤ commonPrefixWeight w p₁ p₃
  | _, _, _, _, .nil, _, p₃ => le_trans (min_le_left _ _) (commonPrefixWeight_nonneg hw .nil p₃)
  | _, _, _, _, .cons _ _, .nil, p₃ =>
      le_trans (min_le_left _ _) (commonPrefixWeight_nonneg hw _ p₃)
  | _, _, _, _, .cons _ _, .cons _ _, .nil =>
      le_trans (min_le_right _ _) (commonPrefixWeight_nonneg hw _ .nil)
  | _, _, _, _, Walk.cons (v := x₁) h₁ r₁, Walk.cons (v := x₂) _ r₂, Walk.cons (v := x₃) h₃ r₃ => by
      classical dsimp only [commonPrefixWeight]
      by_cases h12 : x₁ = x₂
      · by_cases h23 : x₂ = x₃
        · subst h12; subst h23; simp only [↓reduceDIte]
          exact le_trans (min_add_add_left _ _ _).le
            (add_le_add_right (commonPrefixWeight_ultrametric hw r₁ r₂ r₃) _)
        · simp only [h12, h23, ↓reduceDIte]; exact min_le_right _ (0 : ℝ)
      · simp only [h12, ↓reduceDIte]
        exact le_trans (min_le_left (0 : ℝ) _)
          (commonPrefixWeight_nonneg hw (Walk.cons h₁ r₁) (Walk.cons h₃ r₃))

private lemma tree_walk_weight_formula {V : Type} {T : SimpleGraph V} (hT : T.IsTree)
    (w : Sym2 V → ℝ) :
    ∀ {a b c : V} (p : T.Walk a b) (q : T.Walk a c) (r : T.Walk b c),
      p.IsPath → q.IsPath → r.IsPath →
      (r.edges.map w).sum + 2 * commonPrefixWeight w p q = (p.edges.map w).sum + (q.edges.map w).sum
  | a, _, c, .nil, q, r, _, hq, hr => by
      have heq : r = q :=
        hT.isAcyclic.subsingleton_path a c |>.elim ⟨r, hr⟩ ⟨q, hq⟩ |> congrArg Subtype.val
      subst heq; simp [commonPrefixWeight]
  | a, b, _, Walk.cons h1 r1, .nil, r, hp, _, hr => by
      have heq : r = (Walk.cons h1 r1).reverse :=
        hT.isAcyclic.subsingleton_path b a |>.elim ⟨r, hr⟩ ⟨_, hp.reverse⟩ |> congrArg Subtype.val
      subst heq
      simp only [commonPrefixWeight, mul_zero, add_zero, Walk.edges_reverse, List.map_reverse,
        List.sum_reverse, Walk.edges_cons, List.map_cons, List.sum_cons,
        Walk.edges_nil, List.map_nil, List.sum_nil]
  | a, b, c, Walk.cons (v := x₁) h1 r1, Walk.cons (v := x₂) h2 r2, r, hp, hq, hr => by
      classical dsimp only [commonPrefixWeight]
      by_cases h12 : x₁ = x₂
      · subst h12; simp only [↓reduceDIte, Walk.edges_cons, List.map_cons, List.sum_cons]
        have ih := tree_walk_weight_formula hT w r1 r2 r hp.of_cons hq.of_cons hr; linarith
      · simp only [h12, ↓reduceDIte, mul_zero, add_zero]
        have hcat_path : ((Walk.cons h1 r1).reverse.append (Walk.cons h2 r2)).IsPath := by
          rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons,
            List.nodup_append]
          refine ⟨hp.reverse.support_nodup, hq.of_cons.support_nodup, fun z₁ hz1 z₂ hz2 heq ↦ ?_⟩
          rw [Walk.support_reverse, Walk.support_cons, List.reverse_cons,
            List.mem_append, List.mem_singleton, ← Walk.support_reverse] at hz1
          rcases hz1 with hz1' | rfl
          · rw [Walk.support_reverse, List.mem_reverse] at hz1'
            obtain ⟨p₁, p₂, happ₁⟩ := Walk.mem_support_iff_exists_append.mp hz1'
            obtain ⟨q₁, q₂, happ₂⟩ := Walk.mem_support_iff_exists_append.mp
              (show z₁ ∈ (Walk.cons h2 r2).support by
                rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (heq ▸ hz2))
            have hp_app : ((Walk.cons h1 p₁).append p₂).IsPath := by simpa [happ₁] using hp
            have heq_paths : Walk.cons h1 p₁ = q₁ :=
              hT.isAcyclic.subsingleton_path a z₁ |>.elim ⟨_, hp_app.of_append_left⟩
                ⟨q₁, (happ₂ ▸ hq).of_append_left⟩ |> congrArg Subtype.val
            cases q₁ with
            | nil => exact nomatch heq_paths
            | @cons _ _ _ _ _ => cases heq_paths; cases happ₂; exact h12 rfl
          · have hnod := hq.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnod; exact hnod.1 (heq ▸ hz2)
        have heq_r : r = (Walk.cons h1 r1).reverse.append (Walk.cons h2 r2) :=
          hT.isAcyclic.subsingleton_path b c |>.elim ⟨r, hr⟩ ⟨_, hcat_path⟩ |> congrArg Subtype.val
        subst heq_r
        simp only [Walk.edges_append, Walk.edges_reverse, List.map_append, List.map_reverse,
          List.sum_append, List.sum_reverse, Walk.edges_cons, List.map_cons, List.sum_cons]

/-- Every phylogenetic tree metric satisfies the `0`-hyperbolic four-point condition. -/
theorem isDeltaHyperbolic_zero_of_phylogeneticTreeMetric {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hd : PhylogeneticTreeMetric n d) : IsDeltaHyperbolic 0 d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  obtain ⟨V, _, _, T, _, hT, ι, w, hw_nonneg, _, _, hdist⟩ := hd
  let r : Fin n := ⟨0, hn⟩
  let walk : ∀ u v : V, T.Walk u v := fun u v ↦ (hT.existsUnique_path u v).choose
  have hwalk_path : ∀ u v : V, (walk u v).IsPath :=
    fun u v ↦ (hT.existsUnique_path u v).choose_spec.1
  have hd_eq : ∀ i j : Fin n, d i j = ((walk (ι i) (ι j)).edges.map w).sum :=
    fun i j ↦ hdist i j (walk (ι i) (ι j)) (hwalk_path (ι i) (ι j))
  refine isDeltaHyperbolic_zero_of_gromovProd (fun i ↦ by rw [hdist i i .nil .nil]; simp)
    (fun i j ↦ by
      rw [hdist i j (walk (ι i) (ι j)) (hwalk_path _ _),
        hdist j i (walk (ι i) (ι j)).reverse (hwalk_path _ _).reverse,
        Walk.edges_reverse, List.map_reverse, List.sum_reverse])
    r fun i j k ↦ ?_
  have hgp : ∀ a b : Fin n, gromovProd d r a b =
      commonPrefixWeight w (walk (ι r) (ι a)) (walk (ι r) (ι b)) := fun a b ↦ by
    simp only [gromovProd, hd_eq]
    linarith [tree_walk_weight_formula hT w (walk (ι r) (ι a)) (walk (ι r) (ι b))
      (walk (ι a) (ι b)) (hwalk_path _ _) (hwalk_path _ _) (hwalk_path _ _)]
  rw [hgp i k, hgp k j, hgp i j]
  exact commonPrefixWeight_ultrametric hw_nonneg _ _ _

/-- Every `0`-hyperbolic metric on `Fin n` is realized by a phylogenetic tree with nonnegative
edge weights. -/
theorem phylogeneticTreeMetric_of_isDeltaHyperbolic_zero :
    ∀ {n : ℕ} {d : Fin n → Fin n → ℝ}, IsDeltaHyperbolic 0 d → PhylogeneticTreeMetric n d
  | 0, _, _ => ⟨Unit, inferInstance, inferInstance, ⊥, inferInstance,
      IsTree.of_subsingleton, ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, 0, fun _ ↦ le_rfl,
      fun i ↦ Fin.elim0 i,
      fun _ _ ↦ ⟨by simp [SimpleGraph.degree], fun h0 ↦ False.elim (Nat.lt_irrefl 0 h0)⟩,
      fun i ↦ Fin.elim0 i⟩
  | 1, d, hd => ⟨Unit, inferInstance, inferInstance, ⊥, inferInstance,
      IsTree.of_subsingleton, ⟨fun _ ↦ (), fun _ _ _ ↦ Subsingleton.elim _ _⟩, 0,
      fun _ ↦ le_rfl, fun _ ↦ by simp, fun _ hv ↦ False.elim (hv ⟨0, rfl⟩), fun i j p _ ↦ by
        obtain rfl : i = j := Subsingleton.elim _ _
        cases p with | nil => simp [hd.diag] | cons h _ => exact False.elim h⟩
  | 2, d, hd => by
      let T : SimpleGraph (Fin 2) := ⊤
      have hT : T.IsTree := ⟨⟨fun a b ↦ by
          by_cases hab : a = b; · subst hab; rfl
          · exact Adj.reachable hab⟩, IsAcyclic.of_card_le_two (by simp)⟩
      refine ⟨Fin 2, inferInstance, inferInstance, T, inferInstance, hT,
        Function.Embedding.refl (Fin 2), fun _ ↦ d 0 1, fun _ ↦ hd.nonneg 0 1,
        fun i ↦ by fin_cases i <;> decide,
        fun v hv ↦ False.elim (hv ⟨v, rfl⟩), fun i j p hp ↦ ?_⟩
      cases p with
      | nil => simp [hd.diag]
      | cons h p' => cases p' with
        | nil => fin_cases i <;> fin_cases j <;> simp_all [hd.symm 0 1]
        | cons h' p'' => have hcard := hp.support_nodup.length_le_card; simp at hcard
  | m + 3, d, hd => by
      classical
      obtain ⟨u, v, huv, ℓ_u, ℓ_v, v₀, d_w, hv₀, hℓu, hℓv, hdw, hdecomp⟩ :=
        exists_cherry_leaf_peeling hd
      obtain ⟨V₀, _, _, T₀, _, hT₀, ι₀, w₀, hw₀, hleaf₀, hint₀, hdist₀⟩ :=
        phylogeneticTreeMetric_of_isDeltaHyperbolic_zero hdw
      let x₀ := ι₀ v₀; let T := attachTwoLeaves T₀ x₀
      have hT := attachTwoLeaves_isTree hT₀ x₀
      let predU := leafPred u v₀
      let ι_fn : Fin (m + 3) → V₀ ⊕ Fin 2 := fun i ↦
        if i = u then Sum.inr 0 else if i = v then Sum.inr 1 else Sum.inl (ι₀ (predU i))
      have hι_inj : Function.Injective ι_fn := fun i j hij ↦ by
        dsimp only [ι_fn] at hij
        by_cases hiu : i = u
        · subst i; simp only [↓reduceIte] at hij
          by_cases hju : j = u; · exact hju.symm
          simp only [hju, ↓reduceIte] at hij
          by_cases hjv : j = v <;> simp [hjv] at hij
        by_cases hju : j = u
        · subst j; simp only [hiu, ↓reduceIte] at hij
          by_cases hiv : i = v <;> simp [hiv] at hij
        simp only [hiu, hju, ↓reduceIte] at hij
        by_cases hiv : i = v
        · by_cases hjv : j = v; · exact hiv.trans hjv.symm
          simp [hiv, hjv] at hij
        by_cases hjv : j = v; · simp [hiv, hjv] at hij
        simp only [hiv, hjv, ↓reduceIte, Sum.inl.injEq, EmbeddingLike.apply_eq_iff_eq] at hij
        exact (succAbove_leafPred u v₀ hiu).symm.trans
          ((congrArg u.succAbove hij).trans (succAbove_leafPred u v₀ hju))
      let ι : Fin (m + 3) ↪ V₀ ⊕ Fin 2 := ⟨ι_fn, hι_inj⟩
      let w : Sym2 (V₀ ⊕ Fin 2) → ℝ := Sym2.lift ⟨fun a b ↦ match a, b with
        | Sum.inl p, Sum.inl q => w₀ s(p, q)
        | Sum.inl _, Sum.inr k => if k = 0 then ℓ_u else ℓ_v
        | Sum.inr k, Sum.inl _ => if k = 0 then ℓ_u else ℓ_v
        | Sum.inr _, Sum.inr _ => 0, fun a b ↦ by cases a <;> cases b <;> simp [Sym2.eq_swap]⟩
      have hw_nonneg : ∀ e, 0 ≤ w e := fun e ↦ by
        induction e using Sym2.ind with | _ a b =>
          cases a <;> cases b <;> simp only [w, Sym2.lift_mk] <;>
            first | exact hw₀ _ | exact le_rfl | (split_ifs <;> linarith)
      have hleaf : ∀ i : Fin (m + 3), T.degree (ι i) ≤ 1 := fun i ↦ by
        by_cases hiu : i = u
        · rw [show ι i = Sum.inr 0 by simp [ι, ι_fn, hiu], attachTwoLeaves_degree_inr]
        by_cases hiv : i = v
        · rw [show ι i = Sum.inr 1 by simp [ι, ι_fn, hiv, huv.symm], attachTwoLeaves_degree_inr]
        rw [show ι i = Sum.inl (ι₀ (predU i)) by simp [ι, ι_fn, hiu, hiv],
          attachTwoLeaves_degree_inl]
        have hne : ι₀ (predU i) ≠ x₀ := fun h ↦ leafPred_ne_v₀ hv₀ hiu hiv (ι₀.injective h)
        simp [hne, hleaf₀]
      have hint : ∀ z : V₀ ⊕ Fin 2, z ∉ Set.range ι →
          T.degree z ≠ 2 ∧ (0 < m + 3 → 3 ≤ T.degree z) := fun z hz ↦ by
        suffices hdeg3 : 3 ≤ T.degree z from ⟨by omega, fun _ ↦ hdeg3⟩
        rcases z with y | k
        · rw [attachTwoLeaves_degree_inl]
          by_cases hy : y = x₀
          · subst hy; simp only [↓reduceIte]
            obtain ⟨w_v, hw_v⟩ : ∃ w_v : V₀, w_v ≠ x₀ :=
              if h0 : ι₀ 0 = x₀ then
                ⟨ι₀ 1, fun h ↦ Fin.zero_ne_one (ι₀.injective (h0.trans h.symm))⟩
              else ⟨ι₀ 0, h0⟩
            obtain ⟨q⟩ := hT₀.connected x₀ w_v
            cases q with
            | nil => exact absurd rfl hw_v
            | cons hadj _ =>
              have hpos := Finset.card_pos.mpr ⟨_, (T₀.mem_neighborFinset x₀ _).mpr hadj⟩
              rw [← SimpleGraph.card_neighborFinset_eq_degree] at *; omega
          · simp only [hy, ↓reduceIte, add_zero]
            refine (hint₀ y fun ⟨j, hj⟩ ↦ hz ?_).2 (Nat.succ_pos _)
            have hj_ne : j ≠ v₀ := fun h ↦ hy (hj.symm.trans (congrArg ι₀ h))
            have hju := u.succAbove_ne j
            have hjv : u.succAbove j ≠ v :=
              fun h ↦ hj_ne (u.succAbove_right_injective (h.trans hv₀.symm))
            have hp : predU (u.succAbove j) = j :=
              u.succAbove_right_injective (succAbove_leafPred u v₀ hju)
            exact ⟨u.succAbove j, by simp [ι, ι_fn, hju, hjv, hp, hj]⟩
        · fin_cases k
          · exact False.elim (hz ⟨u, by simp [ι, ι_fn]⟩)
          · exact False.elim (hz ⟨v, by simp [ι, ι_fn, huv.symm]⟩)
      let emb : T₀ ↪g T := { toFun := Sum.inl, inj' := Sum.inl_injective, map_rel_iff' := Iff.rfl }
      let leafStep : ∀ i : Fin (m + 3), T.Walk (ι i) (Sum.inl (ι₀ (predU i))) := fun i ↦
        if hiu : i = u then
          (Walk.cons (show T.Adj (Sum.inr 0) (Sum.inl x₀) from rfl) .nil).copy
            (by simp [ι, ι_fn, hiu]) (by simp [x₀, predU, hiu, leafPred_self])
        else if hiv : i = v then
          (Walk.cons (show T.Adj (Sum.inr 1) (Sum.inl x₀) from rfl) .nil).copy
            (by simp [ι, ι_fn, hiv, huv.symm]) (by simp [x₀, predU, hiv, leafPred_eq_v₀ huv hv₀])
        else Walk.nil.copy (by simp [ι, ι_fn, hiu, hiv]) rfl
      have hleafStep_sum : ∀ i : Fin (m + 3),
          (if i = u then ℓ_u else if i = v then ℓ_v else 0) = ((leafStep i).edges.map w).sum :=
        fun i ↦ by dsimp only [leafStep]; split_ifs <;> simp [w]
      have hleafStep_supp : ∀ i : Fin (m + 3), (leafStep i).support =
          if i = u then [Sum.inr 0, Sum.inl (ι₀ (predU i))]
          else if i = v then [Sum.inr 1, Sum.inl (ι₀ (predU i))]
          else [Sum.inl (ι₀ (predU i))] := fun i ↦ by
        by_cases hiu : i = u; · simp [leafStep, hiu, Walk.support_copy, x₀, predU, leafPred_self]
        by_cases hiv : i = v
        · rw [hiv]; simp [leafStep, huv.symm, x₀, predU, leafPred_eq_v₀ huv hv₀]
        simp [leafStep, hiu, hiv, Walk.support_copy]
      refine ⟨V₀ ⊕ Fin 2, inferInstance, inferInstance, T, inferInstance, hT, ι, w, hw_nonneg,
        hleaf, hint, fun i j p hp ↦ ?_⟩
      by_cases hij : i = j
      · subst hij; cases p with
        | nil => simp [hd.diag] | cons _ _ => have := hp.support_nodup; simp at this
      obtain ⟨q₀, hq₀⟩ := hT₀.existsUnique_path (ι₀ (predU i)) (ι₀ (predU j))
      let qm : T.Walk (Sum.inl (ι₀ (predU i))) (Sum.inl (ι₀ (predU j))) := q₀.map emb.toHom
      have hqm_path : qm.IsPath := hq₀.1.map emb.injective
      have hsm : d_w (predU i) (predU j) = (qm.edges.map w).sum := by
        rw [hdist₀ _ _ q₀ hq₀.1, Walk.edges_map, List.map_map]; congr 1
        refine List.map_congr_left fun e _ ↦ ?_; induction e using Sym2.ind with | _ a b => rfl
      let w_ij : T.Walk (ι i) (ι j) := (leafStep i).append (qm.append (leafStep j).reverse)
      have h_no_dup : w_ij.IsPath := by
        rw [Walk.isPath_def, Walk.support_append, Walk.support_append,
          Walk.support_reverse, hleafStep_supp i, hleafStep_supp j]
        have hq_nod : (Sum.inl (ι₀ (predU i)) :: qm.support.tail).Nodup := by
          have hn := hqm_path.support_nodup
          rwa [← List.cons_head_tail (Walk.support_ne_nil qm), Walk.head_support] at hn
        have hq_inl : ∀ z ∈ qm.support.tail, ∃ y : V₀, z = Sum.inl y := fun z hz ↦ by
          have hm := List.mem_of_mem_tail hz; rw [Walk.support_map, List.mem_map] at hm
          obtain ⟨y, _, rfl⟩ := hm; exact ⟨y, rfl⟩
        rw [List.nodup_cons] at hq_nod
        by_cases hiu : i = u <;> by_cases hiv : i = v <;> by_cases hju : j = u <;>
          by_cases hjv : j = v <;>
          simp_all [List.nodup_cons, List.nodup_append, hqm_path.support_nodup]
      have hp_eq : p = w_ij :=
        hT.isAcyclic.subsingleton_path (ι i) (ι j) |>.elim ⟨p, hp⟩ ⟨w_ij, h_no_dup⟩ |>
          congrArg Subtype.val
      rw [hp_eq, hdecomp i j hij, hleafStep_sum i, hleafStep_sum j, hsm]
      simp only [w_ij, Walk.edges_append, Walk.edges_reverse,
        List.map_append, List.map_reverse, List.sum_append, List.sum_reverse]; ring

/-- Equivalence between `0`-hyperbolic metrics on `n` points and phylogenetic tree metrics on
`n` leaves. -/
theorem zeroHyperbolic_iff_phylogeneticTreeMetric (n : ℕ) (d : Fin n → Fin n → ℝ) :
    IsDeltaHyperbolic 0 d ↔ PhylogeneticTreeMetric n d :=
  ⟨phylogeneticTreeMetric_of_isDeltaHyperbolic_zero,
    isDeltaHyperbolic_zero_of_phylogeneticTreeMetric⟩

/-! ### Logarithm of `\underline{Δ}_n^+(𝕋_0)`, Cut Cone Hull, and Dual Cut Cone -/

/-- Symmetric zero-diagonal extension of a strictly upper-triangular vector `q` to `Fin n × Fin n`.
-/
def symmExt {n : ℕ} (q : StrictUpperIndex n → ℝ) (i j : Fin n) : ℝ :=
  if h : i = j then 0 else q (StrictUpperIndex.ofPair h)

lemma symmExt_diag {n : ℕ} (q : StrictUpperIndex n → ℝ) (i : Fin n) :
    symmExt q i i = 0 := by simp [symmExt]

lemma symmExt_symm {n : ℕ} (q : StrictUpperIndex n → ℝ) (i j : Fin n) :
    symmExt q i j = symmExt q j i := by
  by_cases hij : i = j; · subst hij; rfl
  simp only [symmExt, hij, Ne.symm hij, ↓reduceDIte]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [StrictUpperIndex.ofPair_of_lt h, StrictUpperIndex.ofPair_of_gt h]
  · rw [StrictUpperIndex.ofPair_of_lt h, StrictUpperIndex.ofPair_of_gt h]

lemma symmExt_of_lt {n : ℕ} (q : StrictUpperIndex n → ℝ) {i j : Fin n} (hij : i < j) :
    symmExt q i j = q ⟨(i, j), hij⟩ := by
  simp only [symmExt, ne_of_lt hij, ↓reduceDIte, StrictUpperIndex.ofPair_of_lt hij]

lemma symmExt_eq_of_symm {n : ℕ} (q : StrictUpperIndex n → ℝ) (f : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0)
    (hlt : ∀ {i j : Fin n} (h : i < j), q ⟨(i, j), h⟩ = f i j) : symmExt q = f := by
  ext i j
  by_cases hij : i = j; · subst hij; simp [symmExt_diag, hdiag]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [symmExt_of_lt q h, hlt h]
  · rw [symmExt_symm q i j, symmExt_of_lt q h, hlt h, hsymm j i]

/-- Coordinatewise logarithms of normalized positive `𝕋_0`-matrices coincide with `0`-hyperbolic
metrics on `n` points. -/
theorem log_normPosTriangularZero_eq (n : ℕ) :
    { q : StrictUpperIndex n → ℝ |
        ∃ p ∈ normPosTriangularSet n 0, ∀ e, q e = Real.log (p e.1.1 e.1.2) } =
      { q : StrictUpperIndex n → ℝ | IsDeltaHyperbolic 0 (symmExt q) } := by
  ext q; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨p, hp, hq⟩
    have hSymm : p.IsSymm := (mem_posTriangularSet_zero.mp hp.1).1.1
    rw [symmExt_eq_of_symm q (fun i j ↦ Real.log (p i j))
      (fun i j ↦ congrArg Real.log (hSymm.apply j i))
      (fun i ↦ by simp [hp.2 i]) (fun h ↦ hq ⟨_, h⟩)]
    exact zeroHyperbolic_log_of_normPosTriangularZero hp
  · intro hd
    exact ⟨Matrix.of fun i j ↦ Real.exp (symmExt q i j),
      ⟨exp_mem_posTriangularZero_of_zeroHyperbolic hd, fun i ↦ by simp [symmExt_diag]⟩,
      fun e ↦ by simp [symmExt_of_lt q e.2]⟩

/-- Coordinatewise logarithms of normalized positive `𝕋_0`-matrices coincide with phylogenetic
tree metrics on `n` leaves. -/
theorem log_normPosTriangularZero_eq_treeMetrics (n : ℕ) :
    { q : StrictUpperIndex n → ℝ |
        ∃ p ∈ normPosTriangularSet n 0, ∀ e, q e = Real.log (p e.1.1 e.1.2) } =
      { q : StrictUpperIndex n → ℝ | PhylogeneticTreeMetric n (symmExt q) } := by
  rw [log_normPosTriangularZero_eq n]; ext q
  exact zeroHyperbolic_iff_phylogeneticTreeMetric n (symmExt q)

private lemma bool_cut_four_point : ∀ b₁ b₂ b₃ b₄ : Bool,
    (if b₁ ≠ b₂ then 1 else 0) + (if b₃ ≠ b₄ then 1 else 0) ≤
      max ((if b₁ ≠ b₃ then 1 else 0) + (if b₂ ≠ b₄ then 1 else 0))
        ((if b₁ ≠ b₄ then 1 else 0) + (if b₂ ≠ b₃ then 1 else 0)) := by decide

private lemma smul_cutVec_mem_zeroHyperbolic {n : ℕ} (S : Finset (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    IsDeltaHyperbolic 0 (symmExt (t • cutVec S)) := by
  let ind : Fin n → Fin n → ℕ := fun a b ↦ if decide (a ∈ S) ≠ decide (b ∈ S) then 1 else 0
  have hind_eq : ∀ a b : Fin n, (ind a b : ℝ) = if (a ∈ S) ≠ (b ∈ S) then 1 else 0 := fun a b ↦ by
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ind, ha, hb]
  rw [symmExt_eq_of_symm _ (fun i j ↦ t * (ind i j : ℝ))
    (fun i j ↦ by simp only [ind, ne_comm]) (fun i ↦ by simp [ind])
    (fun h ↦ by simp only [Pi.smul_apply, smul_eq_mul, cutVec_apply, hind_eq])]
  refine isDeltaHyperbolic_zero_mk (fun i ↦ by simp [ind]) (fun i j ↦ by simp only [ind, ne_comm])
    fun i j k l ↦ ?_
  have h4 : (ind i j : ℝ) + (ind k l : ℝ) ≤
      max ((ind i k : ℝ) + (ind j l : ℝ)) ((ind i l : ℝ) + (ind j k : ℝ)) := by
    exact_mod_cast bool_cut_four_point (decide (i ∈ S)) (decide (j ∈ S))
      (decide (k ∈ S)) (decide (l ∈ S))
  rcases le_max_iff.mp h4 with hl | hr
  · exact le_max_of_le_left (by have := mul_le_mul_of_nonneg_left hl ht; linarith)
  · exact le_max_of_le_right (by have := mul_le_mul_of_nonneg_left hr ht; linarith)

private lemma zeroHyperbolic_mem_cutCone :
    ∀ {n : ℕ} {q : StrictUpperIndex n → ℝ}, IsDeltaHyperbolic 0 (symmExt q) → q ∈ cutCone n
  | 0, q, _ => by rw [Subsingleton.elim q 0]; exact (cutCone 0).zero_mem
  | 1, q, _ => by
      have : IsEmpty (StrictUpperIndex 1) := ⟨fun ⟨⟨i, j⟩, h⟩ ↦ by omega⟩
      rw [Subsingleton.elim q 0]; exact (cutCone 1).zero_mem
  | m + 2, q, hd => by
      obtain ⟨u, v, huv, ℓ_u, ℓ_v, v₀, d_w, _, hℓu, hℓv, hdw, hdecomp⟩ :=
        exists_cherry_leaf_peeling hd
      let qw : StrictUpperIndex (m + 1) → ℝ := fun e ↦ d_w e.1.1 e.1.2
      have hqw_symmExt : symmExt qw = d_w := symmExt_eq_of_symm qw d_w hdw.symm hdw.diag fun _ ↦ rfl
      have hqw_mem : qw ∈ cutCone (m + 1) := zeroHyperbolic_mem_cutCone (hqw_symmExt.symm ▸ hdw)
      let predU := leafPred u v₀
      let pull : (StrictUpperIndex (m + 1) → ℝ) →ₗ[ℝ] (StrictUpperIndex (m + 2) → ℝ) :=
        { toFun := fun α e ↦ symmExt α (predU e.1.1) (predU e.1.2)
          map_add' := fun α β ↦ by ext e; simp only [symmExt, Pi.add_apply]; split_ifs <;> simp
          map_smul' := fun c α ↦ by
            ext e; simp only [symmExt, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            split_ifs <;> simp }
      have hpull_cut : ∀ S : Finset (Fin (m + 1)), pull (cutVec S) =
            cutVec (Finset.univ.filter fun i : Fin (m + 2) ↦ predU i ∈ S) := fun S ↦ by
        have hS : symmExt (cutVec S) = fun a b ↦ if (a ∈ S) ≠ (b ∈ S) then 1 else 0 :=
          symmExt_eq_of_symm _ _ (fun a b ↦ by simp only [ne_comm]) (fun a ↦ by simp)
            (fun h ↦ by simp only [cutVec_apply])
        ext e; simp [pull, hS]
      have hpull_mem : pull qw ∈ cutCone (m + 2) := by
        have hmem : qw ∈ PointedCone.hull ℝ (Set.range (cutVec (n := m + 1))) := by
          rwa [← cutCone_def]
        rw [PointedCone.mem_hull_set] at hmem; obtain ⟨c, hc_supp, hc_nonneg, hsum⟩ := hmem
        rw [← hsum, Finsupp.sum, map_sum]; refine Submodule.sum_mem _ fun g hg ↦ ?_
        obtain ⟨S, rfl⟩ := hc_supp hg; rw [map_smul, hpull_cut S]
        refine (cutCone (m + 2)).smul_mem (hc_nonneg _) ?_
        rw [cutCone_def]; exact PointedCone.subset_hull ⟨_, rfl⟩
      have hq_decomp : q = ℓ_u • cutVec ({u} : Finset (Fin (m + 2))) +
          ℓ_v • cutVec ({v} : Finset (Fin (m + 2))) + pull qw := by
        ext e
        have hpull_e : pull qw e = d_w (predU e.1.1) (predU e.1.2) :=
          congrFun (congrFun hqw_symmExt _) _
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← symmExt_of_lt q e.2, hpull_e,
          cutVec_apply]
        rw [hdecomp e.1.1 e.1.2 (ne_of_lt e.2)]
        have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
        by_cases h1u : e.1.1 = u <;> by_cases h1v : e.1.1 = v <;> by_cases h2u : e.1.2 = u <;>
          by_cases h2v : e.1.2 = v <;> simp_all [predU, add_comm]
      have hcut_mem : ∀ x : Fin (m + 2), cutVec ({x} : Finset (Fin (m + 2))) ∈ cutCone (m + 2) :=
        fun x ↦ by rw [cutCone_def]; exact PointedCone.subset_hull ⟨{x}, rfl⟩
      rw [hq_decomp]
      exact (cutCone (m + 2)).add_mem ((cutCone (m + 2)).add_mem
        ((cutCone (m + 2)).smul_mem hℓu (hcut_mem u))
        ((cutCone (m + 2)).smul_mem hℓv (hcut_mem v))) hpull_mem

/-- The convex hull of `\log \underline{Δ}_n^+(𝕋_0)` in `ℝ^{\binom{n}{2}}` equals the cut cone
`\mathrm{Cut}_n`. -/
theorem convexHull_log_normPosTriangularZero_eq_cutCone (n : ℕ) :
    convexHull ℝ
      { q : StrictUpperIndex n → ℝ |
        ∃ p ∈ normPosTriangularSet n 0, ∀ e, q e = Real.log (p e.1.1 e.1.2) } =
      (cutCone n : Set (StrictUpperIndex n → ℝ)) := by
  rw [log_normPosTriangularZero_eq n]
  set T₀ : Set (StrictUpperIndex n → ℝ) := { q | IsDeltaHyperbolic 0 (symmExt q) }
  refine Set.Subset.antisymm (convexHull_min (fun _ hq ↦ zeroHyperbolic_mem_cutCone hq)
    (cutCone n).convex) fun β hβ ↦ ?_
  have hmem : β ∈ PointedCone.hull ℝ (Set.range (cutVec (n := n))) := by rwa [← cutCone_def]
  rw [PointedCone.mem_hull_set] at hmem; obtain ⟨c, hc_supp, hc_nonneg, hsum⟩ := hmem
  rcases Nat.eq_zero_or_pos c.support.card with hcard0 | hcard_pos
  · rw [show β = 0 by rw [← hsum, Finsupp.sum, Finset.card_eq_zero.mp hcard0, Finset.sum_empty]]
    exact subset_convexHull ℝ T₀ (by
      change IsDeltaHyperbolic 0 (symmExt 0)
      simpa using smul_cutVec_mem_zeroHyperbolic (∅ : Finset (Fin n)) le_rfl)
  · let N : ℝ := (c.support.card : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr hcard_pos
    have hN_ne : N ≠ 0 := ne_of_gt hN_pos
    rw [← hsum, Finsupp.sum,
      show (∑ g ∈ c.support, c g • g) = ∑ g ∈ c.support, (N⁻¹) • ((N * c g) • g) from
        Finset.sum_congr rfl fun g _ ↦ by rw [smul_smul]; congr 1; field_simp [hN_ne]]
    refine (convex_convexHull ℝ T₀).sum_mem (fun _ _ ↦ inv_nonneg.mpr (le_of_lt hN_pos))
      (by simp [N, mul_inv_cancel₀ hN_ne]) fun g hg ↦ ?_
    obtain ⟨S, rfl⟩ := hc_supp hg
    exact subset_convexHull ℝ T₀
      (smul_cutVec_mem_zeroHyperbolic S (mul_nonneg (le_of_lt hN_pos) (hc_nonneg _)))

/-- Expresses `reducedMonomial p α` on a positive-entry matrix as the exponential of the standard
inner product with `log p`. -/
lemma reducedMonomial_eq_exp_sum {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ}
    (hp : ∀ i j, 0 < p i j) (α : StrictUpperIndex n → ℝ) :
    reducedMonomial p α =
      Real.exp (∑ e : StrictUpperIndex n, α e * Real.log (p e.1.1 e.1.2)) := by
  rw [reducedMonomial_def, Real.exp_sum]
  exact Finset.prod_congr rfl fun e _ ↦ by rw [Real.rpow_def_of_pos (hp e.1.1 e.1.2), mul_comm]

/-- The cone `\underline{\mathrm{BR}}(Δ_n^+(𝕋_0))` of reduced bounded ratios on `Δ_n^+(𝕋_0)` equals
the dual of the cut cone `\mathrm{Cut}_n`. -/
theorem reducedBoundedRatios_posTriangularZero_eq_dualCutCone (n : ℕ) :
    reducedBoundedRatios (posTriangularSet n 0) = dualCutCone n := by
  ext α; rw [mem_dualCutCone_iff]; constructor
  · rintro ⟨C, _, hb⟩ S
    let g : StrictUpperIndex n → ℝ := fun e ↦ α e * cutVec S e
    by_contra hgt; push Not at hgt
    let t : ℝ := (max 0 (Real.log C) + 1) / (∑ e : StrictUpperIndex n, g e)
    have ht_pos : 0 < t := div_pos (by linarith [le_max_left 0 (Real.log C)]) hgt
    have ht_mem : t • cutVec S ∈ { q : StrictUpperIndex n → ℝ |
        ∃ p ∈ normPosTriangularSet n 0, ∀ e, q e = Real.log (p e.1.1 e.1.2) } := by
      rw [log_normPosTriangularZero_eq n]; exact smul_cutVec_mem_zeroHyperbolic S (le_of_lt ht_pos)
    obtain ⟨p, hp_norm, hpq⟩ := ht_mem
    have hp_pos : ∀ i j, 0 < p i j := (mem_posTriangularSet_zero.mp hp_norm.1).2
    have hlog_le := Real.log_le_log (reducedMonomial_pos hp_pos α) (hb p hp_norm.1 hp_norm.2)
    have hval : (∑ e : StrictUpperIndex n, α e * Real.log (p e.1.1 e.1.2)) =
        t * ∑ e : StrictUpperIndex n, g e := by
      simp_rw [← hpq, Pi.smul_apply, smul_eq_mul, g]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by ring
    rw [reducedMonomial_eq_exp_sum hp_pos α, Real.log_exp, hval,
      div_mul_cancel₀ _ (ne_of_gt hgt)] at hlog_le
    linarith [le_max_right 0 (Real.log C)]
  · intro hS; refine ⟨1, zero_lt_one, fun p hp hdiag ↦ ?_⟩
    have hp_pos : ∀ i j, 0 < p i j := (mem_posTriangularSet_zero.mp hp).2
    let q : StrictUpperIndex n → ℝ := fun e ↦ Real.log (p e.1.1 e.1.2)
    have hq_mem : q ∈ convexHull ℝ { q : StrictUpperIndex n → ℝ |
          ∃ p ∈ normPosTriangularSet n 0, ∀ e, q e = Real.log (p e.1.1 e.1.2) } :=
      subset_convexHull ℝ _ ⟨p, ⟨hp, hdiag⟩, fun _ ↦ rfl⟩
    rw [convexHull_log_normPosTriangularZero_eq_cutCone n] at hq_mem
    rw [reducedMonomial_eq_exp_sum hp_pos α]
    exact Real.exp_le_one_iff.mpr ((mem_dualCutCone_iff.mpr hS) q hq_mem)

end Papers.arxiv_2510_25030
