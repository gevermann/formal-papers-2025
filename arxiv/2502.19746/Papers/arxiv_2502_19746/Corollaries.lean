module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Byakuno, "An Isometric Embedding of
   the $\ell^\infty$ product space of two bounded subspaces of the Gromov-Hausdorff Space into the
   Gromov-Hausdorff Space", arXiv:2502.19746, https://arxiv.org/abs/2502.19746. Dedicated to the
   public domain (2025) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2502_19746.Rigidity

/-!
# Product Corollaries, Bounded $\ell^\infty(\mathbb{R}^n)$ Embedding, and Witnesses

This module formalizes Corollaries 1.4 and 1.5 (`\label{theorem2}`, `\label{theorem3}`),
Proposition 1.2 (`\label{EBs2GHs}`) via the inductive proof outlined in Section 1, and
non-degenerate intended-domain witnesses for Takuma Byakuno, *An Isometric Embedding of the
$\ell^\infty$ product space of two bounded subspaces of the Gromov-Hausdorff Space into the
Gromov-Hausdorff Space* (`GHBs2GHBs.tex`, `arXiv:2502.19746`):

- **Corollary 1.4 (`\label{theorem2}`)**: for any bounded subsets $\mathcal{X}, \mathcal{Y}
  \subseteq \mathcal{M}$, their $\ell^\infty$ product $\mathcal{X} \times \mathcal{Y}$ embeds
  isometrically into $\mathcal{B}(10r)$ (for suitable $r > 0$) and hence into `GHSpace`
  (`GromovHausdorff.exists_isometry_prod_to_ghSphere_of_isBounded`,
  `GromovHausdorff.exists_isometry_prod_to_ghSpace_of_isBounded`,
  `GromovHausdorff.exists_isometry_prodLp_to_ghSpace_of_isBounded`).
- **Corollary 1.5 (`\label{theorem3}`)**: if $X$ and $Y$ are bounded metric spaces admitting
  isometric embeddings into `GHSpace`, then their $\ell^\infty$ product $X \times Y$ embeds
  isometrically into `GHSpace`
  (`GromovHausdorff.exists_isometry_prod_to_ghSpace_of_isometry`,
  `GromovHausdorff.exists_isometry_prodLp_to_ghSpace_of_isometry`).
- **Proposition 1.2 (`\label{EBs2GHs}`)**: every bounded subset of the $\ell^\infty$ normed
  space $\mathbb{R}^n$ (`Fin n → ℝ` or `PiLp ⊤ (fun _ : Fin n ↦ ℝ)`) embeds isometrically into
  `GHSpace`, proved by induction on $n$ from the $n = 1$ real-line embedding using Corollary 1.5
  (`GromovHausdorff.exists_isometry_to_ghSpace_of_isBounded_chebyshev`,
  `GromovHausdorff.exists_isometry_to_ghSpace_of_isBounded_piLpTop`).
- **Non-degenerate intended-domain witnesses**: nonemptiness of every diameter sphere
  $\mathcal{B}(r)$ ($r \ge 0$) via $[0, r]$ (`GromovHausdorff.nonempty_ghSphere_of_nonneg`),
  explicit non-trivial distance preservation by $\mathfrak{S}_{1,2}$ on distinct spaces
  (`GromovHausdorff.dist_ghSum_unit_Icc_witness`), and isometric embedding of
  `ghBall 1 × ghBall 2` into `GHSpace` (`GromovHausdorff.exists_isometry_prod_ghBall_to_ghSpace`).

## Main declarations

- `GromovHausdorff.exists_isometry_prod_to_ghSphere_of_isBounded`,
  `GromovHausdorff.exists_isometry_prod_to_ghSpace_of_isBounded`,
  `GromovHausdorff.exists_isometry_prodLp_to_ghSpace_of_isBounded`: Corollary `\label{theorem2}`.
- `GromovHausdorff.exists_isometry_prod_to_ghSpace_of_isometry`,
  `GromovHausdorff.exists_isometry_prodLp_to_ghSpace_of_isometry`: Corollary `\label{theorem3}`.
- `GromovHausdorff.exists_isometry_to_ghSpace_of_isBounded_chebyshev`,
  `GromovHausdorff.exists_isometry_to_ghSpace_of_isBounded_piLpTop`: Proposition `\label{EBs2GHs}`.
- `GromovHausdorff.ghDiam_toGHSpace_Icc_zero`, `GromovHausdorff.nonempty_ghSphere_of_nonneg`,
  `GromovHausdorff.dist_ghSum_unit_Icc_witness`,
  `GromovHausdorff.exists_isometry_prod_ghBall_to_ghSpace`: non-degenerate intended-domain
  witnesses.

## Source correspondence

In `GHBs2GHBs.tex`:
- Section 1 (`lines 152–156`, `\label{theorem2}`) and Section 3 (`lines 407–410`):
  `GromovHausdorff.exists_isometry_prod_to_ghSphere_of_isBounded`,
  `GromovHausdorff.exists_isometry_prod_to_ghSpace_of_isBounded`,
  `GromovHausdorff.exists_isometry_prodLp_to_ghSpace_of_isBounded`.
- Section 1 (`lines 157–161`, `\label{theorem3}`) and Section 3 (`lines 412–414`):
  `GromovHausdorff.exists_isometry_prod_to_ghSpace_of_isometry`,
  `GromovHausdorff.exists_isometry_prodLp_to_ghSpace_of_isometry`.
- Section 1 (`lines 130–133`, `\label{EBs2GHs}`, and `line 162`):
  `GromovHausdorff.exists_isometry_to_ghSpace_of_isBounded_chebyshev`,
  `GromovHausdorff.exists_isometry_to_ghSpace_of_isBounded_piLpTop`.

-/

public section

open Metric Set GromovHausdorff

namespace Papers.arxiv_2502_19746

/-! ### Corollary 1.4 (`\label{theorem2}`): $\ell^\infty$ Product of Bounded GH Subspaces -/

section Corollary2

private noncomputable def prodToPair {r : ℝ} {X Y : Set GHSpace} (hX : X ⊆ ghBall r)
    (hY : Y ⊆ ghBall r) (p : X × Y) : Fin 2 → ghBall r
  | ⟨0, _⟩ => ⟨p.1.1, hX p.1.2⟩
  | ⟨1, _⟩ => ⟨p.2.1, hY p.2.2⟩

private lemma isometry_prodToPair {r : ℝ} {X Y : Set GHSpace} (hX : X ⊆ ghBall r)
    (hY : Y ⊆ ghBall r) : Isometry (prodToPair hX hY) := by
  refine Isometry.of_dist_eq fun p q ↦ le_antisymm ?_ ?_
  · rw [dist_pi_le_iff dist_nonneg]
    intro i
    fin_cases i
    · simp only [prodToPair, Subtype.dist_eq, Prod.dist_eq]
      exact le_max_left _ _
    · simp only [prodToPair, Subtype.dist_eq, Prod.dist_eq]
      exact le_max_right _ _
  · rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · simpa [prodToPair, Subtype.dist_eq] using dist_le_pi_dist (prodToPair hX hY p)
        (prodToPair hX hY q) 0
    · simpa [prodToPair, Subtype.dist_eq] using dist_le_pi_dist (prodToPair hX hY p)
        (prodToPair hX hY q) 1

/-- Quantitative sphere embedding for bounded Gromov–Hausdorff subspaces: for any bounded subsets
$\mathcal{X}, \mathcal{Y} \subseteq \mathcal{M}$, there exists $r > 0$ such that
$\mathcal{X} \times \mathcal{Y}$ (with the $\ell^\infty$ product metric) embeds isometrically
into $\mathcal{B}(10r)$. -/
theorem exists_isometry_prod_to_ghSphere_of_isBounded {X Y : Set GHSpace}
    (hX : Bornology.IsBounded X) (hY : Bornology.IsBounded Y) :
    ∃ r > 0, ∃ Φ : X × Y → ghSphere (10 * r), Isometry Φ := by
  obtain ⟨r₁, hr₁, hXr₁⟩ := exists_pos_forall_ghDiam_le_of_isBounded hX
  obtain ⟨r₂, hr₂, hYr₂⟩ := exists_pos_forall_ghDiam_le_of_isBounded hY
  let r : ℝ := max r₁ r₂
  have hr : 0 < r := lt_of_lt_of_le hr₁ (le_max_left r₁ r₂)
  have hXr : X ⊆ ghBall r := fun Z hZ ↦
    mem_ghBall_iff.2 ((hXr₁ Z hZ).trans (le_max_left r₁ r₂))
  have hYr : Y ⊆ ghBall r := fun Z hZ ↦
    mem_ghBall_iff.2 ((hYr₂ Z hZ).trans (le_max_right r₁ r₂))
  have h10 : 5 * r * ((2 : ℕ) : ℝ) = 10 * r := by norm_num; ring
  let Φ : X × Y → ghSphere (10 * r) := fun p ↦
    ⟨ghSum hr (prodToPair hXr hYr p), by
      have hmem := ghSum_mem_ghSphere hr (prodToPair hXr hYr p)
      rwa [h10] at hmem⟩
  refine ⟨r, hr, Φ, Isometry.of_dist_eq fun p q ↦ ?_⟩
  rw [Subtype.dist_eq]
  change dist (ghSum hr (prodToPair hXr hYr p)) (ghSum hr (prodToPair hXr hYr q)) = dist p q
  rw [(isometry_ghSum hr).dist_eq, (isometry_prodToPair hXr hYr).dist_eq]

/-- For any bounded metric subspaces $\mathcal{X}, \mathcal{Y} \subseteq \mathcal{M}$, the product
space $\mathcal{X} \times \mathcal{Y}$ equipped with the $\ell^\infty$ metric can be isometrically
embedded into `GHSpace`. -/
theorem exists_isometry_prod_to_ghSpace_of_isBounded {X Y : Set GHSpace}
    (hX : Bornology.IsBounded X) (hY : Bornology.IsBounded Y) :
    ∃ Φ : X × Y → GHSpace, Isometry Φ := by
  obtain ⟨_, _, Φ, hΦ⟩ := exists_isometry_prod_to_ghSphere_of_isBounded hX hY
  exact ⟨fun p ↦ (Φ p : GHSpace), isometry_subtype_coe.comp hΦ⟩

/-- For any bounded subspaces $\mathcal{X}, \mathcal{Y} \subseteq \mathcal{M}$, the `WithLp ⊤`
product `WithLp ⊤ (X × Y)` embeds isometrically into `GHSpace`. -/
theorem exists_isometry_prodLp_to_ghSpace_of_isBounded {X Y : Set GHSpace}
    (hX : Bornology.IsBounded X) (hY : Bornology.IsBounded Y) :
    ∃ Φ : WithLp ⊤ (X × Y) → GHSpace, Isometry Φ := by
  obtain ⟨Φ, hΦ⟩ := exists_isometry_prod_to_ghSpace_of_isBounded hX hY
  have hof : Isometry (WithLp.ofLp : WithLp ⊤ (X × Y) → X × Y) :=
    Isometry.of_dist_eq fun p q ↦ by
      rw [WithLp.prod_dist_eq_sup, Prod.dist_eq]
      rfl
  exact ⟨Φ ∘ WithLp.ofLp, hΦ.comp hof⟩

end Corollary2

/-! ### Corollary 1.5 (`\label{theorem3}`): $\ell^\infty$ Product of GH-Embeddable Bounded Spaces -/

section Corollary3

/-- If $X$ and $Y$ are bounded metric spaces admitting isometric embeddings into `GHSpace`, then
their $\ell^\infty$ product $X \times Y$ can be isometrically embedded into `GHSpace`. -/
theorem exists_isometry_prod_to_ghSpace_of_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hX : Bornology.IsBounded (univ : Set X)) (hY : Bornology.IsBounded (univ : Set Y))
    (hf : ∃ f : X → GHSpace, Isometry f) (hg : ∃ g : Y → GHSpace, Isometry g) :
    ∃ Φ : X × Y → GHSpace, Isometry Φ := by
  obtain ⟨f, hf_isom⟩ := hf
  obtain ⟨g, hg_isom⟩ := hg
  have hrf : Bornology.IsBounded (range f) := by
    rw [← image_univ]
    exact hf_isom.lipschitzWith.isBounded_image hX
  have hrg : Bornology.IsBounded (range g) := by
    rw [← image_univ]
    exact hg_isom.lipschitzWith.isBounded_image hY
  obtain ⟨Ψ, hΨ⟩ := exists_isometry_prod_to_ghSpace_of_isBounded hrf hrg
  let ι : X × Y → range f × range g := fun p ↦
    (⟨f p.1, mem_range_self p.1⟩, ⟨g p.2, mem_range_self p.2⟩)
  have hι : Isometry ι := Isometry.of_dist_eq fun p q ↦ by
    simp only [ι, Prod.dist_eq, Subtype.dist_eq, hf_isom.dist_eq, hg_isom.dist_eq]
  exact ⟨Ψ ∘ ι, hΨ.comp hι⟩

/-- If $X$ and $Y$ are bounded metric spaces admitting isometric embeddings into `GHSpace`, then
`WithLp ⊤ (X × Y)` embeds isometrically into `GHSpace`. -/
theorem exists_isometry_prodLp_to_ghSpace_of_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hX : Bornology.IsBounded (univ : Set X)) (hY : Bornology.IsBounded (univ : Set Y))
    (hf : ∃ f : X → GHSpace, Isometry f) (hg : ∃ g : Y → GHSpace, Isometry g) :
    ∃ Φ : WithLp ⊤ (X × Y) → GHSpace, Isometry Φ := by
  obtain ⟨Φ, hΦ⟩ := exists_isometry_prod_to_ghSpace_of_isometry hX hY hf hg
  have hof : Isometry (WithLp.ofLp : WithLp ⊤ (X × Y) → X × Y) :=
    Isometry.of_dist_eq fun p q ↦ by
      rw [WithLp.prod_dist_eq_sup, Prod.dist_eq]
      rfl
  exact ⟨Φ ∘ WithLp.ofLp, hΦ.comp hof⟩

end Corollary3

/-! ### Proposition 1.2 (`\label{EBs2GHs}`): Bounded Subspaces of $\ell^\infty(\mathbb{R}^n)$ -/

section ChebyshevEmbedding

private lemma isBounded_univ_subtype {X : Type*} [PseudoMetricSpace X] {s : Set X}
    (hs : Bornology.IsBounded s) : Bornology.IsBounded (univ : Set s) := by
  rcases isBounded_iff.1 hs with ⟨C, hC⟩
  exact isBounded_iff.2 ⟨C, fun x _ y _ ↦ hC x.2 y.2⟩

/-- Every bounded subset $A$ of the $\ell^\infty$ metric space `Fin n → ℝ` can be isometrically
embedded into `GHSpace`. -/
theorem exists_isometry_to_ghSpace_of_isBounded_chebyshev (n : ℕ) {A : Set (Fin n → ℝ)}
    (hA : Bornology.IsBounded A) : ∃ Φ : A → GHSpace, Isometry Φ := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ toGHSpace Unit, Isometry.of_dist_eq fun a b ↦ ?_⟩
    have hab : a = b := Subsingleton.elim a b
    subst hab
    simp
  | succ n ih =>
    let head : (Fin (n + 1) → ℝ) → ℝ := fun x ↦ x 0
    have hhead_lip : LipschitzWith 1 head :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [head] using dist_le_pi_dist x y 0
    have htail_lip : LipschitzWith 1 (Fin.tail : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
        intro i
        exact dist_le_pi_dist x y i.succ
    let A₁ : Set ℝ := head '' A
    let A₂ : Set (Fin n → ℝ) := Fin.tail '' A
    have hA₁ : Bornology.IsBounded A₁ := hhead_lip.isBounded_image hA
    have hA₂ : Bornology.IsBounded A₂ := htail_lip.isBounded_image hA
    obtain ⟨f, hf⟩ := exists_isometry_to_ghSpace_of_isBounded_real hA₁
    obtain ⟨g, hg⟩ := ih hA₂
    obtain ⟨Ψ, hΨ⟩ := exists_isometry_prod_to_ghSpace_of_isometry
      (isBounded_univ_subtype hA₁) (isBounded_univ_subtype hA₂) ⟨f, hf⟩ ⟨g, hg⟩
    let ι : A → A₁ × A₂ := fun a ↦
      (⟨head a.1, mem_image_of_mem head a.2⟩, ⟨Fin.tail a.1, mem_image_of_mem Fin.tail a.2⟩)
    have hι : Isometry ι := Isometry.of_dist_eq fun a b ↦ by
      rw [Prod.dist_eq]
      refine le_antisymm ?_ ?_
      · refine max_le ?_ ?_
        · simpa [ι, head, Subtype.dist_eq] using dist_le_pi_dist a.1 b.1 0
        · refine (dist_pi_le_iff dist_nonneg).2 fun i ↦ ?_
          exact dist_le_pi_dist a.1 b.1 i.succ
      · rw [Subtype.dist_eq, dist_pi_le_iff (le_max_of_le_left dist_nonneg)]
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [ι, head, Subtype.dist_eq]
        · have hj : dist (Fin.tail a.1 j) (Fin.tail b.1 j) ≤ dist (Fin.tail a.1) (Fin.tail b.1) :=
            dist_le_pi_dist (Fin.tail a.1) (Fin.tail b.1) j
          exact hj.trans (le_max_right _ _)
    exact ⟨Ψ ∘ ι, hΨ.comp hι⟩

/-- Every bounded subset $A$ of the $\ell^\infty$ normed space `PiLp ⊤ (fun _ : Fin n ↦ ℝ)` embeds
isometrically into `GHSpace`. -/
theorem exists_isometry_to_ghSpace_of_isBounded_piLpTop (n : ℕ)
    {A : Set (PiLp ⊤ (fun _ : Fin n ↦ ℝ))} (hA : Bornology.IsBounded A) :
    ∃ Φ : A → GHSpace, Isometry Φ := by
  have hof_isom : Isometry (WithLp.ofLp : PiLp ⊤ (fun _ : Fin n ↦ ℝ) → (Fin n → ℝ)) :=
    PiLp.isometry_ofLp_infty _
  have hImg : Bornology.IsBounded (WithLp.ofLp '' A) := hof_isom.lipschitzWith.isBounded_image hA
  obtain ⟨Φ, hΦ⟩ := exists_isometry_to_ghSpace_of_isBounded_chebyshev n hImg
  let ι : A → (WithLp.ofLp '' A) := fun a ↦ ⟨WithLp.ofLp a.1, mem_image_of_mem _ a.2⟩
  have hι : Isometry ι := Isometry.of_dist_eq fun a b ↦ by
    rw [Subtype.dist_eq, hof_isom.dist_eq, Subtype.dist_eq]
  exact ⟨Φ ∘ ι, hΦ.comp hι⟩

end ChebyshevEmbedding

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- The Gromov–Hausdorff class of the compact interval $[0, r]$ ($r \ge 0$) has diameter $r$. -/
theorem ghDiam_toGHSpace_Icc_zero {r : ℝ} (hr : 0 ≤ r) [Nonempty (Icc (0 : ℝ) r)] :
    ghDiam (toGHSpace (Icc (0 : ℝ) r)) = r := by
  rw [ghDiam_toGHSpace]
  refine le_antisymm (diam_le_of_forall_dist_le hr fun x _ y _ ↦ ?_) ?_
  · change |(x : ℝ) - y| ≤ r
    exact abs_le.2 ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
  · have hle := dist_le_diam_of_mem (isCompact_univ (X := Icc (0 : ℝ) r)).isBounded
      (mem_univ (⟨0, le_rfl, hr⟩ : Icc (0 : ℝ) r))
      (mem_univ (⟨r, hr, le_rfl⟩ : Icc (0 : ℝ) r))
    have hd : dist (⟨0, le_rfl, hr⟩ : Icc (0 : ℝ) r) ⟨r, hr, le_rfl⟩ = r := by
      change |(0 : ℝ) - r| = r
      rw [zero_sub, abs_neg, abs_of_nonneg hr]
    rwa [hd] at hle

/-- For every $r \ge 0$, the diameter sphere $\mathcal{B}(r)$ is nonempty, witnessed by $[0, r]$. -/
theorem nonempty_ghSphere_of_nonneg {r : ℝ} (hr : 0 ≤ r) : (ghSphere r).Nonempty := by
  let _ : Nonempty (Icc (0 : ℝ) r) := ⟨⟨0, le_rfl, hr⟩⟩
  exact ⟨toGHSpace (Icc (0 : ℝ) r), mem_ghSphere_iff.2 (ghDiam_toGHSpace_Icc_zero hr)⟩

/-- Non-degenerate witness on `ghBall 1`: pairing a singleton space `Unit` (diameter $0$) with the
unit interval `[0, 1]` (diameter $1$) produces distinct points in $\mathcal{B}(10)$ whose
Gromov–Hausdorff distance is strictly positive and equals $1 / 2$. -/
theorem dist_ghSum_unit_Icc_witness :
    let p₀ : ghBall 1 := ⟨toGHSpace Unit, mem_ghBall_iff.2 (by
      rw [ghDiam_toGHSpace, diam_subsingleton subsingleton_univ]
      exact zero_le_one)⟩
    let _ : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
    let p₁ : ghBall 1 := ⟨toGHSpace (Icc (0 : ℝ) 1), mem_ghBall_iff.2
      (ghDiam_toGHSpace_Icc_zero zero_le_one).le⟩
    let X : Fin 2 → ghBall 1 := fun _ ↦ p₀
    let Y : Fin 2 → ghBall 1 := ![p₀, p₁]
    ghSumSphere zero_lt_one X ≠ ghSumSphere zero_lt_one Y ∧
      dist (ghSum zero_lt_one X) (ghSum zero_lt_one Y) = 1 / 2 := by
  let _ : Nonempty (Icc (0 : ℝ) 0) := ⟨⟨0, le_rfl, le_rfl⟩⟩
  let _ : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  let p₀ : ghBall 1 := ⟨toGHSpace Unit, mem_ghBall_iff.2 (by
    rw [ghDiam_toGHSpace, diam_subsingleton subsingleton_univ]
    exact zero_le_one)⟩
  let p₁ : ghBall 1 := ⟨toGHSpace (Icc (0 : ℝ) 1), mem_ghBall_iff.2
    (ghDiam_toGHSpace_Icc_zero zero_le_one).le⟩
  have hsub_u0 : Subsingleton (Icc (0 : ℝ) 0) :=
    ⟨fun a b ↦ Subtype.ext (by linarith [a.2.1, a.2.2, b.2.1, b.2.2])⟩
  have he : Unit ≃ᵢ Icc (0 : ℝ) 0 :=
    { toFun := fun _ ↦ ⟨0, le_rfl, le_rfl⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subsingleton.elim _ _
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ by simp }
  have hd01 : dist (p₀ : GHSpace) p₁ = 1 / 2 := by
    change dist (toGHSpace Unit) (toGHSpace (Icc (0 : ℝ) 1)) = 1 / 2
    rw [← ghDist, ghDist_congr he, ghDist_Icc_zero_eq le_rfl zero_le_one]
    norm_num
  have hdist_eq :
      dist (ghSum zero_lt_one (fun _ : Fin 2 ↦ p₀)) (ghSum zero_lt_one ![p₀, p₁]) = 1 / 2 := by
    rw [dist_ghSum_eq_sup]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro k _
      fin_cases k
      · simp [dist_self]
      · simp [hd01]
    · exact Finset.le_sup'_of_le
        (fun k : Fin 2 ↦ dist ((fun _ : Fin 2 ↦ p₀) k : GHSpace) (![p₀, p₁] k : GHSpace))
        (Finset.mem_univ (1 : Fin 2)) (by simp [hd01])
  refine ⟨?_, ?_⟩
  · intro heq
    have heq_coe := congrArg Subtype.val heq
    rw [coe_ghSumSphere, coe_ghSumSphere] at heq_coe
    have h0 : dist (ghSum zero_lt_one (fun _ : Fin 2 ↦ p₀)) (ghSum zero_lt_one ![p₀, p₁]) = 0 := by
      rw [heq_coe, dist_self]
    linarith
  · exact hdist_eq

/-- Concrete witness for bounded Gromov–Hausdorff subspaces: the $\ell^\infty$ product
`ghBall 1 × ghBall 2` of two non-trivial bounded balls in `GHSpace` embeds isometrically into
`GHSpace`. -/
theorem exists_isometry_prod_ghBall_to_ghSpace :
    ∃ Φ : (ghBall 1) × (ghBall 2) → GHSpace, Isometry Φ :=
  exists_isometry_prod_to_ghSpace_of_isBounded (isBounded_ghBall 1) (isBounded_ghBall 2)

end Witnesses

end Papers.arxiv_2502_19746

end
