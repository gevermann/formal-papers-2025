module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Eduardo Villanueva, Juraj Oravec,
   Radoslav Paulen, Boris Houska, "Feedback Synthesis for Nonlinear Systems Via Convex Control
   Lyapunov Functions", arXiv:2512.11256 (v2), https://arxiv.org/abs/2512.11256v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Constructions
public import TauCeti.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.MulAction

/-!
# Unit Simplex, Taylor-Remainder Bounds, and Euclidean Pair Calculus

Shared simplex geometry, Taylor-remainder estimates, Euclidean pair equivalences, inner-product
simplex variance bounds, and $C^2$ Lipschitz-derivative helpers for Villanueva, Oravec, Paulen,
and Houska, *Feedback Synthesis for Nonlinear Systems Via Convex Control Lyapunov Functions*
(`arXiv:2512.11256v2`).

## Main declarations

- `Papers.arxiv_2512_11256.UnitSimplex`, `Papers.arxiv_2512_11256.unitSimplex_eq`,
  `Papers.arxiv_2512_11256.mem_unitSimplex_iff`: unit simplex $\Delta_n \subset \mathbb{R}^n$.
- `Papers.arxiv_2512_11256.simplexPairDiameter`,
  `Papers.arxiv_2512_11256.simplexPairDiameter_nonneg`,
  `Papers.arxiv_2512_11256.norm_sub_convexComb_le_simplexPairDiameter`: pairwise diameter on
  $\mathbb{R}^{n_{\mathrm{x}}} \times \mathbb{R}^{n_{\mathrm{u}}}$.
- `Papers.arxiv_2512_11256.norm_sub_fderiv_le_of_lipschitz_fderiv`,
  `Papers.arxiv_2512_11256.sum_smul_sub_eq_zero`,
  `Papers.arxiv_2512_11256.sum_sub_fderiv_le_sum_sq`,
  `Papers.arxiv_2512_11256.norm_simplex_jensen_le_sum_sq_of_lipschitz_fderiv`,
  `Papers.arxiv_2512_11256.sum_mul_sq_le_simplexPairDiameter_sq`,
  `Papers.arxiv_2512_11256.stageCost_simplex_defect_le_sum_sq_of_lipschitz_fderiv`: Taylor
  remainder and quadratic simplex Jensen / concavity-defect bounds.
- `Papers.arxiv_2512_11256.euclidPairEquiv`,
  `Papers.arxiv_2512_11256.norm_pair_le_norm_euclidPairEquiv`,
  `Papers.arxiv_2512_11256.euclidPairEquiv_sum_simplex`: linear equivalence identifying
  $\mathbb{R}^{n_{\mathrm{x}}} \times \mathbb{R}^{n_{\mathrm{u}}}$ with
  $\mathbb{R}^{n_{\mathrm{x}} + n_{\mathrm{u}}}$ in the Euclidean norm.
- `Papers.arxiv_2512_11256.sum_mul_norm_sq_sub_le_max`,
  `Papers.arxiv_2512_11256.sum_mul_norm_sub_le_max`: inner-product simplex variance bounds.
- `Papers.arxiv_2512_11256.exists_lipschitz_fderiv_of_contDiff_isCompact`,
  `Papers.arxiv_2512_11256.exists_lipschitz_fderiv_euclid_of_contDiff_isCompact`: Lipschitz
  Fréchet derivative constants on compact convex domains for $C^2$ maps.
-/

public section

namespace Papers.arxiv_2512_11256

/-! ### Unit Simplex and Pairwise Diameter -/

/-- Unit simplex
$\Delta_n = \{ \theta \in \mathbb{R}^n \mid \theta \ge 0,\; \sum_{i=1}^n \theta_i = 1 \}$
(`CLF.tex` Section 2 Notation), realized as the canonical weight-vector range of
`Convexity.StdSimplex ℝ (Fin n)`. -/
abbrev UnitSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ (t.weights : Fin n → ℝ))

@[simp]
theorem unitSimplex_eq (n : ℕ) :
    UnitSimplex n = {θ | (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1} := by
  ext θ
  exact Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

theorem mem_unitSimplex_iff {n : ℕ} {θ : Fin n → ℝ} :
    θ ∈ UnitSimplex n ↔ (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- Pairwise diameter of $(v_1, u_1), \ldots, (v_{n_{\mathrm{x}}+1}, u_{n_{\mathrm{x}}+1})$ in the
product norm on $\mathbb{R}^{n_{\mathrm{x}}} \times \mathbb{R}^{n_{\mathrm{u}}}$. -/
noncomputable def simplexPairDiameter {n_x n_u : ℕ}
    (v : Fin (n_x + 1) → (Fin n_x → ℝ)) (u : Fin (n_x + 1) → (Fin n_u → ℝ)) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty
    (fun p : Fin (n_x + 1) × Fin (n_x + 1) ↦ ‖(v p.1 - v p.2, u p.1 - u p.2)‖)

theorem simplexPairDiameter_def {n_x n_u : ℕ}
    (v : Fin (n_x + 1) → (Fin n_x → ℝ)) (u : Fin (n_x + 1) → (Fin n_u → ℝ)) :
    simplexPairDiameter v u =
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun p : Fin (n_x + 1) × Fin (n_x + 1) ↦ ‖(v p.1 - v p.2, u p.1 - u p.2)‖) := by
  unfold simplexPairDiameter
  rfl

theorem simplexPairDiameter_nonneg {n_x n_u : ℕ}
    (v : Fin (n_x + 1) → (Fin n_x → ℝ)) (u : Fin (n_x + 1) → (Fin n_u → ℝ)) :
    0 ≤ simplexPairDiameter v u := by
  have h0 : (0 : ℝ) = ‖(v 0 - v 0, u 0 - u 0)‖ := by simp
  rw [h0]
  exact Finset.le_sup'
    (fun p : Fin (n_x + 1) × Fin (n_x + 1) ↦ ‖(v p.1 - v p.2, u p.1 - u p.2)‖)
    (Finset.mem_univ (0, 0))

theorem norm_sub_convexComb_le_simplexPairDiameter {n_x n_u : ℕ}
    (v : Fin (n_x + 1) → (Fin n_x → ℝ)) (u : Fin (n_x + 1) → (Fin n_u → ℝ))
    {θ : Fin (n_x + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n_x + 1)) (i : Fin (n_x + 1)) :
    ‖((∑ j, θ j • v j) - v i, (∑ j, θ j • u j) - u i)‖ ≤ simplexPairDiameter v u := by
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  have hv_eq : (∑ j, θ j • v j) - v i = ∑ j, θ j • (v j - v i) := by
    calc
      (∑ j, θ j • v j) - v i = (∑ j, θ j • v j) - (∑ j, θ j) • v i := by rw [hθ_sum, one_smul]
      _ = ∑ j, θ j • (v j - v i) := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_sub]
  have hu_eq : (∑ j, θ j • u j) - u i = ∑ j, θ j • (u j - u i) := by
    calc
      (∑ j, θ j • u j) - u i = (∑ j, θ j • u j) - (∑ j, θ j) • u i := by rw [hθ_sum, one_smul]
      _ = ∑ j, θ j • (u j - u i) := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_sub]
  have hpair :
      ((∑ j, θ j • v j) - v i, (∑ j, θ j • u j) - u i) =
        ∑ j, θ j • (v j - v i, u j - u i) := by
    rw [hv_eq, hu_eq]
    ext k <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hpair]
  calc
    ‖∑ j, θ j • (v j - v i, u j - u i)‖
      ≤ ∑ j, ‖θ j • (v j - v i, u j - u i)‖ := norm_sum_le _ _
    _ = ∑ j, θ j * ‖(v j - v i, u j - u i)‖ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (hθ_nonneg j)]
    _ ≤ ∑ j, θ j * simplexPairDiameter v u := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (hθ_nonneg j)
      exact Finset.le_sup'
        (fun p : Fin (n_x + 1) × Fin (n_x + 1) ↦ ‖(v p.1 - v p.2, u p.1 - u p.2)‖)
        (Finset.mem_univ (j, i))
    _ = simplexPairDiameter v u := by
      rw [← Finset.sum_mul, hθ_sum, one_mul]

/-! ### Taylor-Remainder and Quadratic Simplex Jensen Bounds -/

/-- Taylor-remainder bound on a convex set `S`: if `F : E → G` is differentiable along segments in
`S` with `M`-Lipschitz Fréchet derivative `DF` on `S`, then
`‖F p - F q - DF q (p - q)‖ ≤ M * ‖p - q‖ ^ 2` for all `p, q ∈ S`. -/
theorem norm_sub_fderiv_le_of_lipschitz_fderiv {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → G} {DF : E → E →L[ℝ] G} {S : Set E} (hS : Convex ℝ S)
    (hF : ∀ z ∈ S, HasFDerivAt F (DF z) z)
    {M : ℝ} (hDF : ∀ z ∈ S, ∀ w ∈ S, ‖DF z - DF w‖ ≤ M * ‖z - w‖)
    {p q : E} (hp : p ∈ S) (hq : q ∈ S) :
    ‖F p - F q - DF q (p - q)‖ ≤ M * ‖p - q‖ ^ 2 := by
  let g : E → G := fun z ↦ F z - DF q z
  have hg : ∀ z ∈ S, HasFDerivWithinAt g (DF z - DF q) S z := fun z hz ↦
    ((hF z hz).sub (DF q).hasFDerivAt).hasFDerivWithinAt
  have hseg_sub : segment ℝ q p ⊆ S := hS.segment_subset hq hp
  have hg_seg : ∀ z ∈ segment ℝ q p, HasFDerivWithinAt g (DF z - DF q) (segment ℝ q p) z :=
    fun z hz ↦ (hg z (hseg_sub hz)).mono hseg_sub
  have hbound : ∀ z ∈ segment ℝ q p, ‖DF z - DF q‖ ≤ M * ‖p - q‖ := by
    intro z hz
    by_cases hpq : p = q
    · subst hpq
      rw [segment_same] at hz
      rcases hz with rfl
      simp
    · have hpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
      have hM_nn : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hDF p hp q hq)) hpos
      exact (hDF z (hseg_sub hz) q hq).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hM_nn)
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hg_seg hbound
    (convex_segment q p) (left_mem_segment ℝ q p) (right_mem_segment ℝ q p)
  have hgeq : ‖g p - g q‖ = ‖F p - F q - DF q (p - q)‖ := by
    congr 1
    simp only [g, map_sub]
    abel
  rw [hgeq] at hmv
  calc
    ‖F p - F q - DF q (p - q)‖ ≤ M * ‖p - q‖ * ‖p - q‖ := hmv
    _ = M * ‖p - q‖ ^ 2 := by ring

theorem sum_smul_sub_eq_zero {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ : Fin (n + 1) → ℝ) (hθ_sum : ∑ i, θ i = 1) (p : Fin (n + 1) → E) :
    ∑ i : Fin (n + 1), θ i • (p i - ∑ j, θ j • p j) = 0 := by
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hθ_sum, one_smul, sub_self]

/-- First-order cancellation and quadratic Taylor-remainder bound for simplex averages of maps
with `M`-Lipschitz Fréchet derivative on `𝕏 ×ˢ 𝕌`. -/
theorem sum_sub_fderiv_le_sum_sq {n_x n_u : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : (Fin n_x → ℝ) × (Fin n_u → ℝ) → G}
    {DF : ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →
      ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →L[ℝ] G}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    (hF : ∀ p ∈ 𝕏 ×ˢ 𝕌, HasFDerivAt F (DF p) p)
    {M : ℝ} (hDF : ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌, ‖DF p - DF q‖ ≤ M * ‖p - q‖)
    (v : Fin (n_x + 1) → (Fin n_x → ℝ)) (hv : ∀ i, v i ∈ 𝕏)
    (u : Fin (n_x + 1) → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌)
    {θ : Fin (n_x + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n_x + 1)) :
    let q : (Fin n_x → ℝ) × (Fin n_u → ℝ) := (∑ j, θ j • v j, ∑ j, θ j • u j)
    let r : Fin (n_x + 1) → G := fun i ↦ F (v i, u i) - F q - DF q ((v i, u i) - q)
    (∑ i : Fin (n_x + 1), θ i • (F (v i, u i) - F q) = ∑ i : Fin (n_x + 1), θ i • r i) ∧
      (∑ i : Fin (n_x + 1), θ i * ‖r i‖ ≤
        ∑ i, θ i * (M * ‖(v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j)‖ ^ 2)) := by
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  set q : (Fin n_x → ℝ) × (Fin n_u → ℝ) := (∑ j, θ j • v j, ∑ j, θ j • u j)
  have hq_mem : q ∈ 𝕏 ×ˢ 𝕌 := Set.mk_mem_prod
    (h𝕏.sum_mem (fun i _ ↦ hθ_nonneg i) hθ_sum (fun i _ ↦ hv i))
    (h𝕌.sum_mem (fun i _ ↦ hθ_nonneg i) hθ_sum (fun i _ ↦ hu i))
  have hq_eq : q = ∑ j, θ j • (v j, u j) := by
    ext k <;> simp [q, Prod.fst_sum, Prod.snd_sum]
  have harg : ∑ i : Fin (n_x + 1), θ i • ((v i, u i) - q) = 0 := by
    rw [hq_eq]
    exact sum_smul_sub_eq_zero θ hθ_sum (fun i ↦ (v i, u i))
  have hsum_zero : ∑ i : Fin (n_x + 1), θ i • DF q ((v i, u i) - q) = 0 := by
    have hlin :
        ∑ i : Fin (n_x + 1), θ i • DF q ((v i, u i) - q) =
          DF q (∑ i : Fin (n_x + 1), θ i • ((v i, u i) - q)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (map_smul (DF q) (θ i) _).symm
    rw [hlin, harg, map_zero]
  refine ⟨?_, Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (norm_sub_fderiv_le_of_lipschitz_fderiv (h𝕏.prod h𝕌) hF hDF
      (Set.mk_mem_prod (hv i) (hu i)) hq_mem) (hθ_nonneg i)⟩
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub, sub_sub_self]
  exact hsum_zero

/-- Weighted simplex Jensen defect bound for maps `f` whose uncurried Fréchet derivative is
`M`-Lipschitz on `𝕏 ×ˢ 𝕌`. -/
theorem norm_simplex_jensen_le_sum_sq_of_lipschitz_fderiv {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {DF : ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →
      ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →L[ℝ] (Fin n_x → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    (hf : ∀ p ∈ 𝕏 ×ˢ 𝕌, HasFDerivAt (Function.uncurry f) (DF p) p)
    {M : ℝ} (hDF : ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌, ‖DF p - DF q‖ ≤ M * ‖p - q‖)
    (v : Fin (n_x + 1) → (Fin n_x → ℝ)) (hv : ∀ i, v i ∈ 𝕏)
    (u : Fin (n_x + 1) → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌)
    {θ : Fin (n_x + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n_x + 1)) :
    ‖(∑ i, θ i • f (v i) (u i)) - f (∑ i, θ i • v i) (∑ i, θ i • u i)‖ ≤
      ∑ i, θ i * (M * ‖(v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j)‖ ^ 2) := by
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  obtain ⟨hlin_eq, hquad⟩ := sum_sub_fderiv_le_sum_sq h𝕏 h𝕌 hf hDF v hv u hu hθ
  have hdiff :
      (∑ i, θ i • f (v i) (u i)) - f (∑ i, θ i • v i) (∑ i, θ i • u i) =
        ∑ i : Fin (n_x + 1), θ i •
          (Function.uncurry f (v i, u i) -
            Function.uncurry f (∑ j, θ j • v j, ∑ j, θ j • u j)) := by
    calc
      (∑ i, θ i • f (v i) (u i)) - f (∑ i, θ i • v i) (∑ i, θ i • u i)
        = (∑ i, θ i • f (v i) (u i)) -
            (∑ i, θ i) • f (∑ j, θ j • v j) (∑ j, θ j • u j) := by rw [hθ_sum, one_smul]
      _ = ∑ i, θ i • (Function.uncurry f (v i, u i) -
            Function.uncurry f (∑ j, θ j • v j, ∑ j, θ j • u j)) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_sub]
          rfl
  rw [hdiff, hlin_eq]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hquad
  rw [norm_smul, Real.norm_of_nonneg (hθ_nonneg i)]

/-- Upper bound on the weighted squared deviation from the barycenter in terms of
`simplexPairDiameter`. -/
theorem sum_mul_sq_le_simplexPairDiameter_sq {n_x n_u : ℕ}
    (v : Fin (n_x + 1) → (Fin n_x → ℝ)) (u : Fin (n_x + 1) → (Fin n_u → ℝ))
    {θ : Fin (n_x + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n_x + 1)) {M : ℝ} (hM : 0 ≤ M) :
    ∑ i, θ i * (M * ‖(v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j)‖ ^ 2) ≤
      M * (simplexPairDiameter v u) ^ (2 : ℝ) := by
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  have h2 : (simplexPairDiameter v u) ^ (2 : ℝ) = (simplexPairDiameter v u) ^ (2 : ℕ) := by
    norm_num
  rw [h2]
  calc
    ∑ i, θ i * (M * ‖(v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j)‖ ^ 2)
      ≤ ∑ i, θ i * (M * simplexPairDiameter v u ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hM) (hθ_nonneg i)
        have hsymm :
            ‖(v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j)‖ =
              ‖((∑ j, θ j • v j) - v i, (∑ j, θ j • u j) - u i)‖ := by
          rw [← norm_neg]
          congr 1
          ext k <;> simp
        rw [hsymm]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_convexComb_le_simplexPairDiameter v u hθ i) 2
    _ = M * simplexPairDiameter v u ^ 2 := by
        rw [← Finset.sum_mul, hθ_sum, one_mul]

/-- Weighted simplex concavity-defect bound for stage costs `L` whose uncurried Fréchet
derivative is `M`-Lipschitz on `𝕏 ×ˢ 𝕌`. -/
theorem stageCost_simplex_defect_le_sum_sq_of_lipschitz_fderiv {n_x n_u : ℕ}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {DL : ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →
      ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →L[ℝ] ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    (hL : ∀ p ∈ 𝕏 ×ˢ 𝕌, HasFDerivAt (Function.uncurry L) (DL p) p)
    {M : ℝ} (hDL : ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌, ‖DL p - DL q‖ ≤ M * ‖p - q‖)
    (v : Fin (n_x + 1) → (Fin n_x → ℝ)) (hv : ∀ i, v i ∈ 𝕏)
    (u : Fin (n_x + 1) → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌)
    {θ : Fin (n_x + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n_x + 1)) :
    L (∑ i, θ i • v i) (∑ i, θ i • u i) - ∑ i, θ i * L (v i) (u i) ≤
      ∑ i, θ i * (M * ‖(v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j)‖ ^ 2) := by
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  obtain ⟨hlin_eq, hquad⟩ := sum_sub_fderiv_le_sum_sq h𝕏 h𝕌 hL hDL v hv u hu hθ
  have hdiff :
      L (∑ i, θ i • v i) (∑ i, θ i • u i) - ∑ i, θ i * L (v i) (u i) =
        ∑ i : Fin (n_x + 1), θ i *
          (-(Function.uncurry L (v i, u i) -
            Function.uncurry L (∑ j, θ j • v j, ∑ j, θ j • u j) -
            DL (∑ j, θ j • v j, ∑ j, θ j • u j)
              ((v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j)))) := by
    have hsm :
        ∑ i : Fin (n_x + 1), θ i •
          (Function.uncurry L (v i, u i) -
            Function.uncurry L (∑ j, θ j • v j, ∑ j, θ j • u j) -
            DL (∑ j, θ j • v j, ∑ j, θ j • u j)
              ((v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j))) =
        (∑ i, θ i * L (v i) (u i)) - L (∑ i, θ i • v i) (∑ i, θ i • u i) := by
      have hlin_eq' := hlin_eq
      simp only [Prod.mk_sub_mk] at hlin_eq'
      rw [← hlin_eq']
      calc
        ∑ i : Fin (n_x + 1), θ i • (Function.uncurry L (v i, u i) -
            Function.uncurry L (∑ j, θ j • v j, ∑ j, θ j • u j))
          = (∑ i, θ i * L (v i) (u i)) -
              (∑ i, θ i) * L (∑ j, θ j • v j) (∑ j, θ j • u j) := by
            simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            rfl
        _ = (∑ i, θ i * L (v i) (u i)) - L (∑ i, θ i • v i) (∑ i, θ i • u i) := by
            rw [hθ_sum, one_mul]
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    change _ = - ∑ i : Fin (n_x + 1), θ i •
      (Function.uncurry L (v i, u i) -
        Function.uncurry L (∑ j, θ j • v j, ∑ j, θ j • u j) -
        DL (∑ j, θ j • v j, ∑ j, θ j • u j)
          ((v i - ∑ j, θ j • v j, u i - ∑ j, θ j • u j)))
    rw [hsm]
    ring
  rw [hdiff]
  refine le_trans ?_ hquad
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (neg_le_abs _) (hθ_nonneg i)

/-! ### Euclidean Pair Equivalence and Inner-Product Simplex Variance -/

/-- Linear equivalence identifying `(Fin n_x → ℝ) × (Fin n_u → ℝ)` with
`EuclideanSpace ℝ (Fin (n_x + n_u))`. -/
def euclidPairEquiv {n_x n_u : ℕ} :
    ((Fin n_x → ℝ) × (Fin n_u → ℝ)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n_x + n_u)) where
  toFun p := (WithLp.linearEquiv 2 ℝ (Fin (n_x + n_u) → ℝ)).symm (Fin.append p.1 p.2)
  invFun y := (fun i ↦ y (Fin.castAdd n_u i), fun j ↦ y (Fin.natAdd n_x j))
  left_inv p := by ext i <;> simp [Fin.append_left, Fin.append_right]
  right_inv y := by
    ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [Fin.append_left,
      Fin.append_right]
  map_add' p q := by
    rw [← map_add]; congr 1; ext i
    refine Fin.addCases ?_ ?_ i <;> simp [Fin.append_left, Fin.append_right]
  map_smul' c p := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; ext i
    refine Fin.addCases ?_ ?_ i <;> simp [Fin.append_left, Fin.append_right]

@[simp]
theorem euclidPairEquiv_apply_castAdd {n_x n_u : ℕ}
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (i : Fin n_x) :
    euclidPairEquiv (x, u) (Fin.castAdd n_u i) = x i := by
  simp [euclidPairEquiv, Fin.append_left]

@[simp]
theorem euclidPairEquiv_apply_natAdd {n_x n_u : ℕ}
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (j : Fin n_u) :
    euclidPairEquiv (x, u) (Fin.natAdd n_x j) = u j := by
  simp [euclidPairEquiv, Fin.append_right]

@[simp]
theorem euclidPairEquiv_symm_apply {n_x n_u : ℕ}
    (y : EuclideanSpace ℝ (Fin (n_x + n_u))) :
    euclidPairEquiv.symm y = (fun i ↦ y (Fin.castAdd n_u i), fun j ↦ y (Fin.natAdd n_x j)) := by
  unfold euclidPairEquiv; rfl

theorem norm_pair_le_norm_euclidPairEquiv {n_x n_u : ℕ}
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    ‖(x, u)‖ ≤ ‖euclidPairEquiv (x, u)‖ := by
  refine max_le ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i
    simpa [euclidPairEquiv_apply_castAdd] using
      PiLp.norm_apply_le (euclidPairEquiv (x, u)) (Fin.castAdd n_u i)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro j
    simpa [euclidPairEquiv_apply_natAdd] using
      PiLp.norm_apply_le (euclidPairEquiv (x, u)) (Fin.natAdd n_x j)

theorem euclidPairEquiv_sum_simplex {n_x n_u m : ℕ}
    (x : Fin m → Fin n_x → ℝ) (u : Fin m → Fin n_u → ℝ) (θ : Fin m → ℝ) :
    (∑ b, θ b • euclidPairEquiv (x b, u b)) =
      euclidPairEquiv (∑ b, θ b • x b, ∑ b, θ b • u b) := by
  rw [← show (∑ b, θ b • (x b, u b)) = (∑ b, θ b • x b, ∑ b, θ b • u b) from by
    ext k <;> simp [Prod.fst_sum, Prod.snd_sum], map_sum]
  exact Finset.sum_congr rfl fun b _ ↦ (map_smul euclidPairEquiv (θ b) _).symm

/-- Inner-product simplex variance bound: weighted squared distance to the barycenter is at most
the squared star-radius from any simplex vertex `p a₀`. -/
theorem sum_mul_norm_sq_sub_le_max {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (p : Fin (n + 1) → H)
    {θ : Fin (n + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n + 1)) (a₀ : Fin (n + 1)) :
    ∑ b : Fin (n + 1), θ b * ‖p b - ∑ a, θ a • p a‖ ^ 2 ≤
      (Finset.sup' Finset.univ Finset.univ_nonempty fun b ↦ ‖p a₀ - p b‖) ^ 2 := by
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  set p_bar : H := ∑ a, θ a • p a
  set R : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty fun b ↦ ‖p a₀ - p b‖
  have hsum_diff : ∑ b : Fin (n + 1), θ b • (p b - p a₀) = p_bar - p a₀ := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hθ_sum, one_smul]; rfl
  have h_id : ∑ b : Fin (n + 1), θ b * ‖p b - p_bar‖ ^ 2 =
      (∑ b : Fin (n + 1), θ b * ‖p b - p a₀‖ ^ 2) - ‖p_bar - p a₀‖ ^ 2 := by
    have h_exp : ∀ b : Fin (n + 1), ‖p b - p_bar‖ ^ 2 =
        ‖p b - p a₀‖ ^ 2 - 2 * inner ℝ (p b - p a₀) (p_bar - p a₀) + ‖p_bar - p a₀‖ ^ 2 :=
      fun b ↦ by rw [show p b - p_bar = (p b - p a₀) - (p_bar - p a₀) by abel, norm_sub_sq_real]
    simp_rw [h_exp, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h_cross : ∑ b : Fin (n + 1), θ b * (2 * inner ℝ (p b - p a₀) (p_bar - p a₀)) =
        2 * ‖p_bar - p a₀‖ ^ 2 := by
      calc
        ∑ b : Fin (n + 1), θ b * (2 * inner ℝ (p b - p a₀) (p_bar - p a₀))
          = 2 * ∑ b : Fin (n + 1), inner ℝ (θ b • (p b - p a₀)) (p_bar - p a₀) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ ↦ by rw [real_inner_smul_left]; ring
        _ = 2 * inner ℝ (∑ b : Fin (n + 1), θ b • (p b - p a₀)) (p_bar - p a₀) := by
          rw [← sum_inner]
        _ = 2 * ‖p_bar - p a₀‖ ^ 2 := by rw [hsum_diff, real_inner_self_eq_norm_sq]
    have h_last : ∑ b : Fin (n + 1), θ b * ‖p_bar - p a₀‖ ^ 2 = ‖p_bar - p a₀‖ ^ 2 := by
      rw [← Finset.sum_mul, hθ_sum, one_mul]
    rw [h_cross, h_last]; ring
  rw [h_id]
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  calc
    ∑ b : Fin (n + 1), θ b * ‖p b - p a₀‖ ^ 2
      ≤ ∑ b : Fin (n + 1), θ b * R ^ 2 := by
        refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (hθ_nonneg b)
        rw [norm_sub_rev]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (Finset.le_sup' (fun c ↦ ‖p a₀ - p c‖) (Finset.mem_univ b)) 2
    _ = R ^ 2 := by rw [← Finset.sum_mul, hθ_sum, one_mul]

/-- Cauchy–Schwarz consequence of `sum_mul_norm_sq_sub_le_max`: weighted distance to the
barycenter is at most the star-radius from any simplex vertex `p a₀`. -/
theorem sum_mul_norm_sub_le_max {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (p : Fin (n + 1) → H)
    {θ : Fin (n + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n + 1)) (a₀ : Fin (n + 1)) :
    ∑ b : Fin (n + 1), θ b * ‖p b - ∑ a, θ a • p a‖ ≤
      Finset.sup' Finset.univ Finset.univ_nonempty fun b ↦ ‖p a₀ - p b‖ := by
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  set p_bar : H := ∑ a, θ a • p a
  set R : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty fun b ↦ ‖p a₀ - p b‖
  have hR_nn : 0 ≤ R := (norm_nonneg (p a₀ - p a₀)).trans
    (Finset.le_sup' (fun b ↦ ‖p a₀ - p b‖) (Finset.mem_univ a₀))
  have hsq : (∑ b : Fin (n + 1), θ b * ‖p b - p_bar‖) ^ 2 ≤ R ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun b ↦ Real.sqrt (θ b)) (fun b ↦ Real.sqrt (θ b) * ‖p b - p_bar‖)
    have h_lhs : ∑ b : Fin (n + 1), Real.sqrt (θ b) * (Real.sqrt (θ b) * ‖p b - p_bar‖) =
        ∑ b : Fin (n + 1), θ b * ‖p b - p_bar‖ :=
      Finset.sum_congr rfl fun b _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hθ_nonneg b)]
    have h_rhs1 : ∑ b : Fin (n + 1), (Real.sqrt (θ b)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hθ_nonneg _), hθ_sum]
    have h_rhs2 : ∑ b : Fin (n + 1), (Real.sqrt (θ b) * ‖p b - p_bar‖) ^ 2 =
        ∑ b : Fin (n + 1), θ b * ‖p b - p_bar‖ ^ 2 :=
      Finset.sum_congr rfl fun b _ ↦ by rw [mul_pow, Real.sq_sqrt (hθ_nonneg b)]
    rw [h_lhs, h_rhs1, one_mul, h_rhs2] at hcs
    exact hcs.trans (sum_mul_norm_sq_sub_le_max p hθ a₀)
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq hR_nn)

/-! ### Lipschitz Fréchet Derivative Bounds on Compact Convex Domains -/

/-- Any $C^2$ map `F : E → G` on a real normed space has a globally bounded Hessian norm and hence
a Lipschitz Fréchet derivative on any compact convex subset `K ⊆ E`. -/
theorem exists_lipschitz_fderiv_of_contDiff_isCompact
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → G} (hF : ContDiff ℝ 2 F)
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, ∀ q ∈ K, ‖fderiv ℝ F p - fderiv ℝ F q‖ ≤ M * ‖p - q‖ := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, le_rfl, fun p hp ↦ False.elim hp⟩
  · let g : E → E →L[ℝ] G := fderiv ℝ F
    have hg : ContDiff ℝ 1 g := (contDiff_succ_iff_fderiv.mp hF).2.2
    have hg_diff : Differentiable ℝ g := ContDiff.differentiable hg one_ne_zero
    have hg_cont : Continuous (fderiv ℝ g) := ContDiff.continuous_fderiv hg one_ne_zero
    have h_bdd : BddAbove ((fun p ↦ ‖fderiv ℝ g p‖) '' K) :=
      (hK_comp.image hg_cont.norm).bddAbove
    refine ⟨max 0 (sSup ((fun p ↦ ‖fderiv ℝ g p‖) '' K)), le_max_left 0 _, fun p hp q hq ↦ ?_⟩
    have hseg_sub : segment ℝ q p ⊆ K := hK_conv.segment_subset hq hp
    have hg_seg : ∀ z ∈ segment ℝ q p,
        HasFDerivWithinAt g (fderiv ℝ g z) (segment ℝ q p) z :=
      fun z _ ↦ (hg_diff z).hasFDerivAt.hasFDerivWithinAt
    have hbound : ∀ z ∈ segment ℝ q p,
        ‖fderiv ℝ g z‖ ≤ max 0 (sSup ((fun x ↦ ‖fderiv ℝ g x‖) '' K)) :=
      fun z hz ↦ (le_csSup h_bdd ⟨z, hseg_sub hz, rfl⟩).trans (le_max_right 0 _)
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hg_seg hbound
      (convex_segment q p) (left_mem_segment ℝ q p) (right_mem_segment ℝ q p)

/-- Any $C^2$ map `F : (Fin n_x → ℝ) → (Fin n_u → ℝ) → G` has a Lipschitz Fréchet derivative in
Euclidean pair coordinates `euclidPairEquiv '' (𝕏 ×ˢ 𝕌)` whenever `𝕏` and `𝕌` are compact
and convex. -/
theorem exists_lipschitz_fderiv_euclid_of_contDiff_isCompact {n_x n_u : ℕ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : (Fin n_x → ℝ) → (Fin n_u → ℝ) → G}
    (hF : ContDiff ℝ 2 (Function.uncurry F))
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏_comp : IsCompact 𝕏) (h𝕏_conv : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌_comp : IsCompact 𝕌) (h𝕌_conv : Convex ℝ 𝕌) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌), ∀ q ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
        ‖fderiv ℝ (Function.uncurry F ∘ euclidPairEquiv.symm) p -
          fderiv ℝ (Function.uncurry F ∘ euclidPairEquiv.symm) q‖ ≤ M * ‖p - q‖ := by
  have hcomp : ContDiff ℝ 2 (Function.uncurry F ∘ euclidPairEquiv.symm) :=
    euclidPairEquiv.symm.toContinuousLinearEquiv.contDiff_comp_iff.mpr hF
  have hK_comp : IsCompact (euclidPairEquiv '' (𝕏 ×ˢ 𝕌)) :=
    (h𝕏_comp.prod h𝕌_comp).image euclidPairEquiv.toContinuousLinearEquiv.continuous
  have hK_conv : Convex ℝ (euclidPairEquiv '' (𝕏 ×ˢ 𝕌)) :=
    (h𝕏_conv.prod h𝕌_conv).linear_image euclidPairEquiv.toLinearMap
  exact exists_lipschitz_fderiv_of_contDiff_isCompact hcomp hK_comp hK_conv

end Papers.arxiv_2512_11256
