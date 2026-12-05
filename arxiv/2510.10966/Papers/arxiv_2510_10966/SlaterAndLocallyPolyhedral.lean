module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu S. Dey, Frédéric Meunier, Diego
   Moran Ramirez, "Geoffrion's theorem beyond finiteness and rationality", arXiv:2510.10966,
   https://arxiv.org/abs/2510.10966. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.Convex.Intrinsic
public import Papers.arxiv_2510_10966.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Rational.Basic
import PaperLib.Analysis.PolyhedralBanach.FacePoly
import PaperLib.Optimization.IntegerProgramming.IntegerHull.Meyer
import PaperLib.Optimization.IntegerProgramming.RealPolyhedra
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Slater's Condition, Locally Polyhedral Relaxations, and Classical Geoffrion's Theorem

This module formalizes three sufficient conditions for strong Lagrangian duality in
Santanu S. Dey, Frédéric Meunier, and Diego A. Morán R.,
*Geoffrion's theorem beyond finiteness and rationality* (`arXiv:2510.10966`):

- Slater's condition in the relative interior of $\mathrm{conv}(X)$, yielding
  $v^L = \bar v^\star = v^\star$.
- Local polyhedrality of $\overline{\mathrm{conv}}(X)$ together with attainment of an optimal
  solution of the closed convex-hull relaxation, yielding $v^L = \bar v^\star$.
- Classical Geoffrion's theorem for finite sets $X$ or integer points of rational polyhedra,
  yielding $v^L = \bar v^\star = v^\star$.

All results in this module rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_10966.geoffrion_of_slater`:
  strong duality $v^L = \bar v^\star = v^\star$ under Slater's condition.
- `Papers.arxiv_2510_10966.geoffrion_of_locallyPolyhedral`:
  strong duality $v^L = \bar v^\star$ when $\overline{\mathrm{conv}}(X)$ is locally polyhedral
  and the closed convex-hull relaxation admits an optimal solution.
- `Papers.arxiv_2510_10966.geoffrion_of_polyhedral_convexHull`:
  strong duality $v^L = \bar v^\star = v^\star$ whenever $\mathrm{conv}(X)$ is a polyhedron and
  the master program is feasible.
- `Papers.arxiv_2510_10966.geoffrion_classical_of_finite`:
  classical Geoffrion's theorem when $X$ is finite.
- `Papers.arxiv_2510_10966.geoffrion_classical_of_rationalPolyhedron`:
  classical Geoffrion's theorem when $X = P \cap \mathbb{Z}^n$ for a rational polyhedron $P$.
- `Papers.arxiv_2510_10966.geoffrion_classical`:
  combined statement of classical Geoffrion's theorem for finite sets and integer points of
  rational polyhedra.
- `Papers.arxiv_2510_10966.isLocallyPolyhedral_of_halfspace`:
  every polyhedron $\{x \in \mathbb{R}^n \mid D x \ge e\}$ is locally polyhedral.

## Source correspondence

- Unnumbered theorem (Geoffrion's theorem, `main.tex:167-169`):
  `Papers.arxiv_2510_10966.geoffrion_of_polyhedral_convexHull`,
  `Papers.arxiv_2510_10966.geoffrion_classical_of_finite`,
  `Papers.arxiv_2510_10966.geoffrion_classical_of_rationalPolyhedron`,
  `Papers.arxiv_2510_10966.geoffrion_classical`.
- Proposition 1.1 (`\label{prop:slater}`, `main.tex:264-266`, proof `main.tex:329-331`):
  `Papers.arxiv_2510_10966.geoffrion_of_slater`.
- Theorem 1.2 (`\label{thm:loc-poly}`, `main.tex:275-277`, proof `main.tex:337-346`):
  `Papers.arxiv_2510_10966.geoffrion_of_locallyPolyhedral`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10966

open Matrix Set

section Helpers

variable {m n : ℕ}

/-- Every linear functional on a subspace `V` of `Fin n → ℝ` is represented by a dot product with
some vector `w : Fin n → ℝ`. -/
private lemma exists_dotProduct_eq_on_submodule
    (V : Submodule ℝ (Fin n → ℝ)) (g : V →ₗ[ℝ] ℝ) :
    ∃ w : Fin n → ℝ, ∀ d : V, w ⬝ᵥ (d : Fin n → ℝ) = g d := by
  obtain ⟨G, hG⟩ := g.exists_extend
  refine ⟨fun j ↦ G (Pi.single j 1), fun d ↦ ?_⟩
  have hrep : ∀ z : Fin n → ℝ, (fun j ↦ G (Pi.single j 1)) ⬝ᵥ z = G z := by
    intro z
    have hz : z = ∑ j : Fin n, z j • Pi.single j (1 : ℝ) := by
      ext i
      simp [Pi.single_apply]
    conv_rhs => rw [hz]
    rw [map_sum]
    simp [dotProduct, map_smul, smul_eq_mul, mul_comm]
  rw [hrep (d : Fin n → ℝ)]
  exact LinearMap.congr_fun hG d

/-- Every linear subspace `V` of `Fin n → ℝ` is the kernel of a finite real matrix `E`. -/
private lemma exists_matrix_ker_eq_submodule (V : Submodule ℝ (Fin n → ℝ)) :
    ∃ (k : ℕ) (E : Matrix (Fin k) (Fin n) ℝ),
      ∀ d : Fin n → ℝ, E *ᵥ d = 0 ↔ d ∈ V := by
  let k := Module.finrank ℝ ((Fin n → ℝ) ⧸ V)
  let e : ((Fin n → ℝ) ⧸ V) ≃ₗ[ℝ] (Fin k → ℝ) :=
    (Module.finBasis ℝ ((Fin n → ℝ) ⧸ V)).equivFun
  let T : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) := e.toLinearMap.comp V.mkQ
  let E : Matrix (Fin k) (Fin n) ℝ := LinearMap.toMatrix' T
  refine ⟨k, E, fun d ↦ ?_⟩
  have hEd : E *ᵥ d = T d := by
    simp [E]
  rw [hEd]
  simp [T, map_eq_zero_iff e e.injective]

/-- An affine-linear inequality on a subspace `V` and polyhedral constraints `b ≤ A *ᵥ (x₀ + d)`
produces a nonnegative multiplier `lam` via Farkas's lemma. -/
private lemma exists_multiplier_of_slater_subspace
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x₀ : Fin n → ℝ}
    (hx₀ : b ≤ A *ᵥ x₀) (V : Submodule ℝ (Fin n → ℝ))
    (w : Fin n → ℝ) (α' : ℝ)
    (hbound : ∀ d : Fin n → ℝ, d ∈ V → b ≤ A *ᵥ (x₀ + d) → α' ≤ w ⬝ᵥ d) :
    ∃ lam : Fin m → ℝ, 0 ≤ lam ∧
      (∀ d : Fin n → ℝ, d ∈ V → w ⬝ᵥ d = lam ⬝ᵥ (A *ᵥ d)) ∧
      lam ⬝ᵥ (A *ᵥ x₀ - b) ≤ -α' := by
  obtain ⟨k, E, hE⟩ := exists_matrix_ker_eq_submodule V
  let M : Matrix (Fin m ⊕ Fin k ⊕ Fin k) (Fin n) ℝ :=
    Matrix.of fun row j ↦ match row with
      | Sum.inl i => -A i j
      | Sum.inr (Sum.inl r) => E r j
      | Sum.inr (Sum.inr r) => -E r j
  let rhs : (Fin m ⊕ Fin k ⊕ Fin k) → ℝ := fun row ↦ match row with
    | Sum.inl i => (A *ᵥ x₀) i - b i
    | Sum.inr _ => 0
  have hM_inl (d : Fin n → ℝ) (i : Fin m) : (M *ᵥ d) (Sum.inl i) = -(A *ᵥ d) i := by
    simp [M, mulVec, dotProduct]
  have hM_inr1 (d : Fin n → ℝ) (r : Fin k) : (M *ᵥ d) (Sum.inr (Sum.inl r)) = (E *ᵥ d) r := by
    simp [M, mulVec, dotProduct]
  have hM_inr2 (d : Fin n → ℝ) (r : Fin k) : (M *ᵥ d) (Sum.inr (Sum.inr r)) = -(E *ᵥ d) r := by
    simp [M, mulVec, dotProduct]
  have hM_iff (d : Fin n → ℝ) : M *ᵥ d ≤ rhs ↔ b ≤ A *ᵥ (x₀ + d) ∧ E *ᵥ d = 0 := by
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hi : -(A *ᵥ d) i ≤ (A *ᵥ x₀) i - b i := hM_inl d i ▸ h (Sum.inl i)
        rw [mulVec_add, Pi.add_apply]; linarith
      · ext r
        have h1 : (E *ᵥ d) r ≤ 0 := hM_inr1 d r ▸ h (Sum.inr (Sum.inl r))
        have h2 : -(E *ᵥ d) r ≤ 0 := hM_inr2 d r ▸ h (Sum.inr (Sum.inr r))
        simp only [Pi.zero_apply]; linarith
    · rintro ⟨hAx, hEd⟩ (i | r | r)
      · rw [hM_inl]
        have hi := hAx i; rw [mulVec_add, Pi.add_apply] at hi
        change -(A *ᵥ d) i ≤ (A *ᵥ x₀) i - b i; linarith
      · rw [hM_inr1, hEd]; rfl
      · rw [hM_inr2, hEd]; simp [rhs]
  have hne : ∃ d : Fin n → ℝ, M *ᵥ d ≤ rhs :=
    ⟨0, (hM_iff 0).mpr ⟨by simpa using hx₀, by simp⟩⟩
  have hvalid : ∀ d : Fin n → ℝ, M *ᵥ d ≤ rhs → (-w) ⬝ᵥ d ≤ -α' := by
    intro d hd
    obtain ⟨hAx, hEd⟩ := (hM_iff d).mp hd
    have hwd := hbound d ((hE d).mp hEd) hAx
    rw [neg_dotProduct]; linarith
  obtain ⟨u, hu_nonneg, hu_eq, hu_rhs⟩ := (Matrix.farkas_affine hne (-w) (-α')).mp hvalid
  let lam : Fin m → ℝ := fun i ↦ u (Sum.inl i)
  refine ⟨lam, fun i ↦ hu_nonneg (Sum.inl i), ?_, ?_⟩
  · intro d hdV
    have hEd : E *ᵥ d = 0 := (hE d).mpr hdV
    have h1 : (-w) ⬝ᵥ d = u ⬝ᵥ (M *ᵥ d) := by
      rw [← hu_eq, mulVec_transpose, dotProduct_mulVec]
    have h2 : u ⬝ᵥ (M *ᵥ d) = -(lam ⬝ᵥ (A *ᵥ d)) := by
      simp only [dotProduct, Fintype.sum_sum_type, hM_inl, hM_inr1, hM_inr2, hEd, Pi.zero_apply,
        neg_zero, mul_zero, Finset.sum_const_zero, add_zero, mul_neg, Finset.sum_neg_distrib, lam]
    rw [neg_dotProduct] at h1; linarith
  · have hrhs : u ⬝ᵥ rhs = lam ⬝ᵥ (A *ᵥ x₀ - b) := by
      simp [dotProduct, rhs, lam, Fintype.sum_sum_type]
    rwa [← hrhs]

/-- Stacking two systems `b ≤ A *ᵥ x` and `e ≤ D *ᵥ x` and applying Farkas's lemma to a valid
lower bound `v ≤ c ⬝ᵥ x`. -/
private lemma farkas_two_systems_ge
    {k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {D : Matrix (Fin k) (Fin n) ℝ} {e : Fin k → ℝ}
    {c : Fin n → ℝ} {v : ℝ}
    (hne : ∃ x : Fin n → ℝ, b ≤ A *ᵥ x ∧ e ≤ D *ᵥ x)
    (hvalid : ∀ x : Fin n → ℝ, b ≤ A *ᵥ x → e ≤ D *ᵥ x → v ≤ c ⬝ᵥ x) :
    ∃ (lam : Fin m → ℝ) (mu : Fin k → ℝ),
      0 ≤ lam ∧ 0 ≤ mu ∧
      Aᵀ *ᵥ lam + Dᵀ *ᵥ mu = c ∧
      v ≤ lam ⬝ᵥ b + mu ⬝ᵥ e := by
  let M : Matrix (Fin m ⊕ Fin k) (Fin n) ℝ :=
    Matrix.of fun row j ↦ match row with
      | Sum.inl i => -A i j
      | Sum.inr r => -D r j
  let rhs : Fin m ⊕ Fin k → ℝ := fun row ↦ match row with
    | Sum.inl i => -b i
    | Sum.inr r => -e r
  have hM_inl (x : Fin n → ℝ) (i : Fin m) : (M *ᵥ x) (Sum.inl i) = -(A *ᵥ x) i := by
    simp [M, mulVec, dotProduct]
  have hM_inr (x : Fin n → ℝ) (r : Fin k) : (M *ᵥ x) (Sum.inr r) = -(D *ᵥ x) r := by
    simp [M, mulVec, dotProduct]
  have hM_iff (x : Fin n → ℝ) : M *ᵥ x ≤ rhs ↔ b ≤ A *ᵥ x ∧ e ≤ D *ᵥ x := by
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun r ↦ ?_⟩
      · have hi : -(A *ᵥ x) i ≤ -b i := hM_inl x i ▸ h (Sum.inl i); linarith
      · have hr : -(D *ᵥ x) r ≤ -e r := hM_inr x r ▸ h (Sum.inr r); linarith
    · rintro ⟨hAx, hDx⟩ (i | r)
      · rw [hM_inl]; change -(A *ᵥ x) i ≤ -b i; linarith [hAx i]
      · rw [hM_inr]; change -(D *ᵥ x) r ≤ -e r; linarith [hDx r]
  have hne' : ∃ x : Fin n → ℝ, M *ᵥ x ≤ rhs := by
    obtain ⟨x, hx1, hx2⟩ := hne; exact ⟨x, (hM_iff x).mpr ⟨hx1, hx2⟩⟩
  have hvalid' : ∀ x : Fin n → ℝ, M *ᵥ x ≤ rhs → (-c) ⬝ᵥ x ≤ -v := by
    intro x hx; obtain ⟨hAx, hDx⟩ := (hM_iff x).mp hx
    rw [neg_dotProduct]; linarith [hvalid x hAx hDx]
  obtain ⟨u, hu_nonneg, hu_eq, hu_rhs⟩ := (Matrix.farkas_affine hne' (-c) (-v)).mp hvalid'
  let lam : Fin m → ℝ := fun i ↦ u (Sum.inl i)
  let mu : Fin k → ℝ := fun r ↦ u (Sum.inr r)
  refine ⟨lam, mu, fun i ↦ hu_nonneg (Sum.inl i), fun r ↦ hu_nonneg (Sum.inr r), ?_, ?_⟩
  · ext j
    have hj := congrFun hu_eq j
    simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, Pi.neg_apply,
      M, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib] at hj
    simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply, lam, mu]
    linarith
  · have hrhs : u ⬝ᵥ rhs = -(lam ⬝ᵥ b + mu ⬝ᵥ e) := by
      simp only [dotProduct, Fintype.sum_sum_type, rhs, mul_neg, Finset.sum_neg_distrib, lam, mu]
      ring
    linarith

/-- The intrinsic interior of a convex set in `Fin n → ℝ` is convex. -/
private lemma convex_intrinsicInterior {C : Set (Fin n → ℝ)} (hC : Convex ℝ C) :
    Convex ℝ (intrinsicInterior ℝ C) := by
  intro x hx y hy s t hs ht hst
  rcases eq_or_lt_of_le hs with rfl | hs'
  · have ht1 : t = 1 := by linarith
    simpa [ht1] using hy
  · rcases eq_or_lt_of_le ht with rfl | ht'
    · have hs1 : s = 1 := by linarith
      simpa [hs1] using hx
    · have hy_cl : y ∈ intrinsicClosure ℝ C :=
        subset_intrinsicClosure (intrinsicInterior_subset hy)
      exact hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx hy_cl
        ⟨s, t, hs', ht', hst, rfl⟩

end Helpers

section Slater

variable {m n : ℕ}

/-- Under Slater's condition in the relative interior of $\mathrm{conv}(X)$, strong Lagrangian
duality holds for both convex-hull relaxations: $v^L = \bar v^\star = v^\star$. -/
theorem geoffrion_of_slater
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (X : Set (Fin n → ℝ))
    (hSlater : (intrinsicInterior ℝ (convexHull ℝ X) ∩ {x : Fin n → ℝ | b ≤ A *ᵥ x}).Nonempty) :
    lagrangianVal A b c X = closedGeoffrionVal A b c X ∧
      closedGeoffrionVal A b c X = geoffrionVal A b c X := by
  obtain ⟨x₀, hx₀_ri, hx₀_feas⟩ := hSlater
  have hx₀_C : x₀ ∈ convexHull ℝ X := intrinsicInterior_subset hx₀_ri
  have hx₀_geof : x₀ ∈ geoffrionFeasible A b X := mem_geoffrionFeasible_iff.mpr ⟨hx₀_C, hx₀_feas⟩
  by_cases hbot : geoffrionVal A b c X = ⊥
  · exact lagrangianVal_eq_closedGeoffrionVal_eq_geoffrionVal_of_eq_bot hbot
  have htop : geoffrionVal A b c X ≠ ⊤ := by
    intro h
    have hle : geoffrionVal A b c X ≤ ((c ⬝ᵥ x₀ : ℝ) : EReal) := by
      rw [geoffrionVal_def]
      exact sInf_le ⟨x₀, hx₀_geof, rfl⟩
    rw [h] at hle
    exact EReal.coe_ne_top _ (top_le_iff.mp hle)
  have h1 := lagrangianVal_le_closedGeoffrionVal A b c X
  have h2 := closedGeoffrionVal_le_geoffrionVal A b c X
  lift geoffrionVal A b c X to ℝ using ⟨htop, hbot⟩ with v hv
  have hv_le : ∀ x ∈ geoffrionFeasible A b X, v ≤ c ⬝ᵥ x := by
    intro x hx
    have hle : (v : EReal) ≤ ((c ⬝ᵥ x : ℝ) : EReal) := by
      rw [hv, geoffrionVal_def]
      exact sInf_le ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp hle
  let C : Set (Fin n → ℝ) := convexHull ℝ X
  let L : AffineSubspace ℝ (Fin n → ℝ) := affineSpan ℝ C
  let V : Submodule ℝ (Fin n → ℝ) := vectorSpan ℝ C
  have hx₀_L : x₀ ∈ L := subset_affineSpan ℝ C hx₀_C
  have hdir : L.direction = V := direction_affineSpan ℝ C
  have hmem_L : ∀ d : V, x₀ + (d : Fin n → ℝ) ∈ L := by
    intro d
    have hd : (d : Fin n → ℝ) ∈ L.direction := by rw [hdir]; exact d.2
    have h := AffineSubspace.vadd_mem_of_mem_direction hd hx₀_L
    simpa [vadd_eq_add, add_comm] using h
  let φ : V → L := fun d ↦ ⟨x₀ + (d : Fin n → ℝ), hmem_L d⟩
  have hφ_cont : Continuous φ :=
    Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _
  let U₀ : Set V := {d : V | x₀ + (d : Fin n → ℝ) ∈ intrinsicInterior ℝ C}
  have hU₀_eq : U₀ = φ ⁻¹' interior ((↑) ⁻¹' C : Set L) := by
    ext d
    simp only [U₀, Set.mem_ofPred_eq, Set.mem_preimage, mem_intrinsicInterior]
    constructor
    · rintro ⟨y, hy, hy_eq⟩
      have hyeq : y = φ d := Subtype.ext hy_eq
      exact hyeq ▸ hy
    · intro hd
      exact ⟨φ d, hd, rfl⟩
  have hU₀_open : IsOpen U₀ := by
    rw [hU₀_eq]
    exact isOpen_interior.preimage hφ_cont
  have hri_conv : Convex ℝ (intrinsicInterior ℝ C) :=
    convex_intrinsicInterior (convex_convexHull ℝ X)
  have hcomb_pt : ∀ (d₁ d₂ : V) (r s : ℝ), r + s = 1 →
      x₀ + (r • (d₁ : Fin n → ℝ) + s • (d₂ : Fin n → ℝ)) =
        r • (x₀ + (d₁ : Fin n → ℝ)) + s • (x₀ + (d₂ : Fin n → ℝ)) := by
    intro d₁ d₂ r s hrs
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(x₀ j) * hrs
  have hU₀_conv : Convex ℝ U₀ := fun d₁ hd₁ d₂ hd₂ r s hr hs hrs ↦ by
    change x₀ + (r • (d₁ : Fin n → ℝ) + s • (d₂ : Fin n → ℝ)) ∈ intrinsicInterior ℝ C
    rw [hcomb_pt d₁ d₂ r s hrs]
    exact hri_conv hd₁ hd₂ hr hs hrs
  have h0_U₀ : (0 : V) ∈ U₀ := by
    change x₀ + (0 : Fin n → ℝ) ∈ intrinsicInterior ℝ C
    simpa [C] using hx₀_ri
  let S₁ : Set (V × ℝ) :=
    {p : V × ℝ | p.1 ∈ U₀ ∧ c ⬝ᵥ (x₀ + (p.1 : Fin n → ℝ)) - v < p.2}
  let S₂ : Set (V × ℝ) :=
    {p : V × ℝ | b ≤ A *ᵥ (x₀ + (p.1 : Fin n → ℝ)) ∧ p.2 ≤ 0}
  have hS₁_open : IsOpen S₁ := by
    have hcont : Continuous (fun p : V × ℝ ↦ c ⬝ᵥ (x₀ + (p.1 : Fin n → ℝ)) - v) :=
      (continuous_const.dotProduct
        (continuous_const.add (continuous_subtype_val.comp continuous_fst))).sub continuous_const
    exact (hU₀_open.preimage continuous_fst).inter (isOpen_lt hcont continuous_snd)
  have hS₁_conv : Convex ℝ S₁ := fun p₁ hp₁ p₂ hp₂ r s hr hs hrs ↦ by
    refine ⟨hU₀_conv hp₁.1 hp₂.1 hr hs hrs, ?_⟩
    have hcomb :
        c ⬝ᵥ (x₀ + (r • (p₁.1 : Fin n → ℝ) + s • (p₂.1 : Fin n → ℝ))) - v =
          r * (c ⬝ᵥ (x₀ + (p₁.1 : Fin n → ℝ)) - v) +
            s * (c ⬝ᵥ (x₀ + (p₂.1 : Fin n → ℝ)) - v) := by
      rw [hcomb_pt p₁.1 p₂.1 r s hrs, dotProduct_add, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      linear_combination v * hrs
    change c ⬝ᵥ (x₀ + (r • (p₁.1 : Fin n → ℝ) + s • (p₂.1 : Fin n → ℝ))) - v <
      r * p₁.2 + s * p₂.2
    rw [hcomb]
    rcases eq_or_lt_of_le hr with rfl | hr'
    · simpa [show s = 1 by linarith] using hp₂.2
    · rcases eq_or_lt_of_le hs with rfl | hs'
      · simpa [show r = 1 by linarith] using hp₁.2
      · exact add_lt_add (mul_lt_mul_of_pos_left hp₁.2 hr') (mul_lt_mul_of_pos_left hp₂.2 hs')
  have hS₂_conv : Convex ℝ S₂ := fun p₁ hp₁ p₂ hp₂ r s hr hs hrs ↦ by
    refine ⟨fun i ↦ ?_, by change r * p₁.2 + s * p₂.2 ≤ 0; nlinarith [hp₁.2, hp₂.2]⟩
    change b i ≤ (A *ᵥ (x₀ + (r • (p₁.1 : Fin n → ℝ) + s • (p₂.1 : Fin n → ℝ)))) i
    rw [hcomb_pt p₁.1 p₂.1 r s hrs, mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc
      b i = r * b i + s * b i := by linear_combination -(b i) * hrs
      _ ≤ r * (A *ᵥ (x₀ + (p₁.1 : Fin n → ℝ))) i +
          s * (A *ᵥ (x₀ + (p₂.1 : Fin n → ℝ))) i :=
        add_le_add (mul_le_mul_of_nonneg_left (hp₁.1 i) hr)
          (mul_le_mul_of_nonneg_left (hp₂.1 i) hs)
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
    have hle := hv_le _ (mem_geoffrionFeasible_iff.mpr ⟨intrinsicInterior_subset hp₁.1, hp₂.1⟩)
    linarith [hp₁.2, hp₂.2]
  obtain ⟨f, α, hf₁, hf₂⟩ := geometric_hahn_banach_open hS₁_conv hS₁_open hS₂_conv hdisj
  let g : V →ₗ[ℝ] ℝ := f.toLinearMap.comp (LinearMap.inl ℝ V ℝ)
  let τ : ℝ := f (0, 1)
  have hf_decomp : ∀ (d : V) (t : ℝ), f (d, t) = g d + τ * t := by
    intro d t
    have hdt : (d, t) = (d, (0 : ℝ)) + t • ((0 : V), (1 : ℝ)) := by ext <;> simp
    rw [hdt, map_add, map_smul, smul_eq_mul]
    simp [g, τ, mul_comm]
  have hα_nonpos : α ≤ 0 := by
    have h := hf₂ ((0 : V), (0 : ℝ)) ⟨by simpa using hx₀_feas, le_rfl⟩
    rw [hf_decomp, map_zero, mul_zero, add_zero] at h
    exact h
  have hτ_neg : τ < 0 := by
    by_contra hτ
    push Not at hτ
    rcases eq_or_lt_of_le hτ with h0 | hpos
    · have hlt := hf₁ ((0 : V), c ⬝ᵥ x₀ - v + 1) ⟨h0_U₀, by simp⟩
      rw [hf_decomp, map_zero, ← h0] at hlt
      linarith
    · let t : ℝ := max (c ⬝ᵥ x₀ - v + 1) 1
      have ht_gt : c ⬝ᵥ x₀ - v < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hlt := hf₁ ((0 : V), t) ⟨h0_U₀, by simpa using ht_gt⟩
      rw [hf_decomp, map_zero, zero_add] at hlt
      have hmul : 0 < τ * t := mul_pos hpos ht_pos
      linarith
  let s : ℝ := -τ
  have hs_pos : 0 < s := by linarith
  let g' : V →ₗ[ℝ] ℝ := s⁻¹ • g
  let α' : ℝ := α / s
  have hU₀_ineq : ∀ d ∈ U₀, v - α' ≤ c ⬝ᵥ (x₀ + (d : Fin n → ℝ)) - g' d := by
    intro d hd
    have hle : g d - α ≤ (c ⬝ᵥ (x₀ + (d : Fin n → ℝ)) - v) * s := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let t : ℝ := c ⬝ᵥ (x₀ + (d : Fin n → ℝ)) - v + ε / s
      have ht : c ⬝ᵥ (x₀ + (d : Fin n → ℝ)) - v < t := by
        have : 0 < ε / s := div_pos hε hs_pos
        linarith
      have hlt := hf₁ (d, t) ⟨hd, ht⟩
      rw [hf_decomp] at hlt
      have hmul : s * t = (c ⬝ᵥ (x₀ + (d : Fin n → ℝ)) - v) * s + ε := by
        dsimp [t]
        field_simp [hs_pos.ne']
      have hτt : τ * t = -(s * t) := by dsimp [s]; ring
      linarith
    have hg' : g' d = g d / s := by simp [g', div_eq_inv_mul]
    rw [hg']
    have hdiv := (div_le_iff₀ hs_pos).mpr hle
    dsimp [α']
    linarith [show (g d - α) / s = g d / s - α / s by ring]
  obtain ⟨w, hw⟩ := exists_dotProduct_eq_on_submodule V g'
  have hri_bound :
      intrinsicInterior ℝ C ⊆ {y : Fin n → ℝ | v - α' ≤ c ⬝ᵥ y - w ⬝ᵥ (y - x₀)} := by
    intro y hy
    have hy_L : y ∈ L := subset_affineSpan ℝ C (intrinsicInterior_subset hy)
    have hsub_V : y - x₀ ∈ V := by
      rw [← hdir, ← vsub_eq_sub]
      exact AffineSubspace.vsub_mem_direction hy_L hx₀_L
    let d : V := ⟨y - x₀, hsub_V⟩
    have hd_eq : x₀ + (d : Fin n → ℝ) = y := by dsimp [d]; abel
    have hd_U₀ : d ∈ U₀ := by
      change x₀ + (d : Fin n → ℝ) ∈ intrinsicInterior ℝ C
      rwa [hd_eq]
    have h := hU₀_ineq d hd_U₀
    rw [hd_eq, ← hw d] at h
    exact h
  have hcl_bound : ∀ x ∈ closure C, v - α' ≤ c ⬝ᵥ x - w ⬝ᵥ (x - x₀) := by
    have hclosed : IsClosed {y : Fin n → ℝ | v - α' ≤ c ⬝ᵥ y - w ⬝ᵥ (y - x₀)} := by
      have hcont : Continuous (fun y : Fin n → ℝ ↦ c ⬝ᵥ y - w ⬝ᵥ (y - x₀)) :=
        (continuous_const.dotProduct continuous_id).sub
          (continuous_const.dotProduct (continuous_id.sub continuous_const))
      exact isClosed_le continuous_const hcont
    have hcl_eq : closure (intrinsicInterior ℝ C) = closure C :=
      (convex_convexHull ℝ X).closure_intrinsicInterior_eq_closure
    intro x hx
    rw [← hcl_eq] at hx
    exact closure_minimal hri_bound hclosed hx
  have hV_bound : ∀ d : Fin n → ℝ, d ∈ V → b ≤ A *ᵥ (x₀ + d) → α' ≤ w ⬝ᵥ d := by
    intro d hdV hAx
    let d' : V := ⟨d, hdV⟩
    have hle := hf₂ (d', (0 : ℝ)) ⟨hAx, le_rfl⟩
    rw [hf_decomp, mul_zero, add_zero] at hle
    have hwd : w ⬝ᵥ d = g d' / s := by rw [hw d']; simp [g', div_eq_inv_mul]
    rw [hwd]
    exact (div_le_div_iff_of_pos_right hs_pos).mpr hle
  obtain ⟨lam, hlam_nonneg, hlam_V, hlam_rhs⟩ :=
    exists_multiplier_of_slater_subspace hx₀_feas V w α' hV_bound
  have hdual_ge : (v : EReal) ≤ dualFun A b c X lam := by
    rw [dualFun_def]
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [EReal.coe_le_coe_iff]
    have hx_C : x ∈ C := subset_convexHull ℝ X hx
    have hx_L : x ∈ L := subset_affineSpan ℝ C hx_C
    have hsub_V : x - x₀ ∈ V := by
      rw [← hdir, ← vsub_eq_sub]
      exact AffineSubspace.vsub_mem_direction hx_L hx₀_L
    have h1x := hcl_bound x (subset_closure hx_C)
    have h2x := hlam_V (x - x₀) hsub_V
    have h3x :
        c ⬝ᵥ x + lam ⬝ᵥ (b - A *ᵥ x) =
          (c ⬝ᵥ x - lam ⬝ᵥ (A *ᵥ (x - x₀))) - lam ⬝ᵥ (A *ᵥ x₀ - b) := by
      rw [mulVec_sub, dotProduct_sub, dotProduct_sub, dotProduct_sub]
      ring
    rw [h3x, ← h2x]
    linarith
  have hge : (v : EReal) ≤ lagrangianVal A b c X := by
    rw [lagrangianVal_def]
    exact hdual_ge.trans (le_sSup ⟨lam, hlam_nonneg, rfl⟩)
  exact ⟨le_antisymm h1 (h2.trans hge), le_antisymm h2 (hge.trans h1)⟩

end Slater

section LocallyPolyhedral

variable {m n : ℕ}

/-- Every polyhedron $\{x \in \mathbb{R}^n \mid D x \ge e\}$ is locally polyhedral. -/
theorem isLocallyPolyhedral_of_halfspace
    {k : ℕ} (D : Matrix (Fin k) (Fin n) ℝ) (e : Fin k → ℝ) :
    IsLocallyPolyhedral {x : Fin n → ℝ | e ≤ D *ᵥ x} := by
  rw [isLocallyPolyhedral_iff]
  intro l u
  let M : Matrix (Fin k ⊕ Fin n ⊕ Fin n) (Fin n) ℝ :=
    Matrix.of fun row j ↦ match row with
      | Sum.inl i => -D i j
      | Sum.inr (Sum.inl r) => if r = j then -1 else 0
      | Sum.inr (Sum.inr r) => if r = j then 1 else 0
  let d : (Fin k ⊕ Fin n ⊕ Fin n) → ℝ := fun row ↦ match row with
    | Sum.inl i => -e i
    | Sum.inr (Sum.inl r) => -l r
    | Sum.inr (Sum.inr r) => u r
  have hM_inl : ∀ (x : Fin n → ℝ) (i : Fin k), (M *ᵥ x) (Sum.inl i) = -(D *ᵥ x) i := by
    intro x i
    simp [M, mulVec, dotProduct]
  have hM_inr1 : ∀ (x : Fin n → ℝ) (r : Fin n), (M *ᵥ x) (Sum.inr (Sum.inl r)) = -x r := by
    intro x r
    simp [M, mulVec, dotProduct]
  have hM_inr2 : ∀ (x : Fin n → ℝ) (r : Fin n), (M *ᵥ x) (Sum.inr (Sum.inr r)) = x r := by
    intro x r
    simp [M, mulVec, dotProduct]
  have hset :
      {x : Fin n → ℝ | e ≤ D *ᵥ x} ∩ Set.Icc l u = M.halfspacePolyhedron d := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc,
      Matrix.mem_halfspacePolyhedron_iff]
    constructor
    · rintro ⟨hDx, hlx, hxu⟩ (i | r | r)
      · rw [hM_inl]
        change -(D *ᵥ x) i ≤ -e i
        linarith [hDx i]
      · rw [hM_inr1]
        change -x r ≤ -l r
        linarith [hlx r]
      · rw [hM_inr2]
        exact hxu r
    · intro hMx
      refine ⟨fun i ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
      · have hi : -(D *ᵥ x) i ≤ -e i := hM_inl x i ▸ hMx (Sum.inl i)
        linarith
      · have hr : -x r ≤ -l r := hM_inr1 x r ▸ hMx (Sum.inr (Sum.inl r))
        linarith
      · exact hM_inr2 x r ▸ hMx (Sum.inr (Sum.inr r))
  have hrec : M.halfspacePolyhedron 0 = {0} := by
    ext v
    simp only [Matrix.mem_halfspacePolyhedron_iff, Set.mem_singleton_iff]
    constructor
    · intro hv
      ext r
      have h1 : -v r ≤ 0 := hM_inr1 v r ▸ hv (Sum.inr (Sum.inl r))
      have h2 : v r ≤ 0 := hM_inr2 v r ▸ hv (Sum.inr (Sum.inr r))
      simp only [Pi.zero_apply]
      linarith
    · rintro rfl
      simp
  rw [hset, Convex.isPolytope_iff]
  rcases (M.halfspacePolyhedron d).eq_empty_or_nonempty with hemp | hne
  · refine ⟨∅, ?_⟩
    rw [hemp, Finset.coe_empty, convexHull_empty]
  · open scoped Pointwise in
    obtain ⟨V, _, _, hV⟩ :=
      Optimization.exists_finset_conv_add_recession_of_halfspacePolyhedron M d hne
    open scoped Pointwise in
    refine ⟨V, ?_⟩
    simp [hV, hrec]

/-- If $\overline{\mathrm{conv}}(X)$ is locally polyhedral and the closed convex-hull relaxation
admits an optimal solution, then strong Lagrangian duality holds: $v^L = \bar v^\star$. -/
theorem geoffrion_of_locallyPolyhedral
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (X : Set (Fin n → ℝ))
    (hloc : IsLocallyPolyhedral (closure (convexHull ℝ X)))
    (hopt : ∃ xStar : Fin n → ℝ, IsClosedGeoffrionOptimal A b c X xStar) :
    lagrangianVal A b c X = closedGeoffrionVal A b c X := by
  obtain ⟨xStar, hxStar⟩ := hopt
  obtain ⟨hxStar_feas, hxStar_min⟩ := isClosedGeoffrionOptimal_iff.mp hxStar
  obtain ⟨hxStar_cl, hxStar_A⟩ := mem_closedGeoffrionFeasible_iff.mp hxStar_feas
  have hval : ((c ⬝ᵥ xStar : ℝ) : EReal) = closedGeoffrionVal A b c X :=
    (isClosedGeoffrionOptimal_iff_closedGeoffrionVal_eq.mp hxStar).2
  let l : Fin n → ℝ := fun j ↦ xStar j - 1
  let u : Fin n → ℝ := fun j ↦ xStar j + 1
  let Q : Set (Fin n → ℝ) := Set.Icc l u
  have hxStar_Q : xStar ∈ Q := ⟨fun j ↦ by simp [l], fun j ↦ by simp [u]⟩
  obtain ⟨k, D, e, hDe⟩ :=
    exists_matrix_ge_of_isPolytope (isLocallyPolyhedral_iff.mp hloc l u)
  have hmem_De : ∀ x : Fin n → ℝ, e ≤ D *ᵥ x ↔ x ∈ closure (convexHull ℝ X) ∩ Q := by
    intro x
    change x ∈ {y : Fin n → ℝ | e ≤ D *ᵥ y} ↔ x ∈ closure (convexHull ℝ X) ∩ Q
    rw [← hDe]
  have hxStar_De : e ≤ D *ᵥ xStar := (hmem_De xStar).mpr ⟨hxStar_cl, hxStar_Q⟩
  have hne : ∃ x : Fin n → ℝ, b ≤ A *ᵥ x ∧ e ≤ D *ᵥ x := ⟨xStar, hxStar_A, hxStar_De⟩
  have hvalid : ∀ x : Fin n → ℝ, b ≤ A *ᵥ x → e ≤ D *ᵥ x → c ⬝ᵥ xStar ≤ c ⬝ᵥ x := by
    intro x hAx hDx
    exact hxStar_min x (mem_closedGeoffrionFeasible_iff.mpr ⟨((hmem_De x).mp hDx).1, hAx⟩)
  obtain ⟨lam, mu, hlam_nonneg, hmu_nonneg, hdual_eq, hdual_val⟩ :=
    farkas_two_systems_ge hne hvalid
  have hslack_A : lam ⬝ᵥ b ≤ lam ⬝ᵥ (A *ᵥ xStar) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hxStar_A i) (hlam_nonneg i)
  have hslack_D : mu ⬝ᵥ e ≤ mu ⬝ᵥ (D *ᵥ xStar) :=
    Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hxStar_De r) (hmu_nonneg r)
  have hcxStar :
      c ⬝ᵥ xStar = lam ⬝ᵥ (A *ᵥ xStar) + mu ⬝ᵥ (D *ᵥ xStar) := by
    rw [← hdual_eq, add_dotProduct, mulVec_transpose, dotProduct_mulVec,
      mulVec_transpose, dotProduct_mulVec]
  have hmu_eq : mu ⬝ᵥ (D *ᵥ xStar) = mu ⬝ᵥ e := by linarith
  have hcomp : ∀ r : Fin k, 0 < mu r → (D *ᵥ xStar) r = e r := by
    have hsum : ∑ r : Fin k, mu r * ((D *ᵥ xStar) r - e r) = 0 := by
      have hsub : ∑ r : Fin k, mu r * ((D *ᵥ xStar) r - e r) =
          mu ⬝ᵥ (D *ᵥ xStar) - mu ⬝ᵥ e := by
        simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
      linarith
    have hnonneg : ∀ r ∈ (Finset.univ : Finset (Fin k)),
        0 ≤ mu r * ((D *ᵥ xStar) r - e r) := fun r _ ↦
      mul_nonneg (hmu_nonneg r) (sub_nonneg.mpr (hxStar_De r))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
    intro r hr
    rcases mul_eq_zero.mp (hall r (Finset.mem_univ r)) with hmu0 | hdiff0 <;> linarith
  have hactive_valid :
      ∀ x ∈ closure (convexHull ℝ X), ∀ r : Fin k, (D *ᵥ xStar) r = e r → e r ≤ (D *ᵥ x) r := by
    intro x hx r hr
    let B : ℝ := ∑ j : Fin n, |x j - xStar j|
    have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    let t : ℝ := 1 / (B + 1)
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 := by
      dsimp [t]
      rw [div_le_one (by linarith)]
      linarith
    let xt : Fin n → ℝ := (1 - t) • xStar + t • x
    have hxt_cl : xt ∈ closure (convexHull ℝ X) :=
      (convex_convexHull ℝ X).closure hxStar_cl hx (by linarith) ht_pos.le (by ring)
    have hxt_Q : xt ∈ Q := by
      have habs : ∀ j : Fin n, |xt j - xStar j| ≤ 1 := by
        intro j
        have hdiff : xt j - xStar j = t * (x j - xStar j) := by dsimp [xt]; ring
        rw [hdiff, abs_mul, abs_of_pos ht_pos]
        have hle_B : |x j - xStar j| ≤ B :=
          Finset.single_le_sum (f := fun i : Fin n ↦ |x i - xStar i|)
            (fun i _ ↦ abs_nonneg _) (Finset.mem_univ j)
        have h1 : t * |x j - xStar j| ≤ t * B := mul_le_mul_of_nonneg_left hle_B ht_pos.le
        have h2 : t * B ≤ 1 := by
          dsimp [t]
          rw [one_div_mul_eq_div, div_le_one (by linarith)]
          linarith
        exact h1.trans h2
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · have hj := (abs_le.mp (habs j)).1; dsimp [l]; linarith
      · have hj := (abs_le.mp (habs j)).2; dsimp [u]; linarith
    have hxt_De : e ≤ D *ᵥ xt := (hmem_De xt).mpr ⟨hxt_cl, hxt_Q⟩
    have hrow : (D *ᵥ xt) r = (1 - t) * e r + t * (D *ᵥ x) r := by
      dsimp [xt]
      rw [mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, hr]
    have hineq : e r ≤ (1 - t) * e r + t * (D *ᵥ x) r := hrow ▸ hxt_De r
    exact le_of_mul_le_mul_left (by linarith : t * e r ≤ t * (D *ᵥ x) r) ht_pos
  have hdual_ge : closedGeoffrionVal A b c X ≤ dualFun A b c X lam := by
    rw [← hval, dualFun_def]
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [EReal.coe_le_coe_iff]
    have hx_cl : x ∈ closure (convexHull ℝ X) := subset_closure (subset_convexHull ℝ X hx)
    have hmu_x : mu ⬝ᵥ e ≤ mu ⬝ᵥ (D *ᵥ x) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rcases eq_or_lt_of_le (hmu_nonneg r) with h0 | hpos
      · simp [← h0]
      · exact mul_le_mul_of_nonneg_left (hactive_valid x hx_cl r (hcomp r hpos)) hpos.le
    have hobj :
        c ⬝ᵥ x + lam ⬝ᵥ (b - A *ᵥ x) = lam ⬝ᵥ b + mu ⬝ᵥ (D *ᵥ x) := by
      rw [← hdual_eq, add_dotProduct, dotProduct_sub, mulVec_transpose, dotProduct_mulVec,
        mulVec_transpose, dotProduct_mulVec]
      ring
    rw [hobj]
    linarith
  have hge : closedGeoffrionVal A b c X ≤ lagrangianVal A b c X := by
    rw [lagrangianVal_def]
    exact hdual_ge.trans (le_sSup ⟨lam, hlam_nonneg, rfl⟩)
  exact le_antisymm (lagrangianVal_le_closedGeoffrionVal A b c X) hge

end LocallyPolyhedral

section ClassicalGeoffrion

variable {m n : ℕ}

/-- Whenever $\mathrm{conv}(X)$ is a polyhedron and the master program is feasible, strong
Lagrangian duality holds for both convex-hull relaxations: $v^L = \bar v^\star = v^\star$. -/
theorem geoffrion_of_polyhedral_convexHull
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (X : Set (Fin n → ℝ))
    (hpoly : ∃ (k : ℕ) (D : Matrix (Fin k) (Fin n) ℝ) (e : Fin k → ℝ),
      convexHull ℝ X = {x : Fin n → ℝ | e ≤ D *ᵥ x})
    (hfeas : (masterFeasible A b X).Nonempty) :
    lagrangianVal A b c X = closedGeoffrionVal A b c X ∧
      closedGeoffrionVal A b c X = geoffrionVal A b c X := by
  obtain ⟨k, D, e, hDe⟩ := hpoly
  have hgeof_ne : (geoffrionFeasible A b X).Nonempty :=
    hfeas.mono (masterFeasible_subset_geoffrionFeasible A b X)
  by_cases hbot : geoffrionVal A b c X = ⊥
  · exact lagrangianVal_eq_closedGeoffrionVal_eq_geoffrionVal_of_eq_bot hbot
  obtain ⟨x₀, hx₀⟩ := hgeof_ne
  obtain ⟨hx₀_C, hx₀_A⟩ := mem_geoffrionFeasible_iff.mp hx₀
  have htop : geoffrionVal A b c X ≠ ⊤ := by
    intro h
    have hle : geoffrionVal A b c X ≤ ((c ⬝ᵥ x₀ : ℝ) : EReal) := by
      rw [geoffrionVal_def]
      exact sInf_le ⟨x₀, hx₀, rfl⟩
    rw [h] at hle
    exact EReal.coe_ne_top _ (top_le_iff.mp hle)
  have h1 := lagrangianVal_le_closedGeoffrionVal A b c X
  have h2 := closedGeoffrionVal_le_geoffrionVal A b c X
  lift geoffrionVal A b c X to ℝ using ⟨htop, hbot⟩ with v hv
  have hne : ∃ x : Fin n → ℝ, b ≤ A *ᵥ x ∧ e ≤ D *ᵥ x :=
    ⟨x₀, hx₀_A, by rw [hDe] at hx₀_C; exact hx₀_C⟩
  have hvalid : ∀ x : Fin n → ℝ, b ≤ A *ᵥ x → e ≤ D *ᵥ x → v ≤ c ⬝ᵥ x := by
    intro x hAx hDx
    have hx : x ∈ geoffrionFeasible A b X :=
      mem_geoffrionFeasible_iff.mpr ⟨by rw [hDe]; exact hDx, hAx⟩
    have hle : (v : EReal) ≤ ((c ⬝ᵥ x : ℝ) : EReal) := by
      rw [hv, geoffrionVal_def]
      exact sInf_le ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp hle
  obtain ⟨lam, mu, hlam_nonneg, hmu_nonneg, hdual_eq, hdual_val⟩ :=
    farkas_two_systems_ge hne hvalid
  have hdual_ge : (v : EReal) ≤ dualFun A b c X lam := by
    rw [dualFun_def]
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [EReal.coe_le_coe_iff]
    have hDx : e ≤ D *ᵥ x := by
      have hxC : x ∈ convexHull ℝ X := subset_convexHull ℝ X hx
      rw [hDe] at hxC
      exact hxC
    have hmu_x : mu ⬝ᵥ e ≤ mu ⬝ᵥ (D *ᵥ x) :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hDx r) (hmu_nonneg r)
    have hobj :
        c ⬝ᵥ x + lam ⬝ᵥ (b - A *ᵥ x) = lam ⬝ᵥ b + mu ⬝ᵥ (D *ᵥ x) := by
      rw [← hdual_eq, add_dotProduct, dotProduct_sub, mulVec_transpose, dotProduct_mulVec,
        mulVec_transpose, dotProduct_mulVec]
      ring
    rw [hobj]
    linarith
  have hge : (v : EReal) ≤ lagrangianVal A b c X := by
    rw [lagrangianVal_def]
    exact hdual_ge.trans (le_sSup ⟨lam, hlam_nonneg, rfl⟩)
  exact ⟨le_antisymm h1 (h2.trans hge), le_antisymm h2 (hge.trans h1)⟩

/-- Classical Geoffrion's theorem for a finite set $X$: if the master program is feasible, then
$v^L = \bar v^\star = v^\star$. -/
theorem geoffrion_classical_of_finite
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (X : Set (Fin n → ℝ))
    (hfin : X.Finite)
    (hfeas : (masterFeasible A b X).Nonempty) :
    lagrangianVal A b c X = closedGeoffrionVal A b c X ∧
      closedGeoffrionVal A b c X = geoffrionVal A b c X := by
  have hpoly : Convex.IsPolytope (convexHull ℝ X) :=
    Convex.isPolytope_iff.mpr ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]⟩
  exact geoffrion_of_polyhedral_convexHull A b c X (exists_matrix_ge_of_isPolytope hpoly) hfeas

/-- Classical Geoffrion's theorem for the integer points of a rational polyhedron $P$: if the
master program is feasible, then $v^L = \bar v^\star = v^\star$. -/
theorem geoffrion_classical_of_rationalPolyhedron
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (X P : Set (Fin n → ℝ))
    (hP : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin n)) P)
    (hX : X = P ∩ intPoints (Fin n))
    (hfeas : (masterFeasible A b X).Nonempty) :
    lagrangianVal A b c X = closedGeoffrionVal A b c X ∧
      closedGeoffrionVal A b c X = geoffrionVal A b c X := by
  have hih : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin n)) (integerHull P) :=
    isRationalPolyhedron_integerHull hP
  obtain ⟨k, M, d, hMd⟩ := isRationalPolyhedron_iff_exists_rat_matrix.mp hih
  have hpoly :
      ∃ (k : ℕ) (D : Matrix (Fin k) (Fin n) ℝ) (e : Fin k → ℝ),
        convexHull ℝ X = {x : Fin n → ℝ | e ≤ D *ᵥ x} := by
    refine ⟨k, -(M.map (Rat.cast : ℚ → ℝ)), -(fun i ↦ (d i : ℝ)), ?_⟩
    rw [hX, ← integerHull_def, hMd]
    ext x
    simp only [Matrix.mem_halfspacePolyhedron_iff, Set.mem_ofPred_eq, neg_mulVec]
    constructor
    · intro hx i; exact neg_le_neg (hx i)
    · intro hx i; exact le_of_neg_le_neg (hx i)
  exact geoffrion_of_polyhedral_convexHull A b c X hpoly hfeas

/-- Classical Geoffrion's theorem: if $X$ is finite or formed by the integer points of a rational
polyhedron, and the master program is feasible, then $v^L = \bar v^\star = v^\star$. -/
theorem geoffrion_classical
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (X : Set (Fin n → ℝ))
    (hX : X.Finite ∨ ∃ P : Set (Fin n → ℝ),
      TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin n)) P ∧
        X = P ∩ intPoints (Fin n))
    (hfeas : (masterFeasible A b X).Nonempty) :
    lagrangianVal A b c X = closedGeoffrionVal A b c X ∧
      closedGeoffrionVal A b c X = geoffrionVal A b c X := by
  rcases hX with hfin | ⟨P, hP, hXP⟩
  · exact geoffrion_classical_of_finite A b c X hfin hfeas
  · exact geoffrion_classical_of_rationalPolyhedron A b c X P hP hXP hfeas

end ClassicalGeoffrion

end Papers.arxiv_2510_10966
