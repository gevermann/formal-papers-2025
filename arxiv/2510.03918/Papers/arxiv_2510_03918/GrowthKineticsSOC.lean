module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua A. Taylor, "Convex Pollution Control
   of Wastewater Treatment Systems", arXiv:2510.03918, https://arxiv.org/abs/2510.03918.
   Original paper copyright (c) 2025 Joshua A. Taylor, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import PaperLib.Optimization.Conic.SecondOrderCone

/-!
# Microbial Growth Kinetics and Second-Order Cone Relaxations

This module formalizes the convex hypograph relaxation and exact Lorentz second-order cone
representations of microbial growth kinetics in biochemical wastewater treatment processes:

1. **General concave growth-kinetics hypograph relaxation**: the nonnegative orthant
   `Papers.arxiv_2510_03918.nonnegOrthantSet`, the exact kinetics graph constraint set
   `Papers.arxiv_2510_03918.exactKineticsSet`, and its hypograph relaxation
   `Papers.arxiv_2510_03918.relaxedKineticsSet`, together with inclusion, strict-relaxation
   witnesses, convexity for coordinatewise concave kinetics, and closedness for continuous
   kinetics on the nonnegative orthant.
2. **Secant linear underestimators**: `Papers.arxiv_2510_03918.secantUnderestimator` and the
   secant-tightened hypograph `Papers.arxiv_2510_03918.secantRelaxedHypograph` over a substrate
   interval `[sMin, sMax]`, proving valid underestimation on concave curves, preservation of the
   entire exact growth curve, convexity, closedness, and nonnegativity of feasible rates.
3. **Contois kinetics and exact 3D Lorentz cone reformulation**:
   `Papers.arxiv_2510_03918.contoisRate`, `Papers.arxiv_2510_03918.contoisSocVec`, and the
   continuous linear map `Papers.arxiv_2510_03918.contoisSocLinearMap`, proving the exact
   equivalence `T ≤ contoisRate μ kC S X ↔ contoisSocVec μ kC S X T ∈ secondOrderCone (ℝ³)` for
   `0 < μ`, `0 < kC`, `0 ≤ S`, and `0 ≤ X`, deducing hypograph convexity, closedness, and joint
   concavity of `contoisRate` via the Lorentz cone preimage, and establishing sharpness
   counterexamples when `μ < 0`, `kC ≤ 0`, `S < 0`, or `X < 0`.
4. **Monod kinetics with constant biomass and non-concavity of two-variable Monod**:
   `Papers.arxiv_2510_03918.monodRate`, `Papers.arxiv_2510_03918.monodTwoVar`,
   `Papers.arxiv_2510_03918.monodSocVec`, and the affine map
   `Papers.arxiv_2510_03918.monodSocAffineMap`, proving the exact Lorentz cone equivalence for
   `0 < μ`, `0 < kM`, `0 ≤ Xbar`, and `0 ≤ S`, hypograph convexity/closedness and concavity of
   single-substrate Monod kinetics, strict midpoint failure of joint concavity for unfixed
   two-variable Monod kinetics on `ℝ²₊`, and the secant-underestimated second-order cone feasible
   set `Papers.arxiv_2510_03918.monodSecantSocSet`.

## Main declarations

- `Papers.arxiv_2510_03918.nonnegOrthantSet`, `Papers.arxiv_2510_03918.exactKineticsSet`,
  `Papers.arxiv_2510_03918.relaxedKineticsSet`,
  `Papers.arxiv_2510_03918.exactKineticsSet_subset_relaxedKineticsSet`,
  `Papers.arxiv_2510_03918.exists_mem_relaxedKineticsSet_not_mem_exact`,
  `Papers.arxiv_2510_03918.convex_relaxedKineticsSet`,
  `Papers.arxiv_2510_03918.isClosed_relaxedKineticsSet`.
- `Papers.arxiv_2510_03918.secantUnderestimator`,
  `Papers.arxiv_2510_03918.secantUnderestimator_le_of_concaveOn`,
  `Papers.arxiv_2510_03918.secantRelaxedHypograph`,
  `Papers.arxiv_2510_03918.exact_mem_secant_underestimated_hypograph`,
  `Papers.arxiv_2510_03918.convex_secantRelaxedHypograph`,
  `Papers.arxiv_2510_03918.isClosed_secantRelaxedHypograph`.
- `Papers.arxiv_2510_03918.contoisRate`, `Papers.arxiv_2510_03918.contoisSocVec`,
  `Papers.arxiv_2510_03918.contoisSocLinearMap`,
  `Papers.arxiv_2510_03918.contois_le_iff_mem_secondOrderCone`,
  `Papers.arxiv_2510_03918.convex_contoisHypograph`,
  `Papers.arxiv_2510_03918.isClosed_contoisHypograph`,
  `Papers.arxiv_2510_03918.concaveOn_contoisRate`,
  `Papers.arxiv_2510_03918.exists_not_contois_soc_of_mu_neg`,
  `Papers.arxiv_2510_03918.exists_not_contois_soc_of_kC_neg`,
  `Papers.arxiv_2510_03918.not_contois_soc_of_S_neg`,
  `Papers.arxiv_2510_03918.not_contois_soc_of_X_neg`.
- `Papers.arxiv_2510_03918.monodRate`, `Papers.arxiv_2510_03918.monodTwoVar`,
  `Papers.arxiv_2510_03918.monodSocVec`, `Papers.arxiv_2510_03918.monodSocAffineMap`,
  `Papers.arxiv_2510_03918.monod_le_iff_mem_secondOrderCone`,
  `Papers.arxiv_2510_03918.convex_monodHypograph`,
  `Papers.arxiv_2510_03918.isClosed_monodHypograph`,
  `Papers.arxiv_2510_03918.concaveOn_monodRate`,
  `Papers.arxiv_2510_03918.not_concaveOn_monodTwoVar`,
  `Papers.arxiv_2510_03918.monodSecantSocSet`,
  `Papers.arxiv_2510_03918.monodSecantSocSet_eq_secantRelaxedHypograph`.

## Source correspondence

Formalizes Section 3.1.1 (with biochemical state/reaction domains from Section 2.2) of
`PollutionControlTCST.tex`:
- `\label{sec:bio}`, `\label{eq:TphiR}`:
  `Papers.arxiv_2510_03918.nonnegOrthantSet`, `Papers.arxiv_2510_03918.exactKineticsSet`,
  `Papers.arxiv_2510_03918.relaxedKineticsSet`,
  `Papers.arxiv_2510_03918.exactKineticsSet_subset_relaxedKineticsSet`,
  `Papers.arxiv_2510_03918.exists_mem_relaxedKineticsSet_not_mem_exact`,
  `Papers.arxiv_2510_03918.convex_relaxedKineticsSet`,
  `Papers.arxiv_2510_03918.isClosed_relaxedKineticsSet`.
- `\label{fig:relaxationMonodunder}` (and linear underestimator discussion in
  `\label{sec:socapprox}`): `Papers.arxiv_2510_03918.secantUnderestimator`,
  `Papers.arxiv_2510_03918.secantUnderestimator_le_of_concaveOn`,
  `Papers.arxiv_2510_03918.secantRelaxedHypograph`,
  `Papers.arxiv_2510_03918.exact_mem_secant_underestimated_hypograph`,
  `Papers.arxiv_2510_03918.secantUnderestimator_monodRate_le`,
  `Papers.arxiv_2510_03918.monodSecantSocSet`,
  `Papers.arxiv_2510_03918.monodSecantSocSet_eq_secantRelaxedHypograph`,
  `Papers.arxiv_2510_03918.exact_mem_monodSecantSocSet`.
- `\label{ex:contois}`, `\label{eq:SOCC}`: `Papers.arxiv_2510_03918.contoisRate`,
  `Papers.arxiv_2510_03918.contoisSocVec`, `Papers.arxiv_2510_03918.contoisSocLinearMap`,
  `Papers.arxiv_2510_03918.contois_le_iff_mem_secondOrderCone`,
  `Papers.arxiv_2510_03918.convex_contoisHypograph`,
  `Papers.arxiv_2510_03918.isClosed_contoisHypograph`,
  `Papers.arxiv_2510_03918.concaveOn_contoisRate`,
  `Papers.arxiv_2510_03918.exists_not_contois_soc_of_mu_neg`,
  `Papers.arxiv_2510_03918.exists_not_contois_soc_of_kC_neg`,
  `Papers.arxiv_2510_03918.not_contois_soc_of_S_neg`,
  `Papers.arxiv_2510_03918.not_contois_soc_of_X_neg`.
- `\label{ex:monod}`, `\label{eq:SOCM}`: `Papers.arxiv_2510_03918.monodRate`,
  `Papers.arxiv_2510_03918.monodTwoVar`, `Papers.arxiv_2510_03918.monodSocVec`,
  `Papers.arxiv_2510_03918.monodSocAffineMap`,
  `Papers.arxiv_2510_03918.monod_le_iff_mem_secondOrderCone`,
  `Papers.arxiv_2510_03918.convex_monodHypograph`,
  `Papers.arxiv_2510_03918.isClosed_monodHypograph`,
  `Papers.arxiv_2510_03918.concaveOn_monodRate`,
  `Papers.arxiv_2510_03918.not_concaveOn_monodTwoVar`.
  (Note: `contois_le_iff_mem_secondOrderCone` and `monod_le_iff_mem_secondOrderCone` make the
  standing physical parameter positivity `0 < μ`, `0 < kC`/`kM` and concentration
  nonnegativity `0 ≤ S`, `0 ≤ X`/`Xbar` explicit, with continuous extension `0` at `(0, 0)`.)

## Formalization Notes

- The prose openings of `\label{ex:contois}` and `\label{ex:monod}` cite equality label
  `eq:Tphi` when displaying the relaxed inequality `T ≤ φ(ξ)` (`eq:TphiR`).
-/

@[expose] public section

namespace Papers.arxiv_2510_03918

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

private lemma vec3_apply_zero (a b c : ℝ) :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 0 = a := rfl

private lemma vec3_apply_one (a b c : ℝ) :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 1 = b := rfl

private lemma vec3_apply_two (a b c : ℝ) :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 2 = c := rfl

private lemma vec3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h₀ : u 0 = v 0) (h₁ : u 1 = v 1) (h₂ : u 2 = v 2) : u = v := by
  ext i
  fin_cases i
  exacts [h₀, h₁, h₂]

private lemma vec3_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    (!₂[a₁, b₁, c₁] : EuclideanSpace ℝ (Fin 3)) + !₂[a₂, b₂, c₂] =
      !₂[a₁ + a₂, b₁ + b₂, c₁ + c₂] :=
  vec3_ext rfl rfl rfl

private lemma vec3_smul (r a b c : ℝ) :
    r • (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) = !₂[r * a, r * b, r * c] :=
  vec3_ext rfl rfl rfl

private lemma vec3_eq_of_eq {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    (!₂[a₁, b₁, c₁] : EuclideanSpace ℝ (Fin 3)) = !₂[a₂, b₂, c₂] := by
  subst ha hb hc; rfl

private lemma norm_sq_fin_three (a b c : ℝ) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-! ### 1. General Concave Growth-Kinetics Hypograph Relaxation -/

section GeneralKinetics

/-- The nonnegative orthant `{x : Fin n → ℝ | ∀ i, 0 ≤ x i}` representing nonnegative substrate,
biomass, or reaction-rate vectors in `ℝⁿ`. -/
def nonnegOrthantSet (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- Definitional equality for `nonnegOrthantSet`. -/
lemma nonnegOrthantSet_def (n : ℕ) : nonnegOrthantSet n = {x | ∀ i, 0 ≤ x i} := rfl

/-- Membership in `nonnegOrthantSet n` means coordinatewise nonnegativity. -/
@[simp, grind =] lemma mem_nonnegOrthantSet_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ nonnegOrthantSet n ↔ ∀ i, 0 ≤ x i := .rfl

/-- The zero vector belongs to `nonnegOrthantSet n`. -/
theorem zero_mem_nonnegOrthantSet (n : ℕ) : (0 : Fin n → ℝ) ∈ nonnegOrthantSet n :=
  fun _ ↦ le_rfl

/-- `nonnegOrthantSet n` is convex over `ℝ`. -/
theorem convex_nonnegOrthantSet (n : ℕ) : Convex ℝ (nonnegOrthantSet n) := by
  intro x hx y hy a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- `nonnegOrthantSet n` is closed in `Fin n → ℝ`. -/
theorem isClosed_nonnegOrthantSet (n : ℕ) : IsClosed (nonnegOrthantSet n) := by
  have heq : nonnegOrthantSet n = ⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i} := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

/-- Exact microbial growth-kinetics constraint set
`{(ξ, T) ∈ ℝᵐ₊ × ℝʳ₊ | T = φ(ξ)}`. -/
def exactKineticsSet {m r : ℕ} (φ : (Fin m → ℝ) → (Fin r → ℝ)) :
    Set ((Fin m → ℝ) × (Fin r → ℝ)) :=
  {p | (∀ j, 0 ≤ p.1 j) ∧ (∀ k, 0 ≤ p.2 k) ∧ p.2 = φ p.1}

/-- Definitional equality for `exactKineticsSet`. -/
lemma exactKineticsSet_def {m r : ℕ} (φ : (Fin m → ℝ) → (Fin r → ℝ)) :
    exactKineticsSet φ = {p | (∀ j, 0 ≤ p.1 j) ∧ (∀ k, 0 ≤ p.2 k) ∧ p.2 = φ p.1} := rfl

/-- Membership characterization for `exactKineticsSet φ`. -/
@[simp, grind =] lemma mem_exactKineticsSet_iff {m r : ℕ} {φ : (Fin m → ℝ) → (Fin r → ℝ)}
    {p : (Fin m → ℝ) × (Fin r → ℝ)} :
    p ∈ exactKineticsSet φ ↔ (∀ j, 0 ≤ p.1 j) ∧ (∀ k, 0 ≤ p.2 k) ∧ p.2 = φ p.1 := .rfl

/-- Hypograph relaxation `{(ξ, T) ∈ ℝᵐ₊ × ℝʳ₊ | ∀ k, Tₖ ≤ φₖ(ξ)}` of the exact growth-kinetics
equality constraint. -/
def relaxedKineticsSet {m r : ℕ} (φ : (Fin m → ℝ) → (Fin r → ℝ)) :
    Set ((Fin m → ℝ) × (Fin r → ℝ)) :=
  {p | (∀ j, 0 ≤ p.1 j) ∧ (∀ k, 0 ≤ p.2 k) ∧ ∀ k, p.2 k ≤ φ p.1 k}

/-- Definitional equality for `relaxedKineticsSet`. -/
lemma relaxedKineticsSet_def {m r : ℕ} (φ : (Fin m → ℝ) → (Fin r → ℝ)) :
    relaxedKineticsSet φ = {p | (∀ j, 0 ≤ p.1 j) ∧ (∀ k, 0 ≤ p.2 k) ∧ ∀ k, p.2 k ≤ φ p.1 k} :=
  rfl

/-- Membership characterization for `relaxedKineticsSet φ`. -/
@[simp, grind =] lemma mem_relaxedKineticsSet_iff {m r : ℕ} {φ : (Fin m → ℝ) → (Fin r → ℝ)}
    {p : (Fin m → ℝ) × (Fin r → ℝ)} :
    p ∈ relaxedKineticsSet φ ↔ (∀ j, 0 ≤ p.1 j) ∧ (∀ k, 0 ≤ p.2 k) ∧ ∀ k, p.2 k ≤ φ p.1 k :=
  .rfl

/-- Every pair `(ξ, T)` feasible for `exactKineticsSet φ` is feasible for `relaxedKineticsSet φ`. -/
theorem exactKineticsSet_subset_relaxedKineticsSet {m r : ℕ}
    (φ : (Fin m → ℝ) → (Fin r → ℝ)) :
    exactKineticsSet φ ⊆ relaxedKineticsSet φ := by
  rintro p ⟨hξ, hT, heq⟩
  exact ⟨hξ, hT, fun k ↦ le_of_eq (congr_fun heq k)⟩

/-- A relaxed pair `p ∈ relaxedKineticsSet φ` belongs to `exactKineticsSet φ` if and only if
`p.2 = φ p.1`. -/
theorem mem_exactKineticsSet_iff_mem_relaxedKineticsSet_and_eq {m r : ℕ}
    {φ : (Fin m → ℝ) → (Fin r → ℝ)} {p : (Fin m → ℝ) × (Fin r → ℝ)} :
    p ∈ exactKineticsSet φ ↔ p ∈ relaxedKineticsSet φ ∧ p.2 = φ p.1 :=
  ⟨fun hp ↦ ⟨exactKineticsSet_subset_relaxedKineticsSet φ hp, hp.2.2⟩,
    fun ⟨hp, heq⟩ ↦ ⟨hp.1, hp.2.1, heq⟩⟩

/-- Strict relaxation witness: whenever some nonnegative state `ξ` yields nonnegative reaction
rates `φ ξ` with at least one strictly positive coordinate `0 < φ ξ k`, the pair `(ξ, 0)` belongs
to `relaxedKineticsSet φ` but not to `exactKineticsSet φ`. -/
theorem exists_mem_relaxedKineticsSet_not_mem_exact {m r : ℕ}
    {φ : (Fin m → ℝ) → (Fin r → ℝ)}
    (hφ : ∃ ξ, (∀ j, 0 ≤ ξ j) ∧ (∀ k, 0 ≤ φ ξ k) ∧ ∃ k, 0 < φ ξ k) :
    ∃ p ∈ relaxedKineticsSet φ, p ∉ exactKineticsSet φ := by
  rcases hφ with ⟨ξ, hξ, hnonneg, k, hpos⟩
  refine ⟨(ξ, 0), ⟨hξ, fun _ ↦ le_rfl, hnonneg⟩, fun hexact ↦ ?_⟩
  have hzero : (0 : ℝ) = φ ξ k := congr_fun hexact.2.2 k
  linarith

/-- Strict inclusion `exactKineticsSet φ ⊂ relaxedKineticsSet φ` whenever `φ` maps
`nonnegOrthantSet m` into `nonnegOrthantSet r` and attains a strictly positive reaction rate on
`nonnegOrthantSet m`. -/
theorem exactKineticsSet_ssubset_relaxedKineticsSet {m r : ℕ}
    {φ : (Fin m → ℝ) → (Fin r → ℝ)}
    (hmaps : ∀ ξ ∈ nonnegOrthantSet m, φ ξ ∈ nonnegOrthantSet r)
    (hpos : ∃ ξ, (∀ j, 0 ≤ ξ j) ∧ ∃ k, 0 < φ ξ k) :
    exactKineticsSet φ ⊂ relaxedKineticsSet φ := by
  rw [Set.ssubset_def]
  refine ⟨exactKineticsSet_subset_relaxedKineticsSet φ, fun hsub ↦ ?_⟩
  rcases hpos with ⟨ξ, hξ, k, hk⟩
  obtain ⟨p, hp_rel, hp_not⟩ :=
    exists_mem_relaxedKineticsSet_not_mem_exact ⟨ξ, hξ, hmaps ξ hξ, k, hk⟩
  exact hp_not (hsub hp_rel)

/-- If every reaction-rate component `ξ ↦ φ ξ k` is concave on `nonnegOrthantSet m`, then
`relaxedKineticsSet φ` is convex over `ℝ`. -/
theorem convex_relaxedKineticsSet {m r : ℕ} {φ : (Fin m → ℝ) → (Fin r → ℝ)}
    (hφ : ∀ k, ConcaveOn ℝ (nonnegOrthantSet m) (fun ξ ↦ φ ξ k)) :
    Convex ℝ (relaxedKineticsSet φ) := by
  rintro p ⟨hp1, hp2, hple⟩ q ⟨hq1, hq2, hqle⟩ a b ha hb hab
  refine ⟨convex_nonnegOrthantSet m hp1 hq1 ha hb hab,
    convex_nonnegOrthantSet r hp2 hq2 ha hb hab, fun k ↦ ?_⟩
  calc
    (a • p + b • q).2 k = a * p.2 k + b * q.2 k := rfl
    _ ≤ a * φ p.1 k + b * φ q.1 k :=
      add_le_add (mul_le_mul_of_nonneg_left (hple k) ha) (mul_le_mul_of_nonneg_left (hqle k) hb)
    _ ≤ φ (a • p.1 + b • q.1) k := (hφ k).2 hp1 hq1 ha hb hab

/-- If `φ` is continuous on `nonnegOrthantSet m`, then `relaxedKineticsSet φ` is closed. -/
theorem isClosed_relaxedKineticsSet {m r : ℕ} {φ : (Fin m → ℝ) → (Fin r → ℝ)}
    (hφ : ContinuousOn φ (nonnegOrthantSet m)) :
    IsClosed (relaxedKineticsSet φ) := by
  let S₁ : Set ((Fin m → ℝ) × (Fin r → ℝ)) := Prod.fst ⁻¹' nonnegOrthantSet m
  let S₂ : Set ((Fin m → ℝ) × (Fin r → ℝ)) := Prod.snd ⁻¹' nonnegOrthantSet r
  have hS₁ : IsClosed S₁ := (isClosed_nonnegOrthantSet m).preimage continuous_fst
  have hS₂ : IsClosed S₂ := (isClosed_nonnegOrthantSet r).preimage continuous_snd
  have hcoord : ∀ k : Fin r, IsClosed (S₁ ∩ {p | p.2 k ≤ φ p.1 k}) := fun k ↦ by
    have hcont_φ : ContinuousOn (fun p : (Fin m → ℝ) × (Fin r → ℝ) ↦ φ p.1 k) S₁ :=
      ((continuous_apply k).continuousOn.comp
        (hφ.comp continuous_fst.continuousOn fun _ hp ↦ hp) (Set.mapsTo_univ _ _))
    have hcont_diff : ContinuousOn (fun p : (Fin m → ℝ) × (Fin r → ℝ) ↦ φ p.1 k - p.2 k) S₁ :=
      hcont_φ.sub ((continuous_apply k).comp continuous_snd).continuousOn
    have heq : S₁ ∩ {p | p.2 k ≤ φ p.1 k} =
        S₁ ∩ (fun p : (Fin m → ℝ) × (Fin r → ℝ) ↦ φ p.1 k - p.2 k) ⁻¹' Set.Ici 0 := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, sub_nonneg]
    rw [heq]
    exact hcont_diff.preimage_isClosed_of_isClosed hS₁ isClosed_Ici
  have hdecomp :
      relaxedKineticsSet φ = (S₁ ∩ S₂) ∩ ⋂ k : Fin r, (S₁ ∩ {p | p.2 k ≤ φ p.1 k}) := by
    ext p
    simp only [mem_relaxedKineticsSet_iff, S₁, S₂, Set.mem_inter_iff, Set.mem_preimage,
      mem_nonnegOrthantSet_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨⟨h₁, h₂⟩, fun k ↦ ⟨h₁, h₃ k⟩⟩,
      fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨h₁, h₂, fun k ↦ (h₃ k).2⟩⟩
  rw [hdecomp]
  exact (hS₁.inter hS₂).inter (isClosed_iInter hcoord)

/-- If `φ` is continuous on `nonnegOrthantSet m`, then `exactKineticsSet φ` is closed. -/
theorem isClosed_exactKineticsSet {m r : ℕ} {φ : (Fin m → ℝ) → (Fin r → ℝ)}
    (hφ : ContinuousOn φ (nonnegOrthantSet m)) :
    IsClosed (exactKineticsSet φ) := by
  let S₁ : Set ((Fin m → ℝ) × (Fin r → ℝ)) := Prod.fst ⁻¹' nonnegOrthantSet m
  let S₂ : Set ((Fin m → ℝ) × (Fin r → ℝ)) := Prod.snd ⁻¹' nonnegOrthantSet r
  have hS₁ : IsClosed S₁ := (isClosed_nonnegOrthantSet m).preimage continuous_fst
  have hS₂ : IsClosed S₂ := (isClosed_nonnegOrthantSet r).preimage continuous_snd
  have hcont_diff : ContinuousOn (fun p : (Fin m → ℝ) × (Fin r → ℝ) ↦ p.2 - φ p.1) S₁ :=
    continuous_snd.continuousOn.sub (hφ.comp continuous_fst.continuousOn fun _ hp ↦ hp)
  have heq : exactKineticsSet φ =
      (S₁ ∩ S₂) ∩ (S₁ ∩ (fun p : (Fin m → ℝ) × (Fin r → ℝ) ↦ p.2 - φ p.1) ⁻¹' {0}) := by
    ext p
    simp only [mem_exactKineticsSet_iff, S₁, S₂, Set.mem_inter_iff, Set.mem_preimage,
      mem_nonnegOrthantSet_iff, Set.mem_singleton_iff, sub_eq_zero]
    tauto
  rw [heq]
  exact (hS₁.inter hS₂).inter (hcont_diff.preimage_isClosed_of_isClosed hS₁ isClosed_singleton)

end GeneralKinetics

/-! ### 2. Secant Linear Underestimator for Concave Kinetics -/

section SecantUnderestimator

/-- Secant affine underestimator of `f : ℝ → ℝ` on `[sMin, sMax]`, interpolating `(sMin, f sMin)`
and `(sMax, f sMax)`. -/
noncomputable def secantUnderestimator (f : ℝ → ℝ) (sMin sMax s : ℝ) : ℝ :=
  f sMin + ((f sMax - f sMin) / (sMax - sMin)) * (s - sMin)

/-- Definitional equality for `secantUnderestimator`. -/
lemma secantUnderestimator_def (f : ℝ → ℝ) (sMin sMax : ℝ) :
    secantUnderestimator f sMin sMax =
      fun s ↦ f sMin + ((f sMax - f sMin) / (sMax - sMin)) * (s - sMin) := rfl

/-- Evaluation formula for `secantUnderestimator`. -/
@[simp, grind =] lemma secantUnderestimator_apply (f : ℝ → ℝ) (sMin sMax s : ℝ) :
    secantUnderestimator f sMin sMax s =
      f sMin + ((f sMax - f sMin) / (sMax - sMin)) * (s - sMin) := rfl

/-- `secantUnderestimator f sMin sMax` agrees with `f` at the left endpoint `sMin`. -/
theorem secantUnderestimator_left (f : ℝ → ℝ) (sMin sMax : ℝ) :
    secantUnderestimator f sMin sMax sMin = f sMin := by
  simp

/-- When `sMin < sMax`, `secantUnderestimator f sMin sMax` agrees with `f` at the right endpoint
`sMax`. -/
theorem secantUnderestimator_right (f : ℝ → ℝ) {sMin sMax : ℝ} (hlt : sMin < sMax) :
    secantUnderestimator f sMin sMax sMax = f sMax := by
  have hne : sMax - sMin ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [secantUnderestimator_apply, div_mul_cancel₀ _ hne]
  ring

/-- Continuity of `secantUnderestimator f sMin sMax`. -/
@[fun_prop] theorem continuous_secantUnderestimator (f : ℝ → ℝ) (sMin sMax : ℝ) :
    Continuous (secantUnderestimator f sMin sMax) := by
  rw [secantUnderestimator_def]
  fun_prop

/-- If `f` is concave on `Set.Icc sMin sMax` with `sMin < sMax`, then `secantUnderestimator` bounds
`f` from below across `Set.Icc sMin sMax`. -/
theorem secantUnderestimator_le_of_concaveOn {f : ℝ → ℝ} {sMin sMax s : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc sMin sMax) f) (hlt : sMin < sMax)
    (hs : s ∈ Set.Icc sMin sMax) :
    secantUnderestimator f sMin sMax s ≤ f s := by
  have hspan : 0 < sMax - sMin := sub_pos.mpr hlt
  let t : ℝ := (s - sMin) / (sMax - sMin)
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hs.1) hspan.le
  have ht₁ : 0 ≤ 1 - t := by
    have hle : t ≤ 1 := (div_le_one hspan).mpr (sub_le_sub_right hs.2 sMin)
    linarith
  have hcomb : (1 - t) • sMin + t • sMax = s := by
    simp only [smul_eq_mul, t]
    have hmul : (s - sMin) / (sMax - sMin) * (sMax - sMin) = s - sMin :=
      div_mul_cancel₀ (s - sMin) hspan.ne'
    linarith
  have hconc :=
    hf.2 (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) ht₁ ht₀ (sub_add_cancel 1 t)
  rw [hcomb] at hconc
  simp only [smul_eq_mul, t] at hconc
  calc
    secantUnderestimator f sMin sMax s =
        (1 - (s - sMin) / (sMax - sMin)) * f sMin +
          ((s - sMin) / (sMax - sMin)) * f sMax := by
      rw [secantUnderestimator_apply]
      ring
    _ ≤ f s := hconc

/-- Hypograph relaxation on `Set.Icc sMin sMax` tightened from below by the secant linear
underestimator `secantUnderestimator f sMin sMax s ≤ T ≤ f s`. -/
def secantRelaxedHypograph (f : ℝ → ℝ) (sMin sMax : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc sMin sMax ∧ secantUnderestimator f sMin sMax p.1 ≤ p.2 ∧ p.2 ≤ f p.1}

/-- Definitional equality for `secantRelaxedHypograph`. -/
lemma secantRelaxedHypograph_def (f : ℝ → ℝ) (sMin sMax : ℝ) :
    secantRelaxedHypograph f sMin sMax =
      {p | p.1 ∈ Set.Icc sMin sMax ∧ secantUnderestimator f sMin sMax p.1 ≤ p.2 ∧ p.2 ≤ f p.1} :=
  rfl

/-- Membership characterization for `secantRelaxedHypograph`. -/
@[simp, grind =] lemma mem_secantRelaxedHypograph_iff {f : ℝ → ℝ} {sMin sMax : ℝ} {p : ℝ × ℝ} :
    p ∈ secantRelaxedHypograph f sMin sMax ↔
      p.1 ∈ Set.Icc sMin sMax ∧ secantUnderestimator f sMin sMax p.1 ≤ p.2 ∧ p.2 ≤ f p.1 := .rfl

/-- Adding the secant linear underestimator preserves every point `(s, f s)` of the exact curve
over `Set.Icc sMin sMax` whenever `f` is concave on `Set.Icc sMin sMax` and `sMin < sMax`. -/
theorem exact_mem_secant_underestimated_hypograph {f : ℝ → ℝ} {sMin sMax s : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc sMin sMax) f) (hlt : sMin < sMax)
    (hs : s ∈ Set.Icc sMin sMax) :
    (s, f s) ∈ secantRelaxedHypograph f sMin sMax :=
  ⟨hs, secantUnderestimator_le_of_concaveOn hf hlt hs, le_rfl⟩

/-- The entire exact curve `{(s, f s) | s ∈ Set.Icc sMin sMax}` is contained in
`secantRelaxedHypograph f sMin sMax` whenever `f` is concave on `Set.Icc sMin sMax` and
`sMin < sMax`. -/
theorem exactCurve_subset_secantRelaxedHypograph {f : ℝ → ℝ} {sMin sMax : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc sMin sMax) f) (hlt : sMin < sMax) :
    {p : ℝ × ℝ | ∃ s ∈ Set.Icc sMin sMax, (s, f s) = p} ⊆ secantRelaxedHypograph f sMin sMax := by
  rintro p ⟨s, hs, rfl⟩
  exact exact_mem_secant_underestimated_hypograph hf hlt hs

/-- If `f` is concave on `Set.Icc sMin sMax`, then `secantRelaxedHypograph f sMin sMax` is convex
over `ℝ`. -/
theorem convex_secantRelaxedHypograph {f : ℝ → ℝ} {sMin sMax : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc sMin sMax) f) :
    Convex ℝ (secantRelaxedHypograph f sMin sMax) := by
  rintro p ⟨hpI, hplo, hphi⟩ q ⟨hqI, hqlo, hqhi⟩ a b ha hb hab
  have hI : (a • p + b • q).1 ∈ Set.Icc sMin sMax :=
    (convex_Icc sMin sMax) hpI hqI ha hb hab
  refine ⟨hI, ?_, ?_⟩
  · have haff :
        secantUnderestimator f sMin sMax (a * p.1 + b * q.1) =
          a * secantUnderestimator f sMin sMax p.1 +
            b * secantUnderestimator f sMin sMax q.1 := by
      simp only [secantUnderestimator_apply]
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      ring
    change secantUnderestimator f sMin sMax (a * p.1 + b * q.1) ≤ a * p.2 + b * q.2
    rw [haff]
    exact add_le_add (mul_le_mul_of_nonneg_left hplo ha) (mul_le_mul_of_nonneg_left hqlo hb)
  · calc
      (a • p + b • q).2 = a * p.2 + b * q.2 := rfl
      _ ≤ a * f p.1 + b * f q.1 :=
        add_le_add (mul_le_mul_of_nonneg_left hphi ha) (mul_le_mul_of_nonneg_left hqhi hb)
      _ ≤ f (a • p.1 + b • q.1) := hf.2 hpI hqI ha hb hab

/-- If `f` is continuous on `Set.Icc sMin sMax`, then `secantRelaxedHypograph f sMin sMax` is
closed in `ℝ × ℝ`. -/
theorem isClosed_secantRelaxedHypograph {f : ℝ → ℝ} {sMin sMax : ℝ}
    (hf : ContinuousOn f (Set.Icc sMin sMax)) :
    IsClosed (secantRelaxedHypograph f sMin sMax) := by
  let S₁ : Set (ℝ × ℝ) := Prod.fst ⁻¹' Set.Icc sMin sMax
  have hS₁ : IsClosed S₁ := isClosed_Icc.preimage continuous_fst
  have hlo : IsClosed {p : ℝ × ℝ | secantUnderestimator f sMin sMax p.1 ≤ p.2} :=
    isClosed_le ((continuous_secantUnderestimator f sMin sMax).comp continuous_fst) continuous_snd
  have hcont_hi : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 - p.2) S₁ :=
    (hf.comp continuous_fst.continuousOn fun _ hp ↦ hp).sub continuous_snd.continuousOn
  have hhi : IsClosed (S₁ ∩ {p : ℝ × ℝ | p.2 ≤ f p.1}) := by
    have heq : S₁ ∩ {p : ℝ × ℝ | p.2 ≤ f p.1} =
        S₁ ∩ (fun p : ℝ × ℝ ↦ f p.1 - p.2) ⁻¹' Set.Ici 0 := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, sub_nonneg]
    rw [heq]
    exact hcont_hi.preimage_isClosed_of_isClosed hS₁ isClosed_Ici
  have hdecomp : secantRelaxedHypograph f sMin sMax =
      (S₁ ∩ {p : ℝ × ℝ | secantUnderestimator f sMin sMax p.1 ≤ p.2}) ∩
        (S₁ ∩ {p : ℝ × ℝ | p.2 ≤ f p.1}) := by
    ext p
    simp only [mem_secantRelaxedHypograph_iff, S₁, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_ofPred_eq]
    tauto
  rw [hdecomp]
  exact (hS₁.inter hlo).inter hhi

/-- If `0 ≤ f sMin`, `0 ≤ f sMax`, and `sMin < sMax`, then every `(s, T)` in
`secantRelaxedHypograph f sMin sMax` satisfies `0 ≤ T`. -/
theorem snd_nonneg_of_mem_secantRelaxedHypograph {f : ℝ → ℝ} {sMin sMax : ℝ} {p : ℝ × ℝ}
    (hmin : 0 ≤ f sMin) (hmax : 0 ≤ f sMax) (hlt : sMin < sMax)
    (hp : p ∈ secantRelaxedHypograph f sMin sMax) :
    0 ≤ p.2 := by
  rcases hp with ⟨hs, hlo, -⟩
  have hspan : 0 < sMax - sMin := sub_pos.mpr hlt
  let t : ℝ := (p.1 - sMin) / (sMax - sMin)
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hs.1) hspan.le
  have ht₁ : 0 ≤ 1 - t := by
    have hle : t ≤ 1 := (div_le_one hspan).mpr (sub_le_sub_right hs.2 sMin)
    linarith
  have hsec_eq : secantUnderestimator f sMin sMax p.1 = (1 - t) * f sMin + t * f sMax := by
    simp only [secantUnderestimator_apply, t]
    ring
  have hsec_nonneg : 0 ≤ secantUnderestimator f sMin sMax p.1 := by
    rw [hsec_eq]
    exact add_nonneg (mul_nonneg ht₁ hmin) (mul_nonneg ht₀ hmax)
  exact hsec_nonneg.trans hlo

end SecantUnderestimator

/-! ### 3. Contois Kinetics and Exact 3D Lorentz Cone Representation -/

section ContoisKinetics

/-- Contois microbial growth rate `μ * S * X / (kC * X + S)` for maximum specific growth rate `μ`,
half-saturation parameter `kC`, substrate concentration `S`, and biomass concentration `X`. -/
noncomputable def contoisRate (μ kC S X : ℝ) : ℝ :=
  μ * S * X / (kC * X + S)

/-- Definitional equality for `contoisRate`. -/
lemma contoisRate_def :
    contoisRate = fun μ kC S X ↦ μ * S * X / (kC * X + S) := rfl

/-- Evaluation formula for `contoisRate`. -/
@[simp, grind =] lemma contoisRate_apply (μ kC S X : ℝ) :
    contoisRate μ kC S X = μ * S * X / (kC * X + S) := rfl

/-- `contoisRate μ kC S X` is nonnegative for nonnegative parameters and concentrations. -/
theorem contoisRate_nonneg {μ kC S X : ℝ} (hμ : 0 ≤ μ) (hkC : 0 ≤ kC) (hS : 0 ≤ S)
    (hX : 0 ≤ X) : 0 ≤ contoisRate μ kC S X := by
  rw [contoisRate_apply]
  positivity

/-- `contoisRate` vanishes when substrate concentration `S = 0`. -/
theorem contoisRate_zero_left (μ kC X : ℝ) : contoisRate μ kC 0 X = 0 := by
  simp

/-- `contoisRate` vanishes when biomass concentration `X = 0`. -/
theorem contoisRate_zero_right (μ kC S : ℝ) : contoisRate μ kC S 0 = 0 := by
  simp

/-- Lorentz second-order cone vector
`WithLp.toLp 2 (μ * kC * X + μ * S - kC * T, !₂[μ * S, kC * T, μ * kC * X])` associated with the
Contois growth-rate inequality `T ≤ contoisRate μ kC S X`. -/
noncomputable def contoisSocVec (μ kC S X T : ℝ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  WithLp.toLp 2 (μ * kC * X + μ * S - kC * T, !₂[μ * S, kC * T, μ * kC * X])

/-- Definitional equality for `contoisSocVec`. -/
lemma contoisSocVec_def (μ kC S X T : ℝ) :
    contoisSocVec μ kC S X T =
      WithLp.toLp 2 (μ * kC * X + μ * S - kC * T, !₂[μ * S, kC * T, μ * kC * X]) := rfl

/-- Scalar coordinate of `contoisSocVec μ kC S X T`. -/
@[simp, grind =] lemma contoisSocVec_fst (μ kC S X T : ℝ) :
    (contoisSocVec μ kC S X T).fst = μ * kC * X + μ * S - kC * T := rfl

/-- Euclidean 3-vector coordinate of `contoisSocVec μ kC S X T`. -/
@[simp, grind =] lemma contoisSocVec_snd (μ kC S X T : ℝ) :
    (contoisSocVec μ kC S X T).snd = !₂[μ * S, kC * T, μ * kC * X] := rfl

/-- Continuity of `(S, X, T) ↦ contoisSocVec μ kC S X T`. -/
@[fun_prop] theorem continuous_contoisSocVec (μ kC : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ contoisSocVec μ kC p.1 p.2.1 p.2.2) := by
  refine (WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin 3))).comp
    (Continuous.prodMk (by fun_prop) ?_)
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ ?_)
  fin_cases i
  · change Continuous fun p : ℝ × ℝ × ℝ ↦ μ * p.1
    fun_prop
  · change Continuous fun p : ℝ × ℝ × ℝ ↦ kC * p.2.2
    fun_prop
  · change Continuous fun p : ℝ × ℝ × ℝ ↦ μ * kC * p.2.1
    fun_prop

/-- Continuous linear map sending `(S, X, T) : ℝ × ℝ × ℝ` to `contoisSocVec μ kC S X T` in
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))`. -/
noncomputable def contoisSocLinearMap (μ kC : ℝ) :
    (ℝ × ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) where
  toFun p := contoisSocVec μ kC p.1 p.2.1 p.2.2
  map_add' p q := by
    refine prodLp_ext ?_ ?_
    · simp only [contoisSocVec_fst, WithLp.add_fst, Prod.fst_add, Prod.snd_add]
      ring
    · rw [contoisSocVec_snd, WithLp.add_snd, contoisSocVec_snd, contoisSocVec_snd, vec3_add]
      exact vec3_eq_of_eq
        (by simp only [Prod.fst_add]; ring)
        (by simp only [Prod.snd_add]; ring)
        (by simp only [Prod.fst_add, Prod.snd_add]; ring)
  map_smul' c p := by
    refine prodLp_ext ?_ ?_
    · simp only [contoisSocVec_fst, WithLp.smul_fst, Prod.smul_fst, Prod.smul_snd,
        RingHom.id_apply, smul_eq_mul]
      ring
    · rw [contoisSocVec_snd, WithLp.smul_snd, contoisSocVec_snd, vec3_smul]
      exact vec3_eq_of_eq
        (by simp only [Prod.smul_fst, RingHom.id_apply, smul_eq_mul]; ring)
        (by simp only [Prod.smul_snd, RingHom.id_apply, smul_eq_mul]; ring)
        (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]; ring)
  cont := continuous_contoisSocVec μ kC

/-- Definitional equality for `contoisSocLinearMap`. -/
lemma contoisSocLinearMap_def (μ kC : ℝ) (p : ℝ × ℝ × ℝ) :
    contoisSocLinearMap μ kC p = contoisSocVec μ kC p.1 p.2.1 p.2.2 := rfl

/-- Evaluation of `contoisSocLinearMap` on `(S, X, T)`. -/
@[simp, grind =] lemma contoisSocLinearMap_apply (μ kC : ℝ) (p : ℝ × ℝ × ℝ) :
    contoisSocLinearMap μ kC p = contoisSocVec μ kC p.1 p.2.1 p.2.2 := rfl

private lemma contois_lorentz_quad_eq (μ kC S X T : ℝ) :
    (contoisSocVec μ kC S X T).fst ^ 2 - ‖(contoisSocVec μ kC S X T).snd‖ ^ 2 =
      2 * μ * kC * (μ * S * X - T * (kC * X + S)) := by
  rw [contoisSocVec_fst, contoisSocVec_snd, norm_sq_fin_three]
  ring

/-- **Exact Lorentz second-order cone reformulation of Contois kinetics**: for `0 < μ`, `0 < kC`,
`0 ≤ S`, `0 ≤ X`, and any `T : ℝ`, `T ≤ contoisRate μ kC S X` holds if and only if
`contoisSocVec μ kC S X T` belongs to `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))`. -/
theorem contois_le_iff_mem_secondOrderCone {μ kC S X : ℝ} (hμ : 0 < μ) (hkC : 0 < kC)
    (hS : 0 ≤ S) (hX : 0 ≤ X) (T : ℝ) :
    T ≤ contoisRate μ kC S X ↔
      contoisSocVec μ kC S X T ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) := by
  rw [ProperCone.mem_secondOrderCone_iff]
  have hquad := contois_lorentz_quad_eq μ kC S X T
  rcases eq_or_lt_of_le (by positivity : 0 ≤ kC * X + S) with hden0 | hden
  · have hS0 : S = 0 := by nlinarith
    have hX0 : X = 0 := by nlinarith
    subst hS0 hX0
    simp only [contoisRate_apply, mul_zero, add_zero, div_zero]
    refine ⟨fun hT ↦ ?_, fun hsoc ↦ ?_⟩
    · have hfst : 0 ≤ (contoisSocVec μ kC 0 0 T).fst := by
        rw [contoisSocVec_fst]
        nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) hfst).mp (by linarith)
    · have hfst : 0 ≤ (contoisSocVec μ kC 0 0 T).fst := (norm_nonneg _).trans hsoc
      rw [contoisSocVec_fst] at hfst
      nlinarith
  · rw [contoisRate_apply, le_div_iff₀ hden]
    refine ⟨fun hT ↦ ?_, fun hsoc ↦ ?_⟩
    · have hfst_mul :
          0 ≤ (kC * X + S) * (contoisSocVec μ kC S X T).fst := by
        rw [contoisSocVec_fst]
        have hbase :
            0 ≤ μ * (kC ^ 2 * X ^ 2 + kC * S * X + S ^ 2) := by positivity
        nlinarith
      have hfst : 0 ≤ (contoisSocVec μ kC S X T).fst :=
        nonneg_of_mul_nonneg_right hfst_mul hden
      have hdiff : 0 ≤ 2 * μ * kC * (μ * S * X - T * (kC * X + S)) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hT)
      exact (sq_le_sq₀ (norm_nonneg _) hfst).mp (by linarith)
    · have hsq : ‖(contoisSocVec μ kC S X T).snd‖ ^ 2 ≤ (contoisSocVec μ kC S X T).fst ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hsoc 2
      have hprod : 0 ≤ (2 * μ * kC) * (μ * S * X - T * (kC * X + S)) := by linarith
      have hsub : 0 ≤ μ * S * X - T * (kC * X + S) :=
        nonneg_of_mul_nonneg_right hprod (by positivity)
      linarith

private noncomputable def contoisAssocCLM : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ |>.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
    (ContinuousLinearMap.prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ |>.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ))

private lemma contoisHypograph_eq_soc_preimage {μ kC : ℝ} (hμ : 0 < μ) (hkC : 0 < kC) :
    {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.1 ∧ 0 ≤ p.1.2 ∧ p.2 ≤ contoisRate μ kC p.1.1 p.1.2} =
      ({p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.1} ∩ {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.2}) ∩
        ((contoisSocLinearMap μ kC).comp contoisAssocCLM) ⁻¹'
          (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) : Set _) := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe]
  change (0 ≤ p.1.1 ∧ 0 ≤ p.1.2 ∧ p.2 ≤ contoisRate μ kC p.1.1 p.1.2) ↔
    (0 ≤ p.1.1 ∧ 0 ≤ p.1.2) ∧
      contoisSocVec μ kC p.1.1 p.1.2 p.2 ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))
  refine ⟨fun ⟨hS, hX, hT⟩ ↦ ⟨⟨hS, hX⟩,
      (contois_le_iff_mem_secondOrderCone hμ hkC hS hX p.2).mp hT⟩,
    fun ⟨⟨hS, hX⟩, hsoc⟩ ↦ ⟨hS, hX,
      (contois_le_iff_mem_secondOrderCone hμ hkC hS hX p.2).mpr hsoc⟩⟩

/-- **Convexity of the Contois hypograph on `ℝ²₊ × ℝ`** via the preimage of
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))` under `contoisSocLinearMap`. -/
theorem convex_contoisHypograph {μ kC : ℝ} (hμ : 0 ≤ μ) (hkC : 0 < kC) :
    Convex ℝ {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.1 ∧ 0 ≤ p.1.2 ∧ p.2 ≤ contoisRate μ kC p.1.1 p.1.2} := by
  have hS_conv : Convex ℝ {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.1} :=
    (convex_Ici 0).linear_preimage
      ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ))
  have hX_conv : Convex ℝ {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.2} :=
    (convex_Ici 0).linear_preimage
      ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ))
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · have heq :
        {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.1 ∧ 0 ≤ p.1.2 ∧ p.2 ≤ contoisRate 0 kC p.1.1 p.1.2} =
          ({p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.1} ∩ {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.2}) ∩
            {p : (ℝ × ℝ) × ℝ | p.2 ≤ 0} := by
      ext p; simp [and_assoc]
    rw [heq]
    exact (hS_conv.inter hX_conv).inter
      ((convex_Iic 0).linear_preimage (LinearMap.snd ℝ (ℝ × ℝ) ℝ))
  · rw [contoisHypograph_eq_soc_preimage hμ_pos hkC]
    exact (hS_conv.inter hX_conv).inter
      ((ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))).convex.linear_preimage
        ((contoisSocLinearMap μ kC).comp contoisAssocCLM).toLinearMap)

/-- **Closedness of the Contois hypograph on `ℝ²₊ × ℝ`** via the preimage of the closed Lorentz
cone `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))` under `contoisSocLinearMap`. -/
theorem isClosed_contoisHypograph {μ kC : ℝ} (hμ : 0 ≤ μ) (hkC : 0 < kC) :
    IsClosed
      {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.1 ∧ 0 ≤ p.1.2 ∧ p.2 ≤ contoisRate μ kC p.1.1 p.1.2} := by
  have hS_cl : IsClosed {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.1} :=
    isClosed_le continuous_const (continuous_fst.comp continuous_fst)
  have hX_cl : IsClosed {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.2} :=
    isClosed_le continuous_const (continuous_snd.comp continuous_fst)
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · have heq :
        {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.1 ∧ 0 ≤ p.1.2 ∧ p.2 ≤ contoisRate 0 kC p.1.1 p.1.2} =
          ({p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.1} ∩ {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.2}) ∩
            {p : (ℝ × ℝ) × ℝ | p.2 ≤ 0} := by
      ext p; simp [and_assoc]
    rw [heq]
    exact (hS_cl.inter hX_cl).inter (isClosed_le continuous_snd continuous_const)
  · rw [contoisHypograph_eq_soc_preimage hμ_pos hkC]
    exact (hS_cl.inter hX_cl).inter
      ((ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))).isClosed.preimage
        ((contoisSocLinearMap μ kC).comp contoisAssocCLM).continuous)

/-- **Joint concavity of Contois kinetics on `ℝ²₊`**, deduced directly from convexity of its
Lorentz-cone hypograph via `concaveOn_of_convex_hypograph`. -/
theorem concaveOn_contoisRate {μ kC : ℝ} (hμ : 0 ≤ μ) (hkC : 0 < kC) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} (fun p ↦ contoisRate μ kC p.1 p.2) := by
  refine concaveOn_of_convex_hypograph ?_
  have heq :
      {p : (ℝ × ℝ) × ℝ |
        (0 ≤ p.1.1 ∧ 0 ≤ p.1.2) ∧ contoisRate μ kC p.1.1 p.1.2 ≥ p.2} =
        {p : (ℝ × ℝ) × ℝ | 0 ≤ p.1.1 ∧ 0 ≤ p.1.2 ∧ p.2 ≤ contoisRate μ kC p.1.1 p.1.2} := by
    ext p; simp [and_assoc, ge_iff_le]
  change Convex ℝ {p : (ℝ × ℝ) × ℝ |
    (0 ≤ p.1.1 ∧ 0 ≤ p.1.2) ∧ contoisRate μ kC p.1.1 p.1.2 ≥ p.2}
  rw [heq]
  exact convex_contoisHypograph hμ hkC

/-- Hypothesis-sharpness counterexample for `μ < 0`: for every `μ < 0` and `0 < kC`, the point
`(S, X, T) = (1, 1, contoisRate μ kC 1 1)` satisfies `0 ≤ S`, `0 ≤ X`, and
`T ≤ contoisRate μ kC S X`, yet `contoisSocVec μ kC S X T` lies outside
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))`. -/
theorem exists_not_contois_soc_of_mu_neg {μ kC : ℝ} (hμ : μ < 0) (hkC : 0 < kC) :
    ∃ S ≥ 0, ∃ X ≥ 0, ∃ T : ℝ,
      ¬ (T ≤ contoisRate μ kC S X ↔
        contoisSocVec μ kC S X T ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨1, zero_le_one, 1, zero_le_one, contoisRate μ kC 1 1, fun hiff ↦ ?_⟩
  have hmem := hiff.mp le_rfl
  have hfst := ProperCone.fst_nonneg_of_mem_secondOrderCone hmem
  rw [contoisSocVec_fst, contoisRate_apply] at hfst
  have hden : 0 < kC * 1 + 1 := by linarith
  have hmul : 0 ≤ (kC * 1 + 1) * (μ * kC * 1 + μ * 1 - kC * (μ * 1 * 1 / (kC * 1 + 1))) :=
    mul_nonneg hden.le hfst
  have hsimp :
      (kC * 1 + 1) * (μ * kC * 1 + μ * 1 - kC * (μ * 1 * 1 / (kC * 1 + 1))) =
        μ * (kC ^ 2 + kC + 1) := by
    field_simp [hden.ne']
    ring
  rw [hsimp] at hmul
  have hpos : 0 < kC ^ 2 + kC + 1 := by positivity
  nlinarith

/-- Hypothesis-sharpness counterexample for `kC < 0`: for every `kC < 0` and `0 < μ`, the point
`(S, X, T) = (0, 1, 0)` satisfies `0 ≤ S`, `0 ≤ X`, and `T ≤ contoisRate μ kC S X`, yet
`contoisSocVec μ kC S X T` lies outside
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))`. -/
theorem exists_not_contois_soc_of_kC_neg {μ kC : ℝ} (hμ : 0 < μ) (hkC : kC < 0) :
    ∃ S ≥ 0, ∃ X ≥ 0, ∃ T : ℝ,
      ¬ (T ≤ contoisRate μ kC S X ↔
        contoisSocVec μ kC S X T ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨0, le_rfl, 1, zero_le_one, 0, fun hiff ↦ ?_⟩
  have hmem := hiff.mp (by simp)
  have hfst := ProperCone.fst_nonneg_of_mem_secondOrderCone hmem
  rw [contoisSocVec_fst] at hfst
  nlinarith

/-- Hypothesis-sharpness counterexample for `S < 0`: for every `0 < μ`, `kC : ℝ`, and `S < 0`, at
`(X, T) = (0, 0)` we have `0 ≤ contoisRate μ kC S 0`, yet `contoisSocVec μ kC S 0 0` lies outside
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))`. -/
theorem not_contois_soc_of_S_neg {μ kC S : ℝ} (hμ : 0 < μ) (hS : S < 0) :
    ¬ ((0 : ℝ) ≤ contoisRate μ kC S 0 ↔
      contoisSocVec μ kC S 0 0 ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))) := by
  intro hiff
  have hmem := hiff.mp (by simp)
  have hfst := ProperCone.fst_nonneg_of_mem_secondOrderCone hmem
  rw [contoisSocVec_fst] at hfst
  nlinarith

/-- Hypothesis-sharpness counterexample for `X < 0`: for every `0 < μ`, `0 < kC`, and `X < 0`, at
`(S, T) = (0, 0)` we have `0 ≤ contoisRate μ kC 0 X`, yet `contoisSocVec μ kC 0 X 0` lies outside
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))`. -/
theorem not_contois_soc_of_X_neg {μ kC X : ℝ} (hμ : 0 < μ) (hkC : 0 < kC) (hX : X < 0) :
    ¬ ((0 : ℝ) ≤ contoisRate μ kC 0 X ↔
      contoisSocVec μ kC 0 X 0 ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))) := by
  intro hiff
  have hmem := hiff.mp (by simp)
  have hfst := ProperCone.fst_nonneg_of_mem_secondOrderCone hmem
  rw [contoisSocVec_fst] at hfst
  have hneg : μ * kC * X < 0 := mul_neg_of_pos_of_neg (mul_pos hμ hkC) hX
  linarith

end ContoisKinetics

/-! ### 4. Monod Kinetics with Constant Biomass and Secant-Tightened SOC Set -/

section MonodKinetics

/-- Monod microbial growth rate `μ * S * Xbar / (kM + S)` with constant exogenous biomass
concentration `Xbar`. -/
noncomputable def monodRate (μ kM Xbar S : ℝ) : ℝ :=
  μ * S * Xbar / (kM + S)

/-- Definitional equality for `monodRate`. -/
lemma monodRate_def :
    monodRate = fun μ kM Xbar S ↦ μ * S * Xbar / (kM + S) := rfl

/-- Evaluation formula for `monodRate`. -/
@[simp, grind =] lemma monodRate_apply (μ kM Xbar S : ℝ) :
    monodRate μ kM Xbar S = μ * S * Xbar / (kM + S) := rfl

/-- `monodRate μ kM Xbar S` is nonnegative for nonnegative parameters and substrate
concentration. -/
theorem monodRate_nonneg {μ kM Xbar S : ℝ} (hμ : 0 ≤ μ) (hkM : 0 ≤ kM) (hXbar : 0 ≤ Xbar)
    (hS : 0 ≤ S) : 0 ≤ monodRate μ kM Xbar S := by
  rw [monodRate_apply]
  positivity

/-- `monodRate` vanishes at zero substrate concentration `S = 0`. -/
theorem monodRate_zero_substrate (μ kM Xbar : ℝ) : monodRate μ kM Xbar 0 = 0 := by
  simp

/-- `monodRate` vanishes at zero constant biomass `Xbar = 0`. -/
theorem monodRate_zero_biomass (μ kM S : ℝ) : monodRate μ kM 0 S = 0 := by
  simp

/-- `monodRate μ kM Xbar S` equals `contoisRate (μ * Xbar) kM S 1`. -/
theorem monodRate_eq_contoisRate_one (μ kM Xbar S : ℝ) :
    monodRate μ kM Xbar S = contoisRate (μ * Xbar) kM S 1 := by
  simp only [monodRate_apply, contoisRate_apply]
  congr 1 <;> ring

/-- Unfixed two-variable Monod growth rate `μ * S * X / (kM + S)` in substrate concentration `S`
and variable biomass concentration `X`. -/
noncomputable def monodTwoVar (μ kM S X : ℝ) : ℝ :=
  μ * S * X / (kM + S)

/-- Definitional equality for `monodTwoVar`. -/
lemma monodTwoVar_def :
    monodTwoVar = fun μ kM S X ↦ μ * S * X / (kM + S) := rfl

/-- Evaluation formula for `monodTwoVar`. -/
@[simp, grind =] lemma monodTwoVar_apply (μ kM S X : ℝ) :
    monodTwoVar μ kM S X = μ * S * X / (kM + S) := rfl

/-- Fixing `X = Xbar` in `monodTwoVar` recovers `monodRate`. -/
theorem monodTwoVar_eq_monodRate (μ kM S Xbar : ℝ) :
    monodTwoVar μ kM S Xbar = monodRate μ kM Xbar S := rfl

/-- Lorentz second-order cone vector
`WithLp.toLp 2 (μ * kM * Xbar + μ * S * Xbar - kM * T, !₂[μ * S * Xbar, kM * T, μ * kM * Xbar])`
associated with the constant-biomass Monod growth-rate inequality `T ≤ monodRate μ kM Xbar S`. -/
noncomputable def monodSocVec (μ kM Xbar S T : ℝ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  WithLp.toLp 2
    (μ * kM * Xbar + μ * S * Xbar - kM * T, !₂[μ * S * Xbar, kM * T, μ * kM * Xbar])

/-- Definitional equality for `monodSocVec`. -/
lemma monodSocVec_def (μ kM Xbar S T : ℝ) :
    monodSocVec μ kM Xbar S T = WithLp.toLp 2
      (μ * kM * Xbar + μ * S * Xbar - kM * T, !₂[μ * S * Xbar, kM * T, μ * kM * Xbar]) := rfl

/-- Scalar coordinate of `monodSocVec μ kM Xbar S T`. -/
@[simp, grind =] lemma monodSocVec_fst (μ kM Xbar S T : ℝ) :
    (monodSocVec μ kM Xbar S T).fst = μ * kM * Xbar + μ * S * Xbar - kM * T := rfl

/-- Euclidean 3-vector coordinate of `monodSocVec μ kM Xbar S T`. -/
@[simp, grind =] lemma monodSocVec_snd (μ kM Xbar S T : ℝ) :
    (monodSocVec μ kM Xbar S T).snd = !₂[μ * S * Xbar, kM * T, μ * kM * Xbar] := rfl

/-- `monodSocVec μ kM Xbar S T` equals `contoisSocVec (μ * Xbar) kM S 1 T`. -/
theorem monodSocVec_eq_contoisSocVec_one (μ kM Xbar S T : ℝ) :
    monodSocVec μ kM Xbar S T = contoisSocVec (μ * Xbar) kM S 1 T := by
  refine prodLp_ext ?_ ?_
  · simp only [monodSocVec_fst, contoisSocVec_fst]
    ring
  · rw [monodSocVec_snd, contoisSocVec_snd]
    exact vec3_eq_of_eq (by ring) rfl (by ring)

/-- Affine map `(S, T) ↦ monodSocVec μ kM Xbar S T` from `ℝ × ℝ` into
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))`. -/
noncomputable def monodSocAffineMap (μ kM Xbar : ℝ) :
    (ℝ × ℝ) →ᵃ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) where
  toFun p := monodSocVec μ kM Xbar p.1 p.2
  linear :=
    { toFun := fun v ↦
        WithLp.toLp 2 (μ * v.1 * Xbar - kM * v.2, !₂[μ * v.1 * Xbar, kM * v.2, 0])
      map_add' := fun u v ↦ by
        refine prodLp_ext ?_ ?_
        · simp only [WithLp.toLp_fst, WithLp.add_fst, Prod.fst_add, Prod.snd_add]
          ring
        · rw [WithLp.toLp_snd, WithLp.add_snd, WithLp.toLp_snd, WithLp.toLp_snd, vec3_add]
          exact vec3_eq_of_eq
            (by simp only [Prod.fst_add]; ring)
            (by simp only [Prod.snd_add]; ring)
            (by ring)
      map_smul' := fun c v ↦ by
        refine prodLp_ext ?_ ?_
        · simp only [WithLp.toLp_fst, WithLp.smul_fst, Prod.smul_fst, Prod.smul_snd,
            RingHom.id_apply, smul_eq_mul]
          ring
        · rw [WithLp.toLp_snd, WithLp.smul_snd, WithLp.toLp_snd, vec3_smul]
          exact vec3_eq_of_eq
            (by simp only [Prod.smul_fst, RingHom.id_apply, smul_eq_mul]; ring)
            (by simp only [Prod.smul_snd, RingHom.id_apply, smul_eq_mul]; ring)
            (by simp only [RingHom.id_apply]; ring) }
  map_vadd' p v := by
    refine prodLp_ext ?_ ?_
    · simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, monodSocVec_fst, WithLp.add_fst,
        WithLp.toLp_fst, LinearMap.coe_mk, AddHom.coe_mk]
      ring
    · simp only [vadd_eq_add, monodSocVec_snd, WithLp.add_snd,
        WithLp.toLp_snd, LinearMap.coe_mk, AddHom.coe_mk, vec3_add]
      exact vec3_eq_of_eq
        (by simp only [Prod.fst_add]; ring)
        (by simp only [Prod.snd_add]; ring)
        (by ring)

/-- Definitional equality for `monodSocAffineMap`. -/
lemma monodSocAffineMap_def (μ kM Xbar : ℝ) (p : ℝ × ℝ) :
    monodSocAffineMap μ kM Xbar p = monodSocVec μ kM Xbar p.1 p.2 := rfl

/-- Evaluation of `monodSocAffineMap` on `(S, T)`. -/
@[simp, grind =] lemma monodSocAffineMap_apply (μ kM Xbar : ℝ) (p : ℝ × ℝ) :
    monodSocAffineMap μ kM Xbar p = monodSocVec μ kM Xbar p.1 p.2 := rfl

/-- Continuity of `monodSocAffineMap μ kM Xbar`. -/
@[fun_prop] theorem continuous_monodSocAffineMap (μ kM Xbar : ℝ) :
    Continuous (monodSocAffineMap μ kM Xbar) := by
  have heq : (monodSocAffineMap μ kM Xbar : (ℝ × ℝ) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))) =
      fun p ↦ contoisSocVec (μ * Xbar) kM p.1 1 p.2 := by
    ext1 p
    exact monodSocVec_eq_contoisSocVec_one μ kM Xbar p.1 p.2
  rw [heq]
  exact (continuous_contoisSocVec (μ * Xbar) kM).comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

/-- **Exact Lorentz second-order cone reformulation of Monod kinetics with constant biomass**: for
`0 < μ`, `0 < kM`, `0 ≤ Xbar`, `0 ≤ S`, and any `T : ℝ`, `T ≤ monodRate μ kM Xbar S` holds if and
only if `monodSocVec μ kM Xbar S T` belongs to
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))`. -/
theorem monod_le_iff_mem_secondOrderCone {μ kM Xbar S : ℝ} (hμ : 0 < μ) (hkM : 0 < kM)
    (hXbar : 0 ≤ Xbar) (hS : 0 ≤ S) (T : ℝ) :
    T ≤ monodRate μ kM Xbar S ↔
      monodSocVec μ kM Xbar S T ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) := by
  rcases eq_or_lt_of_le hXbar with rfl | hX_pos
  · rw [monodRate_zero_biomass, ProperCone.mem_secondOrderCone_iff]
    have hquad :
        (monodSocVec μ kM 0 S T).fst ^ 2 - ‖(monodSocVec μ kM 0 S T).snd‖ ^ 2 = 0 := by
      rw [monodSocVec_fst, monodSocVec_snd, norm_sq_fin_three]
      ring
    refine ⟨fun hT ↦ ?_, fun hsoc ↦ ?_⟩
    · have hfst : 0 ≤ (monodSocVec μ kM 0 S T).fst := by
        rw [monodSocVec_fst]
        nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) hfst).mp (by linarith)
    · have hfst : 0 ≤ (monodSocVec μ kM 0 S T).fst := (norm_nonneg _).trans hsoc
      rw [monodSocVec_fst] at hfst
      nlinarith
  · rw [monodRate_eq_contoisRate_one, monodSocVec_eq_contoisSocVec_one]
    exact contois_le_iff_mem_secondOrderCone (mul_pos hμ hX_pos) hkM hS zero_le_one T

private lemma monodHypograph_eq_soc_preimage {μ kM Xbar : ℝ} (hμ : 0 < μ) (hkM : 0 < kM)
    (hXbar : 0 ≤ Xbar) :
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ≤ monodRate μ kM Xbar p.1} =
      {p : ℝ × ℝ | 0 ≤ p.1} ∩
        (monodSocAffineMap μ kM Xbar) ⁻¹'
          (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) : Set _) := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe,
    monodSocAffineMap_apply]
  exact ⟨fun ⟨hS, hT⟩ ↦ ⟨hS, (monod_le_iff_mem_secondOrderCone hμ hkM hXbar hS p.2).mp hT⟩,
    fun ⟨hS, hsoc⟩ ↦ ⟨hS, (monod_le_iff_mem_secondOrderCone hμ hkM hXbar hS p.2).mpr hsoc⟩⟩

/-- **Convexity of the constant-biomass Monod hypograph on `ℝ₊ × ℝ`** via the affine preimage of
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))` under `monodSocAffineMap`. -/
theorem convex_monodHypograph {μ kM Xbar : ℝ} (hμ : 0 ≤ μ) (hkM : 0 < kM) (hXbar : 0 ≤ Xbar) :
    Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ≤ monodRate μ kM Xbar p.1} := by
  have hS_conv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1} :=
    (convex_Ici 0).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · have heq : {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ≤ monodRate 0 kM Xbar p.1} =
        {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | p.2 ≤ 0} := by
      ext p; simp
    rw [heq]
    exact hS_conv.inter ((convex_Iic 0).linear_preimage (LinearMap.snd ℝ ℝ ℝ))
  · rw [monodHypograph_eq_soc_preimage hμ_pos hkM hXbar]
    exact hS_conv.inter
      ((ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))).convex.affine_preimage
        (monodSocAffineMap μ kM Xbar))

/-- **Closedness of the constant-biomass Monod hypograph on `ℝ₊ × ℝ`** via the continuous preimage
of `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))` under `monodSocAffineMap`. -/
theorem isClosed_monodHypograph {μ kM Xbar : ℝ} (hμ : 0 ≤ μ) (hkM : 0 < kM) (hXbar : 0 ≤ Xbar) :
    IsClosed {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ≤ monodRate μ kM Xbar p.1} := by
  have hS_cl : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · have heq : {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ≤ monodRate 0 kM Xbar p.1} =
        {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | p.2 ≤ 0} := by
      ext p; simp
    rw [heq]
    exact hS_cl.inter (isClosed_le continuous_snd continuous_const)
  · rw [monodHypograph_eq_soc_preimage hμ_pos hkM hXbar]
    exact hS_cl.inter
      ((ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))).isClosed.preimage
        (continuous_monodSocAffineMap μ kM Xbar))

/-- **Concavity of single-substrate Monod kinetics on `[0, ∞)`** for `0 ≤ μ`, `0 < kM`, and
`0 ≤ Xbar`. -/
theorem concaveOn_monodRate {μ kM Xbar : ℝ} (hμ : 0 ≤ μ) (hkM : 0 < kM) (hXbar : 0 ≤ Xbar) :
    ConcaveOn ℝ (Set.Ici 0) (monodRate μ kM Xbar) := by
  refine concaveOn_of_convex_hypograph ?_
  have heq : {p : ℝ × ℝ | p.1 ∈ Set.Ici 0 ∧ monodRate μ kM Xbar p.1 ≥ p.2} =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ≤ monodRate μ kM Xbar p.1} := by
    ext p; simp [ge_iff_le]
  change Convex ℝ {p : ℝ × ℝ | p.1 ∈ Set.Ici 0 ∧ monodRate μ kM Xbar p.1 ≥ p.2}
  rw [heq]
  exact convex_monodHypograph hμ hkM hXbar

/-- Continuity of `monodRate μ kM Xbar` on `[0, ∞)` when `0 < kM`. -/
theorem continuousOn_monodRate {μ kM Xbar : ℝ} (hkM : 0 < kM) :
    ContinuousOn (monodRate μ kM Xbar) (Set.Ici 0) := by
  rw [monodRate_def]
  exact ((continuous_const.mul continuous_id).mul continuous_const).continuousOn.div
    (continuous_const.add continuous_id).continuousOn fun s hs ↦ by linarith [Set.mem_Ici.mp hs]

/-- **Non-concavity of unfixed two-variable Monod kinetics**: for every `0 < μ` and `0 < kM`, the
two-variable function `(S, X) ↦ monodTwoVar μ kM S X` fails to be concave on `ℝ²₊`, witnessed at
the midpoint `(1/2, 1/2)` between `(0, 0)` and `(1, 1)`. -/
theorem not_concaveOn_monodTwoVar {μ kM : ℝ} (hμ : 0 < μ) (hkM : 0 < kM) :
    ¬ ConcaveOn ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} (fun p ↦ monodTwoVar μ kM p.1 p.2) := by
  intro hconc
  have hp₀ : ((0 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := ⟨le_rfl, le_rfl⟩
  have hp₁ : ((1 : ℝ), (1 : ℝ)) ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := ⟨zero_le_one, zero_le_one⟩
  have hmid := hconc.2 hp₀ hp₁ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by ring)
  simp only [monodTwoVar_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, mul_zero, zero_div, add_zero, zero_add, mul_one] at hmid
  have hd₁ : 0 < kM + 1 := by linarith
  have hd₂ : 0 < kM + 1 / 2 := by linarith
  have hclear : (1 / 2 * (μ / (kM + 1))) * ((kM + 1) * (kM + 1 / 2)) ≤
      (μ * (1 / 2) * (1 / 2) / (kM + 1 / 2)) * ((kM + 1) * (kM + 1 / 2)) :=
    mul_le_mul_of_nonneg_right hmid (by positivity)
  have hlhs : (1 / 2 * (μ / (kM + 1))) * ((kM + 1) * (kM + 1 / 2)) =
      μ * (2 * kM + 1) / 4 := by
    field_simp [hd₁.ne']
    ring
  have hrhs : (μ * (1 / 2) * (1 / 2) / (kM + 1 / 2)) * ((kM + 1) * (kM + 1 / 2)) =
      μ * (kM + 1) / 4 := by
    field_simp [hd₂.ne']
    ring
  rw [hlhs, hrhs] at hclear
  nlinarith

/-- Specialization of `secantUnderestimator_le_of_concaveOn` to `monodRate` over any nonnegative
substrate interval `Set.Icc sMin sMax` (`0 ≤ sMin < sMax`). -/
theorem secantUnderestimator_monodRate_le {μ kM Xbar sMin sMax s : ℝ}
    (hμ : 0 ≤ μ) (hkM : 0 < kM) (hXbar : 0 ≤ Xbar) (hsMin : 0 ≤ sMin) (hlt : sMin < sMax)
    (hs : s ∈ Set.Icc sMin sMax) :
    secantUnderestimator (monodRate μ kM Xbar) sMin sMax s ≤ monodRate μ kM Xbar s := by
  have hconc_Icc : ConcaveOn ℝ (Set.Icc sMin sMax) (monodRate μ kM Xbar) :=
    (concaveOn_monodRate hμ hkM hXbar).subset
      (fun x hx ↦ hsMin.trans hx.1) (convex_Icc sMin sMax)
  exact secantUnderestimator_le_of_concaveOn hconc_Icc hlt hs

/-- Secant-tightened second-order cone feasible set for constant-biomass Monod kinetics on
`[sMin, sMax]`, combining `s ∈ [sMin, sMax]`, the secant linear underestimator, and the Lorentz
second-order cone constraint. -/
def monodSecantSocSet (μ kM Xbar sMin sMax : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc sMin sMax ∧
    secantUnderestimator (monodRate μ kM Xbar) sMin sMax p.1 ≤ p.2 ∧
    monodSocVec μ kM Xbar p.1 p.2 ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))}

/-- Definitional equality for `monodSecantSocSet`. -/
lemma monodSecantSocSet_def (μ kM Xbar sMin sMax : ℝ) :
    monodSecantSocSet μ kM Xbar sMin sMax =
      {p | p.1 ∈ Set.Icc sMin sMax ∧
        secantUnderestimator (monodRate μ kM Xbar) sMin sMax p.1 ≤ p.2 ∧
        monodSocVec μ kM Xbar p.1 p.2 ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))} := rfl

/-- Membership characterization for `monodSecantSocSet`. -/
@[simp, grind =] lemma mem_monodSecantSocSet_iff {μ kM Xbar sMin sMax : ℝ} {p : ℝ × ℝ} :
    p ∈ monodSecantSocSet μ kM Xbar sMin sMax ↔
      p.1 ∈ Set.Icc sMin sMax ∧
        secantUnderestimator (monodRate μ kM Xbar) sMin sMax p.1 ≤ p.2 ∧
        monodSocVec μ kM Xbar p.1 p.2 ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) := .rfl

/-- For `0 < μ`, `0 < kM`, `0 ≤ Xbar`, and `0 ≤ sMin`, the conic feasible set
`monodSecantSocSet μ kM Xbar sMin sMax` coincides with
`secantRelaxedHypograph (monodRate μ kM Xbar) sMin sMax`. -/
theorem monodSecantSocSet_eq_secantRelaxedHypograph {μ kM Xbar sMin sMax : ℝ}
    (hμ : 0 < μ) (hkM : 0 < kM) (hXbar : 0 ≤ Xbar) (hsMin : 0 ≤ sMin) :
    monodSecantSocSet μ kM Xbar sMin sMax =
      secantRelaxedHypograph (monodRate μ kM Xbar) sMin sMax := by
  ext p
  simp only [mem_monodSecantSocSet_iff, mem_secantRelaxedHypograph_iff]
  refine ⟨fun ⟨hI, hlo, hsoc⟩ ↦ ⟨hI, hlo,
      (monod_le_iff_mem_secondOrderCone hμ hkM hXbar (hsMin.trans hI.1) p.2).mpr hsoc⟩,
    fun ⟨hI, hlo, hhi⟩ ↦ ⟨hI, hlo,
      (monod_le_iff_mem_secondOrderCone hμ hkM hXbar (hsMin.trans hI.1) p.2).mp hhi⟩⟩

/-- `monodSecantSocSet μ kM Xbar sMin sMax` is convex over `ℝ`. -/
theorem convex_monodSecantSocSet (μ kM Xbar sMin sMax : ℝ) :
    Convex ℝ (monodSecantSocSet μ kM Xbar sMin sMax) := by
  rintro p ⟨hpI, hplo, hpsoc⟩ q ⟨hqI, hqlo, hqsoc⟩ a b ha hb hab
  refine ⟨(convex_Icc sMin sMax) hpI hqI ha hb hab, ?_, ?_⟩
  · have haff :
        secantUnderestimator (monodRate μ kM Xbar) sMin sMax (a * p.1 + b * q.1) =
          a * secantUnderestimator (monodRate μ kM Xbar) sMin sMax p.1 +
            b * secantUnderestimator (monodRate μ kM Xbar) sMin sMax q.1 := by
      simp only [secantUnderestimator_apply]
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      ring
    change secantUnderestimator (monodRate μ kM Xbar) sMin sMax (a * p.1 + b * q.1) ≤
      a * p.2 + b * q.2
    rw [haff]
    exact add_le_add (mul_le_mul_of_nonneg_left hplo ha) (mul_le_mul_of_nonneg_left hqlo hb)
  · have hpre : Convex ℝ ((monodSocAffineMap μ kM Xbar) ⁻¹'
        (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) : Set _)) :=
      (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))).convex.affine_preimage
        (monodSocAffineMap μ kM Xbar)
    exact hpre hpsoc hqsoc ha hb hab

/-- `monodSecantSocSet μ kM Xbar sMin sMax` is closed in `ℝ × ℝ`. -/
theorem isClosed_monodSecantSocSet (μ kM Xbar sMin sMax : ℝ) :
    IsClosed (monodSecantSocSet μ kM Xbar sMin sMax) := by
  have heq : monodSecantSocSet μ kM Xbar sMin sMax =
      ((Prod.fst ⁻¹' Set.Icc sMin sMax) ∩
        {p : ℝ × ℝ | secantUnderestimator (monodRate μ kM Xbar) sMin sMax p.1 ≤ p.2}) ∩
        ((monodSocAffineMap μ kM Xbar) ⁻¹'
          (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) : Set _)) := by
    ext p
    simp only [mem_monodSecantSocSet_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      SetLike.mem_coe, monodSocAffineMap_apply]
    tauto
  rw [heq]
  exact ((isClosed_Icc.preimage continuous_fst).inter
    (isClosed_le
      ((continuous_secantUnderestimator (monodRate μ kM Xbar) sMin sMax).comp continuous_fst)
      continuous_snd)).inter
    ((ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))).isClosed.preimage
      (continuous_monodSocAffineMap μ kM Xbar))

/-- Every exact point `(s, monodRate μ kM Xbar s)` for `s ∈ Set.Icc sMin sMax` belongs to
`monodSecantSocSet μ kM Xbar sMin sMax` when `0 < μ`, `0 < kM`, `0 ≤ Xbar`, and
`0 ≤ sMin < sMax`. -/
theorem exact_mem_monodSecantSocSet {μ kM Xbar sMin sMax s : ℝ}
    (hμ : 0 < μ) (hkM : 0 < kM) (hXbar : 0 ≤ Xbar) (hsMin : 0 ≤ sMin) (hlt : sMin < sMax)
    (hs : s ∈ Set.Icc sMin sMax) :
    (s, monodRate μ kM Xbar s) ∈ monodSecantSocSet μ kM Xbar sMin sMax := by
  rw [monodSecantSocSet_eq_secantRelaxedHypograph hμ hkM hXbar hsMin]
  have hconc_Icc : ConcaveOn ℝ (Set.Icc sMin sMax) (monodRate μ kM Xbar) :=
    (concaveOn_monodRate hμ.le hkM hXbar).subset
      (fun x hx ↦ hsMin.trans hx.1) (convex_Icc sMin sMax)
  exact exact_mem_secant_underestimated_hypograph hconc_Icc hlt hs

end MonodKinetics

end Papers.arxiv_2510_03918
