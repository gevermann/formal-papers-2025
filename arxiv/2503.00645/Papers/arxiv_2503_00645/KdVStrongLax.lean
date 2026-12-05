module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jimmie Adriazola, Wei Zhu, Panayotis
   Kevrekidis, Alejandro Aceves, "Computer Assisted Discovery of Integrability via SILO: Sparse
   Identification of Lax Operators", arXiv:2503.00645 (v1), https://arxiv.org/abs/2503.00645v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00645.KdVClassicalLax

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Strong 6-Parameter KdV Lax Pair and Galilean Frame Boost

This module formalizes the strong KdV Lax pair results from Section 4 of Adriazola, Zhu,
Kevrekidis, and Aceves (*Computer Assisted Discovery of Integrability via SILO: Sparse
Identification of Lax Operators*, `arXiv:2503.00645v1`), proved under standard Lean axioms.

## Main declarations

- `kdvStrongL`, `kdvStrongP`, `kdvStrong_commutator`: the 6-parameter first-order strong Lax pair
  `L = α u + β ∂_x`, `P = γ u + δ u^2 + ε u_{xx} + κ ∂_x` and its exact commutator
  `[L, P] w = ((β γ - α κ) u_x + 2 β δ u u_x + β ε u_{xxx}) w`.
- `exists_galilean_boost_kdv_of_strongLaxPair`: Galilean frame boost `U(t, x) = u(t, x - v t)`
  with `v = (β γ - α κ) / α` reproducing `U_t = (2 β δ / α) U U_x + (β ε / α) U_{xxx}`.
- `kdvStrong_degenerate_reproduces_pde`: the 4-term degenerate specialization `γ = κ = 0`.
- `kdvStrong_noBoost_forces_commutingCoeffs`: without a frame boost, compatibility with the
  unboosted KdV PDE at a point with `u_x ≠ 0` forces `β γ - α κ = 0`.
- `kdvStrong_commutator_add_const`: invariance of `[L, P]` under adding `c • id` to `P`.
- `strongLaxPair_kdvSoliton`, `strongLaxPair_kdvSoliton_boosted`: non-vacuity witnesses on
  `TauCeti.kdvSoliton` with `v = 0` and `v = 1 ≠ 0`.

## Source correspondence

- `main.tex:553-577` (`thm:strongthm`): strong 6-parameter KdV Lax pair, Galilean boost, and
  degenerate 4-term case `γ = κ = 0`.
- `main.tex:569`: unboosted commutator relation forcing `β γ - α κ = 0`.
- `main.tex:618`: invariance of `[L, P]` under shifting `P` by a scalar multiple of the identity.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_00645

/-- The first-order operator `L w = α u w + β w_x` of the strong KdV Lax pair. -/
def kdvStrongL (α β : ℝ) (u w : ℝ → ℝ) (x : ℝ) : ℝ :=
  α * u x * w x + β * deriv w x

/-- Function-extensionality formula for `kdvStrongL`. -/
theorem kdvStrongL_def (α β : ℝ) (u w : ℝ → ℝ) :
    kdvStrongL α β u w = fun x ↦ α * u x * w x + β * deriv w x := by
  rfl

/-- Pointwise evaluation formula for `kdvStrongL`. -/
@[simp]
theorem kdvStrongL_apply (α β : ℝ) (u w : ℝ → ℝ) (x : ℝ) :
    kdvStrongL α β u w x = α * u x * w x + β * deriv w x := by
  rfl

/-- The partner operator `P w = (γ u + δ u^2 + ε u_{xx}) w + κ w_x` of the strong KdV Lax
pair. -/
def kdvStrongP (γ δ ε κ : ℝ) (u w : ℝ → ℝ) (x : ℝ) : ℝ :=
  (γ * u x + δ * u x ^ 2 + ε * iteratedDeriv 2 u x) * w x + κ * deriv w x

/-- Function-extensionality formula for `kdvStrongP`. -/
theorem kdvStrongP_def (γ δ ε κ : ℝ) (u w : ℝ → ℝ) :
    kdvStrongP γ δ ε κ u w = fun x ↦
      (γ * u x + δ * u x ^ 2 + ε * iteratedDeriv 2 u x) * w x + κ * deriv w x := by
  rfl

/-- Pointwise evaluation formula for `kdvStrongP`. -/
@[simp]
theorem kdvStrongP_apply (γ δ ε κ : ℝ) (u w : ℝ → ℝ) (x : ℝ) :
    kdvStrongP γ δ ε κ u w x =
      (γ * u x + δ * u x ^ 2 + ε * iteratedDeriv 2 u x) * w x + κ * deriv w x := by
  rfl

/-- Exact commutator identity for the 6-parameter strong KdV Lax pair:
`[L, P] w = ((β γ - α κ) u_x + 2 β δ u u_x + β ε u_{xxx}) w`. -/
theorem kdvStrong_commutator (α β γ δ ε κ : ℝ) {u w : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) (hw : ContDiff ℝ 2 w) (x : ℝ) :
    kdvStrongL α β u (kdvStrongP γ δ ε κ u w) x -
        kdvStrongP γ δ ε κ u (kdvStrongL α β u w) x =
      ((β * γ - α * κ) * deriv u x + 2 * β * δ * u x * deriv u x +
        β * ε * iteratedDeriv 3 u x) * w x := by
  have hu0 := hasDerivAt_of_contDiff_pos hu (by decide : 0 < 3) x
  have hu2 := hasDerivAt_iteratedDeriv_of_lt hu (by decide : 2 < 3) x
  have hw0 := hasDerivAt_of_contDiff_pos hw (by decide : 0 < 2) x
  have hw1 := hasDerivAt_deriv_of_contDiff_two hw (by decide : 1 < 2) x
  have hupow : HasDerivAt (fun y ↦ u y ^ 2) (2 * u x * deriv u x) x := by
    convert hu0.pow 2 using 1
    ring
  have hf := ((hu0.const_mul γ).add (hupow.const_mul δ)).add (hu2.const_mul ε)
  have hdP : deriv (kdvStrongP γ δ ε κ u w) x =
      ((γ * deriv u x + δ * (2 * u x * deriv u x) + ε * iteratedDeriv 3 u x) * w x +
        (γ * u x + δ * u x ^ 2 + ε * iteratedDeriv 2 u x) * deriv w x) +
        κ * iteratedDeriv 2 w x :=
    ((hf.mul hw0).add (hw1.const_mul κ)).deriv
  have hdL : deriv (kdvStrongL α β u w) x =
      (α * deriv u x * w x + α * u x * deriv w x) + β * iteratedDeriv 2 w x :=
    (((hu0.const_mul α).mul hw0).add (hw1.const_mul β)).deriv
  simp only [kdvStrongL_apply, kdvStrongP_apply]
  rw [hdP, hdL]
  ring

/-- Existence of a new 6-parameter strong KdV Lax pair:
for every `u ∈ C^1([0, T]; C^3(ℝ))` satisfying `α u_t w = [L, P] w` on `C^3(ℝ)` with `α ≠ 0`,
there exists a frame velocity `v ∈ ℝ` (specifically `v = (β γ - α κ) / α`) such that the
co-traveling field `U(t, x) = u(t, x - v t)` satisfies the KdV equation
`U_t = (2 β δ / α) U U_x + (β ε / α) U_{xxx}`. -/
theorem exists_galilean_boost_kdv_of_strongLaxPair
    {α β γ δ ε κ : ℝ} (hα : α ≠ 0) {u u_t : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hu_space : ∀ t, ContDiff ℝ 3 (u t))
    (hu_time : ∀ t x, HasDerivAt (fun s ↦ u s x) (u_t t x) t)
    (hlax : ∀ t x (w : ℝ → ℝ), ContDiff ℝ 3 w →
      α * u_t t x * w x =
        kdvStrongL α β (u t) (kdvStrongP γ δ ε κ (u t) w) x -
        kdvStrongP γ δ ε κ (u t) (kdvStrongL α β (u t) w) x) :
    ∃ v : ℝ, ∀ t x : ℝ,
      let U := fun s z ↦ u s (z - v * s)
      HasDerivAt (fun s ↦ U s x)
        ((2 * β * δ / α) * U t x * deriv (U t) x +
          (β * ε / α) * iteratedDeriv 3 (U t) x) t := by
  refine ⟨(β * γ - α * κ) / α, fun t x ↦ ?_⟩
  dsimp only
  set v := (β * γ - α * κ) / α
  set y := x - v * t
  have h1 := hlax t y (fun _ ↦ 1) contDiff_const
  rw [kdvStrong_commutator α β γ δ ε κ (hu_space t) contDiff_const y] at h1
  have hpde : u_t t y - v * deriv (u t) y =
      (2 * β * δ / α) * u t y * deriv (u t) y + (β * ε / α) * iteratedDeriv 3 (u t) y := by
    have hmul : α * (u_t t y - v * deriv (u t) y) =
        α * ((2 * β * δ / α) * u t y * deriv (u t) y +
          (β * ε / α) * iteratedDeriv 3 (u t) y) := by
      have hv : α * v = β * γ - α * κ := mul_div_cancel₀ _ hα
      have h2βδ : α * (2 * β * δ / α) = 2 * β * δ := mul_div_cancel₀ _ hα
      have hβε : α * (β * ε / α) = β * ε := mul_div_cancel₀ _ hα
      calc
        α * (u_t t y - v * deriv (u t) y)
            = α * u_t t y - (α * v) * deriv (u t) y := by ring
        _ = ((β * γ - α * κ) * deriv (u t) y + 2 * β * δ * u t y * deriv (u t) y +
              β * ε * iteratedDeriv 3 (u t) y) - (β * γ - α * κ) * deriv (u t) y := by
            rw [hv]; linarith
        _ = 2 * β * δ * u t y * deriv (u t) y + β * ε * iteratedDeriv 3 (u t) y := by ring
        _ = α * ((2 * β * δ / α) * u t y * deriv (u t) y +
              (β * ε / α) * iteratedDeriv 3 (u t) y) := by
            calc
              2 * β * δ * u t y * deriv (u t) y + β * ε * iteratedDeriv 3 (u t) y
                  = (α * (2 * β * δ / α)) * u t y * deriv (u t) y +
                      (α * (β * ε / α)) * iteratedDeriv 3 (u t) y := by rw [h2βδ, hβε]
              _ = α * ((2 * β * δ / α) * u t y * deriv (u t) y +
                    (β * ε / α) * iteratedDeriv 3 (u t) y) := by ring
    exact mul_left_cancel₀ hα hmul
  have hd1 : deriv (fun z ↦ u t (z - v * t)) x = deriv (u t) y := by
    simpa [iteratedDeriv_one, y] using iteratedDeriv_sub_const 1 (u t) (v * t) x
  have hd3 : iteratedDeriv 3 (fun z ↦ u t (z - v * t)) x = iteratedDeriv 3 (u t) y :=
    iteratedDeriv_sub_const 3 (u t) (v * t) x
  have hshift := hasDerivAt_galilean_shift hu hu_time v t x
  simpa only [y, hd1, hd3, hpde] using hshift

/-- Four-term degenerate specialization `γ = 0, κ = 0`, where `v = 0` and
`u` directly satisfies `u_t = (2 β δ / α) u u_x + (β ε / α) u_{xxx}` without a frame boost. -/
theorem kdvStrong_degenerate_reproduces_pde
    {α β δ ε : ℝ} (hα : α ≠ 0) {u u_t : ℝ → ℝ → ℝ}
    (hu_space : ∀ t, ContDiff ℝ 3 (u t))
    (hu_time : ∀ t x, HasDerivAt (fun s ↦ u s x) (u_t t x) t)
    (hlax : ∀ t x (w : ℝ → ℝ), ContDiff ℝ 3 w →
      α * u_t t x * w x =
        kdvStrongL α β (u t) (kdvStrongP 0 δ ε 0 (u t) w) x -
        kdvStrongP 0 δ ε 0 (u t) (kdvStrongL α β (u t) w) x)
    (t x : ℝ) :
    HasDerivAt (fun s ↦ u s x)
      ((2 * β * δ / α) * u t x * deriv (u t) x + (β * ε / α) * iteratedDeriv 3 (u t) x) t := by
  have h1 := hlax t x (fun _ ↦ 1) contDiff_const
  rw [kdvStrong_commutator α β 0 δ ε 0 (hu_space t) contDiff_const x] at h1
  have hut : u_t t x =
      (2 * β * δ / α) * u t x * deriv (u t) x + (β * ε / α) * iteratedDeriv 3 (u t) x := by
    have h2βδ : α * (2 * β * δ / α) = 2 * β * δ := mul_div_cancel₀ _ hα
    have hβε : α * (β * ε / α) = β * ε := mul_div_cancel₀ _ hα
    apply mul_left_cancel₀ hα
    calc
      α * u_t t x = 2 * β * δ * u t x * deriv (u t) x + β * ε * iteratedDeriv 3 (u t) x := by
        linarith
      _ = (α * (2 * β * δ / α)) * u t x * deriv (u t) x +
            (α * (β * ε / α)) * iteratedDeriv 3 (u t) x := by rw [h2βδ, hβε]
      _ = α * ((2 * β * δ / α) * u t x * deriv (u t) x +
            (β * ε / α) * iteratedDeriv 3 (u t) x) := by ring
  simpa [hut] using hu_time t x

/-- Without a Galilean boost, if `u ∈ C^3(ℝ)` satisfies both the strong Lax equation
`α u_t w = [L, P] w` for all `w ∈ C^3(ℝ)` and the unboosted KdV PDE
`α u_t = 2 β δ u u_x + β ε u_{xxx}` at a point `x` with `u_x(x) ≠ 0`, then `β γ - α κ = 0`. -/
theorem kdvStrong_noBoost_forces_commutingCoeffs {α β γ δ ε κ : ℝ}
    {u : ℝ → ℝ} {u_t x : ℝ} (hu : ContDiff ℝ 3 u)
    (hlax : ∀ w : ℝ → ℝ, ContDiff ℝ 3 w →
      α * u_t * w x =
        kdvStrongL α β u (kdvStrongP γ δ ε κ u w) x -
        kdvStrongP γ δ ε κ u (kdvStrongL α β u w) x)
    (hpde : α * u_t = 2 * β * δ * u x * deriv u x + β * ε * iteratedDeriv 3 u x)
    (hux : deriv u x ≠ 0) :
    β * γ - α * κ = 0 := by
  have h1 := hlax (fun _ ↦ 1) contDiff_const
  rw [kdvStrong_commutator α β γ δ ε κ hu contDiff_const x] at h1
  have hmul : (β * γ - α * κ) * deriv u x = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_right hux

/-- Adding a constant scalar multiple `c • id` to `P` does not change `[L, P]` for the
strong KdV Lax pair. -/
theorem kdvStrong_commutator_add_const (α β γ δ ε κ c : ℝ) {u w : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) (hw : ContDiff ℝ 2 w) (x : ℝ) :
    kdvStrongL α β u (fun y ↦ kdvStrongP γ δ ε κ u w y + c * w y) x -
      (kdvStrongP γ δ ε κ u (kdvStrongL α β u w) x + c * kdvStrongL α β u w x) =
    kdvStrongL α β u (kdvStrongP γ δ ε κ u w) x -
      kdvStrongP γ δ ε κ u (kdvStrongL α β u w) x := by
  have hu0 := hasDerivAt_of_contDiff_pos hu (by decide : 0 < 3) x
  have hu2 := hasDerivAt_iteratedDeriv_of_lt hu (by decide : 2 < 3) x
  have hw0 := hasDerivAt_of_contDiff_pos hw (by decide : 0 < 2) x
  have hw1 := hasDerivAt_deriv_of_contDiff_two hw (by decide : 1 < 2) x
  have hupow : HasDerivAt (fun y ↦ u y ^ 2) (2 * u x * deriv u x) x := by
    convert hu0.pow 2 using 1
    ring
  have hP : HasDerivAt (kdvStrongP γ δ ε κ u w)
      (((γ * deriv u x + δ * (2 * u x * deriv u x) + ε * iteratedDeriv 3 u x) * w x +
        (γ * u x + δ * u x ^ 2 + ε * iteratedDeriv 2 u x) * deriv w x) +
        κ * iteratedDeriv 2 w x) x :=
    ((((hu0.const_mul γ).add (hupow.const_mul δ)).add (hu2.const_mul ε)).mul hw0).add
      (hw1.const_mul κ)
  have hd : deriv (fun y ↦ kdvStrongP γ δ ε κ u w y + c * w y) x =
      deriv (kdvStrongP γ δ ε κ u w) x + c * deriv w x :=
    ((hP.add (hw0.const_mul c)).deriv).trans (by rw [hP.deriv])
  simp only [kdvStrongL_apply, hd]
  ring

/-- Non-vacuity witness for the strong KdV Lax pair theorem: every solitary wave
`TauCeti.kdvSoliton` satisfies the 4-term strong Lax equation with
`(α, β, γ, δ, ε, κ) = (1, 1, 0, -α₀/2, -β₀, 0)`. -/
theorem strongLaxPair_kdvSoliton {β₀ α₀ κ₀ x₀ : ℝ} (hα₀ : α₀ ≠ 0)
    (t x : ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) :
    let u := PaperLib.PDE.kdvSoliton β₀ α₀ κ₀ x₀
    let u_t := fun s y ↦ -(β₀ * iteratedDeriv 3 (u s) y + α₀ * u s y * deriv (u s) y)
    1 * u_t t x * w x =
      kdvStrongL 1 1 (u t) (kdvStrongP 0 (-α₀ / 2) (-β₀) 0 (u t) w) x -
      kdvStrongP 0 (-α₀ / 2) (-β₀) 0 (u t) (kdvStrongL 1 1 (u t) w) x := by
  dsimp only
  have hsol := PaperLib.PDE.isKdVSolution_kdvSoliton (β := β₀) (α := α₀) (κ := κ₀) (x₀ := x₀) hα₀
  rw [PaperLib.PDE.isKdVSolution_def, PaperLib.PDE.isKdVSolutionOn_def] at hsol
  have hu_cd : ContDiff ℝ 3 (PaperLib.PDE.kdvSoliton β₀ α₀ κ₀ x₀ t) :=
    hsol.2.1 t (Set.mem_univ t)
  rw [kdvStrong_commutator 1 1 0 (-α₀ / 2) (-β₀) 0 hu_cd hw x]
  ring

private lemma iteratedDeriv_add_const (n : ℕ) (f : ℝ → ℝ) (c x : ℝ) :
    iteratedDeriv n (fun z ↦ f (z + c)) x = iteratedDeriv n f (x + c) := by
  have hfun : (fun z ↦ f (z + c)) = fun z ↦ f (z - -c) := funext fun z ↦ by ring_nf
  rw [hfun, iteratedDeriv_sub_const]
  ring_nf

/-- Non-vacuity witness instantiating `exists_galilean_boost_kdv_of_strongLaxPair` with
nonzero boost velocity `v = 1` (`α = β = γ = 1, δ = 3, ε = -1, κ = 0`) on the shifted
soliton `uShift(t, x) = TauCeti.kdvSoliton 1 (-6) 1 0 t (x + t)`. -/
theorem strongLaxPair_kdvSoliton_boosted :
    let uSol := PaperLib.PDE.kdvSoliton 1 (-6) 1 0
    let uShift := fun t x ↦ uSol t (x + t)
    let uShift_t := fun t x ↦
      6 * uShift t x * deriv (uShift t) x - iteratedDeriv 3 (uShift t) x + deriv (uShift t) x
    ContDiff ℝ 1 (Function.uncurry uShift) ∧
      (∀ t, ContDiff ℝ 3 (uShift t)) ∧
      (∀ t x, HasDerivAt (fun s ↦ uShift s x) (uShift_t t x) t) ∧
      (∀ t x (w : ℝ → ℝ), ContDiff ℝ 3 w →
        1 * uShift_t t x * w x =
          kdvStrongL 1 1 (uShift t) (kdvStrongP 1 3 (-1) 0 (uShift t) w) x -
          kdvStrongP 1 3 (-1) 0 (uShift t) (kdvStrongL 1 1 (uShift t) w) x) ∧
      (∃ v : ℝ, ∀ t x : ℝ,
        let U := fun s z ↦ uShift s (z - v * s)
        HasDerivAt (fun s ↦ U s x)
          ((2 * 1 * 3 / 1) * U t x * deriv (U t) x +
            (1 * (-1) / 1) * iteratedDeriv 3 (U t) x) t) ∧
      (∃ v : ℝ, v ≠ 0 ∧
        (∀ t x : ℝ,
          let U := fun s z ↦ uShift s (z - v * s)
          HasDerivAt (fun s ↦ U s x)
            ((2 * 1 * 3 / 1) * U t x * deriv (U t) x +
              (1 * (-1) / 1) * iteratedDeriv 3 (U t) x) t) ∧
        (∀ t : ℝ, ∃ x₁ x₂ : ℝ, uShift t (x₁ - v * t) ≠ uShift t (x₂ - v * t))) := by
  dsimp only
  let uSol := PaperLib.PDE.kdvSoliton 1 (-6) 1 0
  let uShift : ℝ → ℝ → ℝ := fun t x ↦ uSol t (x + t)
  let uShift_t : ℝ → ℝ → ℝ := fun t x ↦
    6 * uShift t x * deriv (uShift t) x - iteratedDeriv 3 (uShift t) x + deriv (uShift t) x
  have huSol_cd : ContDiff ℝ ⊤ (Function.uncurry uSol) :=
    PaperLib.PDE.contDiff_kdvSoliton 1 (-6) 1 0
  have huSol_sol : PaperLib.PDE.IsKdVSolution 1 (-6) uSol :=
    PaperLib.PDE.isKdVSolution_kdvSoliton (by norm_num : (-6 : ℝ) ≠ 0)
  have hu_uncurry : ContDiff ℝ 1 (Function.uncurry uShift) := by
    have hmap : Function.uncurry uShift =
        (Function.uncurry uSol) ∘ fun p : ℝ × ℝ ↦ (p.1, p.2 + p.1) := rfl
    rw [hmap]
    exact (huSol_cd.of_le le_top).comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_fst))
  have hu_space : ∀ t, ContDiff ℝ 3 (uShift t) := fun t ↦ by
    have hsol := huSol_sol
    rw [PaperLib.PDE.isKdVSolution_def, PaperLib.PDE.isKdVSolutionOn_def] at hsol
    have ht_cd : ContDiff ℝ 3 (uSol t) := hsol.2.1 t (Set.mem_univ t)
    have hcomp : uShift t = (uSol t) ∘ (fun x ↦ x + t) := rfl
    rw [hcomp]
    exact ht_cd.comp (contDiff_id.add contDiff_const)
  have hu_time : ∀ t x, HasDerivAt (fun s ↦ uShift s x) (uShift_t t x) t := by
    intro t x
    have hshift := hasDerivAt_galilean_shift
      (huSol_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ ⊤))
      (fun s y ↦ huSol_sol.hasDerivAt_timeSlice s y) (-1) t x
    have hmap : (fun s ↦ uSol s (x - (-1) * s)) = fun s ↦ uShift s x := by
      ext s; simp only [uShift]; ring_nf
    have hd1 : deriv (uShift t) x = deriv (uSol t) (x + t) := by
      simpa [iteratedDeriv_one, uShift] using iteratedDeriv_add_const 1 (uSol t) t x
    have hd3 : iteratedDeriv 3 (uShift t) x = iteratedDeriv 3 (uSol t) (x + t) :=
      iteratedDeriv_add_const 3 (uSol t) t x
    rw [hmap] at hshift
    refine hshift.congr_deriv ?_
    dsimp only [uShift_t, uShift]
    rw [hd1, hd3]
    ring_nf
  have hlax : ∀ t x (w : ℝ → ℝ), ContDiff ℝ 3 w →
      1 * uShift_t t x * w x =
        kdvStrongL 1 1 (uShift t) (kdvStrongP 1 3 (-1) 0 (uShift t) w) x -
        kdvStrongP 1 3 (-1) 0 (uShift t) (kdvStrongL 1 1 (uShift t) w) x := by
    intro t x w hw
    rw [kdvStrong_commutator 1 1 1 3 (-1) 0 (hu_space t) (hw.of_le (by decide)) x]
    dsimp only [uShift_t]
    ring
  have hboost := exists_galilean_boost_kdv_of_strongLaxPair
    (one_ne_zero : (1 : ℝ) ≠ 0) hu_uncurry hu_space hu_time hlax
  refine ⟨hu_uncurry, hu_space, hu_time, hlax, hboost, 1, one_ne_zero, fun t x ↦ ?_, fun t ↦ ?_⟩
  · have hsub : ∀ s z : ℝ, PaperLib.PDE.kdvSoliton 1 (-6) 1 0 s (z - 1 * s + s) = uSol s z :=
      fun s z ↦ by dsimp only [uSol]; ring_nf
    simp only [hsub]
    have hd := huSol_sol.hasDerivAt_timeSlice t x
    refine hd.congr_deriv ?_
    ring
  · obtain ⟨x₁, x₂, hne⟩ :=
      (PaperLib.PDE.kdvSoliton_nonconstant (by norm_num : (1 : ℝ) ≠ 0)
        (by norm_num : (-6 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0) 0).2.1 t
    exact ⟨x₁, x₂, by simpa [uShift, sub_add_cancel] using hne⟩

end Papers.arxiv_2503_00645
