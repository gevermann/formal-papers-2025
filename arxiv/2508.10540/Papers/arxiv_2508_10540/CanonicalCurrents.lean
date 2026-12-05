module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Barros e Sá, "Improper currents in
   theories with local invariance", arXiv:2508.10540 (v1), https://arxiv.org/abs/2508.10540.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10540.CurrentJetExpansion
public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.NoetherTheorems
public import Papers.arxiv_2508_10540.VariationalCalculus
public import Papers.arxiv_2508_10540.VariationalJet

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Section 5 (Part I): Lowest-Order Current Coefficients and Matter Restrictions

Formalizes the specialization of `bVertJetCoeff` at lowest parameter-derivative order `i = 0` to
`\eqref{cur}`, the combined Noether current coefficients `fullNoetherJetCoeff` (`B^{\mu_1} -
L \delta x^{\mu_1} + K^{\mu_1}`), and the autonomous global matter Lagrangian restriction
`restrictMatterLagrangian` (`main.tex:298, 311`) from Section 5 of Nuno Barros e Sá, *"Improper
currents in theories with local invariance"* (`arXiv:2508.10540v1`), under standard Lean axioms.

## Main Definitions and Theorems

* `bVertSummandCoeff_zero_eq`, `bVertJetCoeff_zero_eq`: order-0 evaluation of vertical boundary
  current coefficients (`\eqref{cur}`).
* `fullNoetherJetCoeff`, `expandedCurrent_fullNoetherJetCoeff`, `fullNoetherJetCoeff_zero_eq`:
  explicit order-0 coefficient formula for `B^{\mu_1} + K^{\mu_1}`.
* `restrictMatterLagrangian`, `constFieldJet`, `lagrangianJetPartial_restrictMatterLagrangian`,
  `eulerLagrangeExpr_restrictMatterLagrangian`: global matter restriction and equality of
  Euler–Lagrange expressions (`main.tex:298, 311`).

Source discrepancies: None in this base module; see `GaugeCurrentErrata` and
`DiffeoCurrentErrata` for
counterexamples to printed Eqs. `\eqref{labo1}` (`main.tex:288`) and `\eqref{labo2}`
(`main.tex:294`).
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open MeasureTheory Topology Filter
open scoped ContDiff

/-! ### 1. Lowest-Order Vertical Current Coefficients and Boundary Extensions -/

private theorem jetCoeffIter_zero_eq_iteratedPartial {D : ℕ} :
    ∀ {r : ℕ} (γ : Fin r → Fin D)
      (c : (k : ℕ) → (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
      (x : EuclideanSpace ℝ (Fin D)),
      jetCoeffIter γ c 0 Fin.elim0 x = iteratedPartial γ (c 0 Fin.elim0) x
  | 0, _, _, _ => rfl
  | _ + 1, γ, c, x => by
    change partialDeriv (γ 0) (fun y ↦ jetCoeffIter (Fin.tail γ) c 0 Fin.elim0 y) x + 0 =
      partialDeriv (γ 0) (iteratedPartial (Fin.tail γ) (c 0 Fin.elim0)) x
    rw [add_zero, show (fun y ↦ jetCoeffIter (Fin.tail γ) c 0 Fin.elim0 y) =
      iteratedPartial (Fin.tail γ) (c 0 Fin.elim0) from
        funext fun y ↦ jetCoeffIter_zero_eq_iteratedPartial (Fin.tail γ) c y]

/-- Zero-order evaluation of `iteratedPartial` along `Fin.elim0 ∘ finCongr hk`. -/
theorem iteratedPartial_of_val_zero {D M : ℕ} {k : Fin M} (hk : k.1 = 0)
    (g : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial (Fin.elim0 ∘ finCongr hk) g x = g x := by
  rcases k with ⟨v, hv⟩; dsimp only at hk; subst hk; rfl

/-- First-order evaluation of `iteratedPartial` along `(fun _ ↦ ν) ∘ finCongr hk`. -/
theorem iteratedPartial_of_val_one {D M : ℕ} {k : Fin M} (hk : k.1 = 1)
    (ν : Fin D) (g : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial ((fun _ : Fin 1 ↦ ν) ∘ finCongr hk) g x = partialDeriv ν g x := by
  rcases k with ⟨v, hv⟩; dsimp only at hk; subst hk; rfl

/-- Order-0 evaluation of `bVertSummandCoeff`: evaluating `bVertSummandCoeff` at parameter
derivative order `0` yields the iterated partial derivative in Eq. `\eqref{cur}` applied to
`f I a 0 Fin.elim0`. -/
theorem bVertSummandCoeff_zero_eq {D N A m n : ℕ}
    (L : JetFiber D N (n + 1) → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : SymCoeff D N A m) (I : Fin N) (a : Fin A) (j : Fin (n + 1)) (i : Fin (j.1 + 1))
    (β : Fin i.1 → Fin D) (γ : Fin (j.1 - i.1) → Fin D) (μ₁ : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    bVertSummandCoeff L φ f I a j i β γ μ₁ 0 Fin.elim0 x =
      iteratedPartial β (fun y ↦
        lagrangianJetPartial L I ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
          ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
            have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
            change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
          (jetProlongation φ y) *
        iteratedPartial γ (f I a 0 Fin.elim0) y) x := by
  change jetCoeffIter β (fun k₁ γ₁ z ↦
    lagrangianJetPartial L I ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
      ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
        have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
        change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
      (jetProlongation φ z) *
    jetCoeffIter γ (fun k₀ γ₀ w ↦
      if hk₀ : k₀ < m + 1 then f I a ⟨k₀, hk₀⟩ γ₀ w else 0) k₁ γ₁ z) 0 Fin.elim0 x = _
  rw [jetCoeffIter_zero_eq_iteratedPartial]
  congr 1; ext y; congr 1
  exact jetCoeffIter_zero_eq_iteratedPartial γ _ y

/-- **Lowest-order vertical boundary current coefficient (`\eqref{cur}` at `k = 0`)**:
extracting the undifferentiated `ε^a` coefficient from `bVertJetCoeff` reproduces `\eqref{cur}`
evaluated at `δφ_I = f_{Ia}` (`f I a 0 Fin.elim0`). -/
theorem bVertJetCoeff_zero_eq {D N A m n : ℕ}
    (L : JetFiber D N (n + 1) → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : SymCoeff D N A m) (a : Fin A) (μ₁ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    bVertJetCoeff L φ f a 0 (fun _ ↦ μ₁) x =
      ∑ I : Fin N, ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
          ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
            iteratedPartial β (fun y ↦
              lagrangianJetPartial L I ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                  have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                  change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                (jetProlongation φ y) *
              iteratedPartial γ (f I a 0 Fin.elim0) y) x := by
  change symmetrizeTensor (fun α : Fin ((0 : Fin (m + n + 1)).1) → Fin D ↦
      ∑ I : Fin N, ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
          ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
            bVertSummandCoeff L φ f I a j i β γ
              ((fun _ ↦ μ₁) (Fin.last (0 : Fin (m + n + 1)).1))
              (0 : Fin (m + n + 1)).1 α x)
    (Fin.init (fun _ : Fin ((0 : Fin (m + n + 1)).1 + 1) ↦ μ₁)) = _
  have hα : ∀ (σ : Equiv.Perm (Fin ((0 : Fin (m + n + 1)).1)))
      (α : Fin ((0 : Fin (m + n + 1)).1) → Fin D), α ∘ σ = α := fun σ α ↦
    funext fun k ↦ absurd k.2 (by simp)
  have hsym : IsTotallySymmetric (fun α : Fin ((0 : Fin (m + n + 1)).1) → Fin D ↦
      ∑ I : Fin N, ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
          ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
            bVertSummandCoeff L φ f I a j i β γ
              ((fun _ ↦ μ₁) (Fin.last (0 : Fin (m + n + 1)).1))
              (0 : Fin (m + n + 1)).1 α x) := fun σ α ↦ by rw [hα σ α]
  rw [symmetrizeTensor_eq_self hsym]
  have hinit : Fin.init (fun _ : Fin ((0 : Fin (m + n + 1)).1 + 1) ↦ μ₁) = Fin.elim0 :=
    funext fun k ↦ absurd k.2 (by simp)
  rw [hinit]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun γ _ ↦ bVertSummandCoeff_zero_eq L φ f I a j i β γ μ₁ x)

/-- Full parameter-derivative current coefficients for `J^{μ_0} = B^{μ_0} + K^{μ_0}` combining
`bVertJetCoeff`, the spacetime-coordinate variation term `-L δx^{μ_0}` (`ξCoeff`), and the
invariance boundary-term coefficients `kCoeff` (`\eqref{cur}`, `\eqref{bumba}`). -/
noncomputable def fullNoetherJetCoeff {D N A m n : ℕ}
    (L : JetFiber D N (n + 1) → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : SymCoeff D N A m) (ξCoeff kCoeff : CurrentCoeff D A (m + n)) :
    CurrentCoeff D A (m + n) :=
  fun a i μ x ↦ bVertJetCoeff L φ f a i μ x - L (jetProlongation φ x) * ξCoeff a i μ x +
    kCoeff a i μ x

/-- Pointwise evaluation equation for `fullNoetherJetCoeff`. -/
theorem fullNoetherJetCoeff_apply {D N A m n : ℕ}
    (L : JetFiber D N (n + 1) → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : SymCoeff D N A m) (ξCoeff kCoeff : CurrentCoeff D A (m + n))
    (a : Fin A) (i : Fin (m + n + 1)) (μ : Fin (i.1 + 1) → Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    fullNoetherJetCoeff L φ f ξCoeff kCoeff a i μ x =
      bVertJetCoeff L φ f a i μ x - L (jetProlongation φ x) * ξCoeff a i μ x +
        kCoeff a i μ x :=
  rfl

/-- `fullNoetherJetCoeff` is `C^∞` for smooth `L`, `φ`, `f`, `ξCoeff`, `kCoeff`. -/
theorem contDiff_top_fullNoetherJetCoeff {D N A m n : ℕ}
    {L : JetFiber D N (n + 1) → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    {f : SymCoeff D N A m} (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    {ξCoeff kCoeff : CurrentCoeff D A (m + n)}
    (hξ : ∀ a i μ, ContDiff ℝ ∞ (ξCoeff a i μ))
    (hk : ∀ a i μ, ContDiff ℝ ∞ (kCoeff a i μ))
    (a : Fin A) (i : Fin (m + n + 1)) (μ : Fin (i.1 + 1) → Fin D) :
    ContDiff ℝ ∞ (fullNoetherJetCoeff L φ f ξCoeff kCoeff a i μ) :=
  ((contDiff_top_bVertJetCoeff hL hφ hf a i μ).sub
    ((hL.comp (contDiff_top_jetProlongation hφ)).mul (hξ a i μ))).add (hk a i μ)

/-- `fullNoetherJetCoeff` preserves prefix symmetry when `ξCoeff` and `kCoeff` are
prefix-symmetric. -/
theorem isPrefixSymmetric_fullNoetherJetCoeff {D N A m n : ℕ}
    (L : JetFiber D N (n + 1) → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : SymCoeff D N A m) {ξCoeff kCoeff : CurrentCoeff D A (m + n)}
    (hξ_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ ξCoeff a i μ x))
    (hk_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ kCoeff a i μ x))
    (a : Fin A) (i : Fin (m + n + 1)) (x : EuclideanSpace ℝ (Fin D)) :
    IsPrefixSymmetric (fun μ ↦ fullNoetherJetCoeff L φ f ξCoeff kCoeff a i μ x) := by
  intro σ μ ν; simp only [fullNoetherJetCoeff_apply]
  have h1 := isPrefixSymmetric_bVertJetCoeff L φ f a i x σ μ ν
  have h2 := hξ_pref a i x σ μ ν
  have h3 := hk_pref a i x σ μ ν
  dsimp only at h1 h2 h3
  rw [h1, h2, h3]

/-- Expansion of `noetherCurrent` into `expandedCurrent (fullNoetherJetCoeff ...)`. -/
theorem expandedCurrent_fullNoetherJetCoeff {D N A m n : ℕ}
    {L : JetFiber D N (n + 1) → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    {f : SymCoeff D N A m} (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (ξCoeff kCoeff : CurrentCoeff D A (m + n))
    {ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ} (hε : ∀ a, ContDiff ℝ ∞ (ε a))
    (μ₀ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    expandedCurrent (fullNoetherJetCoeff L φ f ξCoeff kCoeff) ε μ₀ x =
      noetherCurrent
        (boundaryCurrentB L φ (localSymmetryVariation f ε) (expandedCurrent ξCoeff ε))
        (expandedCurrent kCoeff ε) μ₀ x := by
  rw [noetherCurrent_apply, boundaryCurrentB_apply,
    boundaryCurrentBVert_eq_expandedCurrent hL hφ hf hε]
  simp only [expandedCurrent_apply, fullNoetherJetCoeff_apply]
  have hLpull : L (jetProlongation φ x) * ∑ a : Fin A, ∑ i : Fin (m + n + 1),
        ∑ α : Fin i.1 → Fin D, ξCoeff a i (Fin.snoc α μ₀) x * iteratedPartial α (ε a) x =
      ∑ a : Fin A, ∑ i : Fin (m + n + 1), ∑ α : Fin i.1 → Fin D,
        (L (jetProlongation φ x) * ξCoeff a i (Fin.snoc α μ₀) x) *
          iteratedPartial α (ε a) x := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hLpull]; simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- Explicit order-0 formula for `fullNoetherJetCoeff`:
`j_a^{μ_1} = bVertJetCoeff_a^{μ_1} - L ξ_a^{μ_1} + k_a^{μ_1}`. -/
theorem fullNoetherJetCoeff_zero_eq {D N A m n : ℕ}
    (L : JetFiber D N (n + 1) → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : SymCoeff D N A m) (ξCoeff kCoeff : CurrentCoeff D A (m + n))
    (a : Fin A) (μ₁ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    fullNoetherJetCoeff L φ f ξCoeff kCoeff a 0 (fun _ ↦ μ₁) x =
      (∑ I : Fin N, ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
          ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
            iteratedPartial β (fun y ↦
              lagrangianJetPartial L I ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                  have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                  change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                (jetProlongation φ y) *
              iteratedPartial γ (f I a 0 Fin.elim0) y) x) -
      L (jetProlongation φ x) * ξCoeff a 0 (fun _ ↦ μ₁) x +
      kCoeff a 0 (fun _ ↦ μ₁) x := by
  rw [fullNoetherJetCoeff_apply, bVertJetCoeff_zero_eq]

/-! ### 2. Restriction to Background-Free Global Matter Theories (`main.tex:298, 311`) -/

/-- Autonomous global matter Lagrangian obtained by freezing the first `M` gauge/metric slots to a
constant jet fiber element `j_const` (such as `A_μ^a = 0` or `g_{μν} = η_{μν}`). -/
def restrictMatterLagrangian {D M N_m n : ℕ} (L_m : JetFiber D (M + N_m) n → ℝ)
    (j_const : JetFiber D M n) (j_m : JetFiber D N_m n) : ℝ :=
  L_m (Fin.append j_const j_m)

/-- Pointwise evaluation equation for `restrictMatterLagrangian`. -/
theorem restrictMatterLagrangian_apply {D M N_m n : ℕ} (L_m : JetFiber D (M + N_m) n → ℝ)
    (j_const : JetFiber D M n) (j_m : JetFiber D N_m n) :
    restrictMatterLagrangian L_m j_const j_m = L_m (Fin.append j_const j_m) := rfl

private noncomputable def appendConstJetCLM {D M N_m n : ℕ} :
    JetFiber D N_m n →L[ℝ] JetFiber D (M + N_m) n where
  toFun j_m := Fin.append 0 j_m
  map_add' _ _ := by ext I k α; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) I
  map_smul' _ _ := by ext I k α; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) I
  cont := continuous_pi fun I ↦ continuous_pi fun k ↦ continuous_pi fun α ↦ by
    refine Fin.addCases (fun I₁ ↦ ?_) (fun I₂ ↦ ?_) I
    · simpa only [Fin.append_left] using continuous_const
    · change Continuous (fun j_m : JetFiber D N_m n ↦ Fin.append (0 : JetFiber D M n) j_m
        (Fin.natAdd M I₂) k α)
      simp_rw [Fin.append_right]
      exact (continuous_apply α).comp ((continuous_apply k).comp (continuous_apply I₂))

private theorem appendConstJetCLM_jetUnit {D M N_m n : ℕ}
    (I : Fin N_m) (k : Fin (n + 1)) (α : Fin k → Fin D) :
    appendConstJetCLM (M := M) (jetUnit I k α) =
      jetUnit (D := D) (N := M + N_m) (n := n) (Fin.natAdd M I) k α := by
  ext J k' μ'
  refine Fin.addCases (fun J₁ ↦ ?_) (fun J₂ ↦ ?_) J
  · have hne : Fin.castAdd N_m J₁ ≠ Fin.natAdd M I := fun h ↦ by
      have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
    simp only [appendConstJetCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Fin.append_left, Pi.zero_apply, jetUnit_apply_of_ne_field hne]
  · simp only [appendConstJetCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Fin.append_right, jetUnit_apply, Fin.natAdd_inj]

/-- Constant field configurations `φ_c` (`∀ a x, φ_c a x = c a`) have `x`-independent jet
prolongations. -/
def constFieldJet {D M n : ℕ} (c : Fin M → ℝ) : JetFiber D M n :=
  fun I k _ ↦ if k.1 = 0 then c I else 0

private theorem iteratedPartial_const_of_pos {D : ℕ} :
    ∀ {r : ℕ}, 0 < r → ∀ (μ : Fin r → Fin D) (c : ℝ) (y : EuclideanSpace ℝ (Fin D)),
      iteratedPartial μ (fun _ ↦ c) y = 0
  | 0, hr, _, _, _ => by omega
  | r' + 1, _, μ, c, y => by
    cases r' with
    | zero => exact partialDeriv_const (μ 0) c y
    | succ r'' =>
      change partialDeriv (μ 0) (iteratedPartial (Fin.tail μ) (fun _ ↦ c)) y = 0
      rw [show iteratedPartial (Fin.tail μ) (fun _ ↦ c) = fun _ ↦ (0 : ℝ) from
        funext fun z ↦ iteratedPartial_const_of_pos (Nat.succ_pos _) (Fin.tail μ) c z]
      exact partialDeriv_const (μ 0) 0 y

private theorem jetProlongation_const_eq_constFieldJet {D M n : ℕ} (c : Fin M → ℝ)
    (y : EuclideanSpace ℝ (Fin D)) :
    jetProlongation (n := n) (fun I _ ↦ c I) y = constFieldJet c := by
  ext I ⟨v, hv⟩ μ; simp only [jetProlongation_apply, constFieldJet]
  by_cases hv0 : v = 0
  · subst hv0; simp only [↓reduceIte]; rfl
  · simp only [hv0, ↓reduceIte]
    exact iteratedPartial_const_of_pos (Nat.pos_of_ne_zero hv0) μ (c I) y

/-- Appending `constFieldJet c` with the prolongation of `φ_m` yields the prolongation of the
appended constant-plus-matter field configuration. -/
theorem append_const_jetProlongation {D M N_m n : ℕ} (c : Fin M → ℝ)
    (φ_m : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin D)) :
    Fin.append (constFieldJet (D := D) (n := n) c) (jetProlongation (n := n) φ_m y) =
      jetProlongation (n := n) (Fin.append (fun I _ ↦ c I) φ_m) y := by
  ext I k μ; refine Fin.addCases (fun I₁ ↦ ?_) (fun I₂ ↦ ?_) I
  · rw [Fin.append_left, jetProlongation_apply, Fin.append_left,
      ← jetProlongation_const_eq_constFieldJet (n := n) c y]
    rfl
  · simp only [Fin.append_right, jetProlongation_apply]

/-- `restrictMatterLagrangian` inherits `C^∞` smoothness from `L_m`. -/
theorem contDiff_top_restrictMatterLagrangian {D M N_m n : ℕ}
    {L_m : JetFiber D (M + N_m) n → ℝ} (hLm : ContDiff ℝ ∞ L_m) (j_const : JetFiber D M n) :
    ContDiff ℝ ∞ (restrictMatterLagrangian L_m j_const) := by
  have heq : restrictMatterLagrangian L_m j_const =
      fun j_m ↦ L_m (Fin.append j_const 0 + appendConstJetCLM j_m) := by
    ext j_m; rw [restrictMatterLagrangian_apply]; congr 1
    ext I k α; refine Fin.addCases (fun I₁ ↦ by simp [appendConstJetCLM])
      (fun I₂ ↦ by simp [appendConstJetCLM]) I
  rw [heq]; exact hLm.comp (contDiff_const.add (appendConstJetCLM (M := M)).contDiff)

/-- Specialization of `lagrangianJetPartial` along `Fin.append (fun I _ ↦ c I) φ_m` matches
`lagrangianJetPartial (restrictMatterLagrangian L_m (constFieldJet c))` (`main.tex:298`). -/
theorem lagrangianJetPartial_restrictMatterLagrangian {D M N_m n : ℕ}
    {L_m : JetFiber D (M + N_m) n → ℝ} (hLm : ContDiff ℝ ∞ L_m)
    (c : Fin M → ℝ) (φ_m : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ)
    (I : Fin N_m) (k : Fin (n + 1)) (μ : Fin k → Fin D) (y : EuclideanSpace ℝ (Fin D)) :
    lagrangianJetPartial (restrictMatterLagrangian L_m (constFieldJet c)) I k μ
        (jetProlongation φ_m y) =
      lagrangianJetPartial L_m (Fin.natAdd M I) k μ
        (jetProlongation (Fin.append (fun I₁ _ ↦ c I₁) φ_m) y) := by
  simp only [lagrangianJetPartial_apply, symmetrizeTensor_apply]
  congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcomp : restrictMatterLagrangian L_m (constFieldJet c) =
      fun j_m ↦ L_m (Fin.append (constFieldJet c) 0 + appendConstJetCLM j_m) := by
    ext j_m; rw [restrictMatterLagrangian_apply]; congr 1
    ext J k' α'; refine Fin.addCases (fun J₁ ↦ by simp [appendConstJetCLM])
      (fun J₂ ↦ by simp [appendConstJetCLM]) J
  have hfd : HasFDerivAt (restrictMatterLagrangian L_m (constFieldJet c))
      ((fderiv ℝ L_m (Fin.append (constFieldJet c) (jetProlongation φ_m y))).comp
        (appendConstJetCLM (M := M))) (jetProlongation φ_m y) := by
    rw [hcomp]
    have hlin : HasFDerivAt
        (fun j_m : JetFiber D N_m n ↦ Fin.append (constFieldJet c) 0 + appendConstJetCLM j_m)
        (appendConstJetCLM (M := M)) (jetProlongation φ_m y) :=
      (appendConstJetCLM (M := M)).hasFDerivAt.const_add _
    have hpt : (Fin.append (constFieldJet (n := n) c) 0 +
        appendConstJetCLM (jetProlongation (n := n) φ_m y) : JetFiber D (M + N_m) n) =
        Fin.append (constFieldJet (n := n) c) (jetProlongation (n := n) φ_m y) := by
      ext J k' α'; refine Fin.addCases (fun J₁ ↦ by simp [appendConstJetCLM])
        (fun J₂ ↦ by simp [appendConstJetCLM]) J
    have hcomp_deriv := (hLm.differentiable (by simp) _).hasFDerivAt.comp
      (jetProlongation φ_m y) hlin
    rw [hpt] at hcomp_deriv
    exact hcomp_deriv
  rw [hfd.fderiv, ContinuousLinearMap.comp_apply, appendConstJetCLM_jetUnit,
    append_const_jetProlongation]

/-- Setting `A_μ^a = 0` or `g_{μν} = η_{μν}` in the matter Euler–Lagrange expressions recovers
the Euler–Lagrange expressions of the global matter Lagrangian (`main.tex:311`). -/
theorem eulerLagrangeExpr_restrictMatterLagrangian {D M N_m n : ℕ}
    {L_m : JetFiber D (M + N_m) n → ℝ} (hLm : ContDiff ℝ ∞ L_m)
    (c : Fin M → ℝ) (φ_m : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ)
    (I : Fin N_m) (x : EuclideanSpace ℝ (Fin D)) :
    eulerLagrangeExpr (restrictMatterLagrangian L_m (constFieldJet c)) φ_m I x =
      eulerLagrangeExpr L_m (Fin.append (fun I₁ _ ↦ c I₁) φ_m) (Fin.natAdd M I) x := by
  simp only [eulerLagrangeExpr_apply]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg _ (Finset.sum_congr rfl fun μ _ ↦ ?_)
  exact congrArg (iteratedPartial μ · x) (funext fun y ↦
    lagrangianJetPartial_restrictMatterLagrangian hLm c φ_m I k μ y)

end Papers.arxiv_2508_10540
