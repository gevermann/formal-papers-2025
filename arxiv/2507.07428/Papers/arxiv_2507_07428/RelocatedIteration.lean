module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Heinz H. Bauschke, Minh N.
   Dao, Matthew K. Tam, "Relocated Fixed-Point Iterations with Applications to Variable Stepsize
   Resolvent Splitting", arXiv:2507.07428v3, https://arxiv.org/abs/2507.07428v3. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07428.Preliminaries
public import Papers.arxiv_2507_07428.ParametricDemiclosed
public import Mathlib.Analysis.InnerProductSpace.l2Space

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Relocated Fixed-Point Iterations and Abstract Convergence

Formalization of Section 4.1 of Atenas, Bauschke, Dao, and Tam (`arXiv:2507.07428v3`):
`Definition 4.1` (`IsFixedPointRelocator`), `Remark 4.2` (non-uniqueness outside fixed-point sets),
`Remark 4.3` (identity and inverse laws `IsFixedPointRelocator.self_eq` and
`IsFixedPointRelocator.inv_eq`), `Assumption 4.4` (`HasUniformAveraged` and
`IsJointlyContinuousOn`), `relocatedIter`, `Theorem 4.5` (abstract convergence), and `Remark 4.6`
(Zarantonello's counterexample on `ℓ²(ℕ)`).
-/

@[expose] public section

namespace Papers.arxiv_2507_07428

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

section FixedPointRelocator

variable {X : Type*}

/-- Given a nonempty parameter set `Γ ⊆ (0, ∞)` and a family `T : ℝ → X → X`, `Q : ℝ → ℝ → X → X`
defines *fixed-point relocators* for `T` with Lipschitz constants `L : ℝ → ℝ → ℝ` in `[1, ∞)` if
for all `γ, δ, ε ∈ Γ`:
(i) `Q δ γ` restricts to a bijection from `Fix (T γ)` to `Fix (T δ)`,
(ii) `δ ↦ Q δ γ x` is continuous on `Γ` for every `x ∈ Fix (T γ)`,
(iii) `Q ε δ (Q δ γ x) = Q ε γ x` for every `x ∈ Fix (T γ)`, and
(iv) `1 ≤ L δ γ` and `Q δ γ` is `(L δ γ)`-Lipschitz continuous on `X`. -/
def IsFixedPointRelocator [PseudoMetricSpace X] (Γ : Set ℝ) (T : ℝ → X → X)
    (Q : ℝ → ℝ → X → X) (L : ℝ → ℝ → ℝ) : Prop :=
  Γ.Nonempty ∧ Γ ⊆ Set.Ioi (0 : ℝ) ∧
    (∀ γ ∈ Γ, ∀ δ ∈ Γ,
      Set.BijOn (Q δ γ) (Function.fixedPoints (T γ)) (Function.fixedPoints (T δ))) ∧
    (∀ γ ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ), ContinuousOn (fun δ ↦ Q δ γ x) Γ) ∧
    (∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ ε ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ),
      Q ε δ (Q δ γ x) = Q ε γ x) ∧
    (∀ γ ∈ Γ, ∀ δ ∈ Γ, 1 ≤ L δ γ ∧ LipschitzWith (Real.toNNReal (L δ γ)) (Q δ γ))

/-- Definitional equality for `IsFixedPointRelocator`. -/
theorem isFixedPointRelocator_def [PseudoMetricSpace X] (Γ : Set ℝ) (T : ℝ → X → X)
    (Q : ℝ → ℝ → X → X) (L : ℝ → ℝ → ℝ) :
    IsFixedPointRelocator Γ T Q L = (Γ.Nonempty ∧ Γ ⊆ Set.Ioi (0 : ℝ) ∧
      (∀ γ ∈ Γ, ∀ δ ∈ Γ, Set.BijOn (Q δ γ)
        (Function.fixedPoints (T γ)) (Function.fixedPoints (T δ))) ∧
      (∀ γ ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ), ContinuousOn (fun δ ↦ Q δ γ x) Γ) ∧
      (∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ ε ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ),
        Q ε δ (Q δ γ x) = Q ε γ x) ∧
      (∀ γ ∈ Γ, ∀ δ ∈ Γ, 1 ≤ L δ γ ∧ LipschitzWith (Real.toNNReal (L δ γ)) (Q δ γ))) := rfl

/-- Characterization of `IsFixedPointRelocator`. -/
@[simp, grind =]
theorem isFixedPointRelocator_iff [PseudoMetricSpace X] {Γ : Set ℝ} {T : ℝ → X → X}
    {Q : ℝ → ℝ → X → X} {L : ℝ → ℝ → ℝ} :
    IsFixedPointRelocator Γ T Q L ↔ Γ.Nonempty ∧ Γ ⊆ Set.Ioi (0 : ℝ) ∧
      (∀ γ ∈ Γ, ∀ δ ∈ Γ, Set.BijOn (Q δ γ)
        (Function.fixedPoints (T γ)) (Function.fixedPoints (T δ))) ∧
      (∀ γ ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ), ContinuousOn (fun δ ↦ Q δ γ x) Γ) ∧
      (∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ ε ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ),
        Q ε δ (Q δ γ x) = Q ε γ x) ∧
      (∀ γ ∈ Γ, ∀ δ ∈ Γ, 1 ≤ L δ γ ∧ LipschitzWith (Real.toNNReal (L δ γ)) (Q δ γ)) := Iff.rfl

section RelocatorAPI

variable [PseudoMetricSpace X] {Γ : Set ℝ} {T : ℝ → X → X} {Q : ℝ → ℝ → X → X}
  {L : ℝ → ℝ → ℝ}

/-- The parameter set `Γ` of a fixed-point relocator is nonempty. -/
theorem IsFixedPointRelocator.nonempty_param (hQ : IsFixedPointRelocator Γ T Q L) :
    Γ.Nonempty := hQ.1

/-- Every parameter in `Γ` is strictly positive. -/
theorem IsFixedPointRelocator.pos_of_mem (hQ : IsFixedPointRelocator Γ T Q L) {γ : ℝ}
    (hγ : γ ∈ Γ) : 0 < γ := hQ.2.1 hγ

/-- `Q δ γ` restricts to a bijection between `Fix (T γ)` and `Fix (T δ)`. -/
theorem IsFixedPointRelocator.bijOn (hQ : IsFixedPointRelocator Γ T Q L) {γ δ : ℝ}
    (hγ : γ ∈ Γ) (hδ : δ ∈ Γ) :
    Set.BijOn (Q δ γ) (Function.fixedPoints (T γ)) (Function.fixedPoints (T δ)) :=
  hQ.2.2.1 γ hγ δ hδ

/-- `Q δ γ` maps fixed points of `T γ` into fixed points of `T δ`. -/
theorem IsFixedPointRelocator.mapsTo (hQ : IsFixedPointRelocator Γ T Q L) {γ δ : ℝ}
    (hγ : γ ∈ Γ) (hδ : δ ∈ Γ) {x : X} (hx : x ∈ Function.fixedPoints (T γ)) :
    Q δ γ x ∈ Function.fixedPoints (T δ) := (hQ.bijOn hγ hδ).mapsTo hx

/-- For every fixed point `x ∈ Fix (T γ)`, `δ ↦ Q δ γ x` is continuous on `Γ`. -/
theorem IsFixedPointRelocator.continuousOn (hQ : IsFixedPointRelocator Γ T Q L) {γ : ℝ}
    (hγ : γ ∈ Γ) {x : X} (hx : x ∈ Function.fixedPoints (T γ)) :
    ContinuousOn (fun δ ↦ Q δ γ x) Γ := hQ.2.2.2.1 γ hγ x hx

/-- Semigroup composition law of a fixed-point relocator on `Fix (T γ)`. -/
theorem IsFixedPointRelocator.semigroup (hQ : IsFixedPointRelocator Γ T Q L) {γ δ ε : ℝ}
    (hγ : γ ∈ Γ) (hδ : δ ∈ Γ) (hε : ε ∈ Γ) {x : X} (hx : x ∈ Function.fixedPoints (T γ)) :
    Q ε δ (Q δ γ x) = Q ε γ x := hQ.2.2.2.2.1 γ hγ δ hδ ε hε x hx

/-- Every Lipschitz constant `L δ γ` of a fixed-point relocator satisfies `1 ≤ L δ γ`. -/
theorem IsFixedPointRelocator.one_le_lip (hQ : IsFixedPointRelocator Γ T Q L) {γ δ : ℝ}
    (hγ : γ ∈ Γ) (hδ : δ ∈ Γ) : 1 ≤ L δ γ := (hQ.2.2.2.2.2 γ hγ δ hδ).1

/-- `Q δ γ` is `L δ γ`-Lipschitz continuous on `X`. -/
theorem IsFixedPointRelocator.lipschitzWith (hQ : IsFixedPointRelocator Γ T Q L) {γ δ : ℝ}
    (hγ : γ ∈ Γ) (hδ : δ ∈ Γ) : LipschitzWith (Real.toNNReal (L δ γ)) (Q δ γ) :=
  (hQ.2.2.2.2.2 γ hγ δ hδ).2

/-- On `Fix (T γ)`, `Q γ γ` acts as the identity, deduced from `BijOn` and the semigroup law. -/
theorem IsFixedPointRelocator.self_eq (hQ : IsFixedPointRelocator Γ T Q L) {γ : ℝ}
    (hγ : γ ∈ Γ) {x : X} (hx : x ∈ Function.fixedPoints (T γ)) : Q γ γ x = x := by
  obtain ⟨y, hy, hyx⟩ := (hQ.bijOn hγ hγ).surjOn hx
  rw [← hyx, hQ.semigroup hγ hγ hγ hy]

/-- On `Fix (T γ)`, `Q γ δ` is the left inverse of `Q δ γ`, deduced from `BijOn` and the
semigroup law. -/
theorem IsFixedPointRelocator.inv_eq (hQ : IsFixedPointRelocator Γ T Q L) {γ δ : ℝ}
    (hγ : γ ∈ Γ) (hδ : δ ∈ Γ) {x : X} (hx : x ∈ Function.fixedPoints (T γ)) :
    Q γ δ (Q δ γ x) = x := by rw [hQ.semigroup hγ hδ hγ hx, hQ.self_eq hγ hx]

/-- Any Lipschitz family `Q'` agreeing with a fixed-point relocator `Q` on `Fix (T γ)` for all
`γ, δ ∈ Γ` also defines a fixed-point relocator for `T`. -/
theorem IsFixedPointRelocator.congr_fixedPoints (hQ : IsFixedPointRelocator Γ T Q L)
    {Q' : ℝ → ℝ → X → X} {L' : ℝ → ℝ → ℝ}
    (heq : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ), Q' δ γ x = Q δ γ x)
    (hL' : ∀ γ ∈ Γ, ∀ δ ∈ Γ, 1 ≤ L' δ γ ∧ LipschitzWith (Real.toNNReal (L' δ γ)) (Q' δ γ)) :
    IsFixedPointRelocator Γ T Q' L' := by
  refine ⟨hQ.nonempty_param, hQ.2.1,
    fun γ hγ δ hδ ↦ (hQ.bijOn hγ hδ).congr fun x hx ↦ (heq γ hγ δ hδ x hx).symm,
    fun γ hγ x hx ↦ (hQ.continuousOn hγ hx).congr fun δ hδ ↦ heq γ hγ δ hδ x hx,
    fun γ hγ δ hδ ε hε x hx ↦ ?_, hL'⟩
  rw [heq γ hγ δ hδ x hx, heq δ hδ ε hε _ (hQ.mapsTo hγ hδ hx), heq γ hγ ε hε x hx,
    hQ.semigroup hγ hδ hε hx]

end RelocatorAPI

/-- Norm-Lipschitz bound for a fixed-point relocator on a normed additive commutative group. -/
theorem IsFixedPointRelocator.norm_sub_le {E : Type*} [NormedAddCommGroup E]
    {Γ : Set ℝ} {T : ℝ → E → E} {Q : ℝ → ℝ → E → E} {L : ℝ → ℝ → ℝ}
    (hQ : IsFixedPointRelocator Γ T Q L) {γ δ : ℝ} (hγ : γ ∈ Γ) (hδ : δ ∈ Γ) (x y : E) :
    ‖Q δ γ x - Q δ γ y‖ ≤ L δ γ * ‖x - y‖ := by
  have hd := (hQ.lipschitzWith hγ hδ).dist_le_mul x y
  rwa [Real.coe_toNNReal _ (zero_le_one.trans (hQ.one_le_lip hγ hδ)),
    dist_eq_norm, dist_eq_norm] at hd

/-- On any nontrivial real normed space, two distinct fixed-point relocators `Q` and `Q'` on
`Γ = (0, ∞)` agree on every fixed-point set `Fix (T γ)` while differing outside `Fix (T γ)`. -/
theorem exists_distinct_isFixedPointRelocator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (Γ : Set ℝ) (T : ℝ → E → E) (Q Q' : ℝ → ℝ → E → E) (L : ℝ → ℝ → ℝ),
      IsFixedPointRelocator Γ T Q L ∧ IsFixedPointRelocator Γ T Q' L ∧
        (∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ), Q' δ γ x = Q δ γ x) ∧
        ∃ γ ∈ Γ, ∃ δ ∈ Γ, Q' δ γ ≠ Q δ γ := by
  let Γ : Set ℝ := Set.Ioi 0
  let T : ℝ → E → E := fun _ _ ↦ 0
  let Q : ℝ → ℝ → E → E := fun _ _ x ↦ x
  let Q' : ℝ → ℝ → E → E := fun _ _ x ↦ (2⁻¹ : ℝ) • x
  let L : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hfix : ∀ γ : ℝ, Function.fixedPoints (T γ) = ({0} : Set E) :=
    fun γ ↦ by ext x; simp [T, Function.IsFixedPt, eq_comm]
  have hQ : IsFixedPointRelocator Γ T Q L :=
    ⟨⟨1, one_pos⟩, Subset.rfl, fun γ _ δ _ ↦ by rw [hfix γ]; exact bijOn_id _,
      fun _ _ _ _ ↦ continuousOn_const, fun _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨le_rfl, by
        simpa [L] using LipschitzWith.of_dist_le_mul (K := 1) fun _ _ ↦ by simp [Q]⟩⟩
  have heq : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ), Q' δ γ x = Q δ γ x :=
    fun γ _ δ _ x hx ↦ by rw [hfix γ, mem_singleton_iff] at hx; subst hx; simp [Q', Q]
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨Γ, T, Q, Q', L, hQ, hQ.congr_fixedPoints heq fun _ _ _ _ ↦ ⟨le_rfl, ?_⟩, heq,
    1, one_pos, 1, one_pos, fun h ↦ ?_⟩
  · simpa [L] using LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
        show Q' 1 1 x - Q' 1 1 y = (2⁻¹ : ℝ) • (x - y) from (smul_sub _ x y).symm,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_nonneg (x - y)]
  · have hnorm := congrArg norm (congrFun h v)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hnorm
    linarith [norm_pos_iff.mpr hv]

end FixedPointRelocator

section AssumptionsAndIter

variable {X : Type*}

/-- Uniform averagedness: there exists `α ∈ (0, 1)` such that `T γ` is `α`-averaged for every
`γ ∈ Γ`. -/
def HasUniformAveraged [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (Γ : Set ℝ) (T : ℝ → X → X) : Prop :=
  ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ γ ∈ Γ, IsAveraged α (T γ)

/-- Definitional equality for `HasUniformAveraged`. -/
theorem hasUniformAveraged_def [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (Γ : Set ℝ) (T : ℝ → X → X) :
    HasUniformAveraged Γ T = (∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ γ ∈ Γ, IsAveraged α (T γ)) := rfl

/-- Characterization of `HasUniformAveraged`. -/
@[simp, grind =]
theorem hasUniformAveraged_iff [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {Γ : Set ℝ} {T : ℝ → X → X} :
    HasUniformAveraged Γ T ↔ ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ γ ∈ Γ, IsAveraged α (T γ) := Iff.rfl

/-- Every family satisfying `HasUniformAveraged Γ T` is `1`-Lipschitz at each `γ ∈ Γ`. -/
theorem HasUniformAveraged.lipschitzWith_one [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {Γ : Set ℝ} {T : ℝ → X → X} (hT : HasUniformAveraged Γ T) {γ : ℝ} (hγ : γ ∈ Γ) :
    LipschitzWith 1 (T γ) := by obtain ⟨_, -, hTα⟩ := hT; exact (hTα γ hγ).lipschitzWith_one

/-- Joint continuity on `X × Γ`: `(x, γ) ↦ T γ x` is jointly continuous on `Set.univ ×ˢ Γ`. -/
def IsJointlyContinuousOn [TopologicalSpace X] (Γ : Set ℝ) (T : ℝ → X → X) : Prop :=
  ContinuousOn (fun p : X × ℝ ↦ T p.2 p.1) (Set.univ ×ˢ Γ)

/-- Definitional equality for `IsJointlyContinuousOn`. -/
theorem isJointlyContinuousOn_def [TopologicalSpace X] (Γ : Set ℝ) (T : ℝ → X → X) :
    IsJointlyContinuousOn Γ T = ContinuousOn (fun p : X × ℝ ↦ T p.2 p.1) (Set.univ ×ˢ Γ) := rfl

/-- Characterization of `IsJointlyContinuousOn`. -/
@[simp, grind =]
theorem isJointlyContinuousOn_iff [TopologicalSpace X] {Γ : Set ℝ} {T : ℝ → X → X} :
    IsJointlyContinuousOn Γ T ↔ ContinuousOn (fun p : X × ℝ ↦ T p.2 p.1) (Set.univ ×ˢ Γ) :=
  Iff.rfl

/-- Joint continuity on `X × Γ` implies parameter continuity `γ ↦ T γ x` on `Γ`. -/
theorem IsJointlyContinuousOn.continuousOn_param [TopologicalSpace X] {Γ : Set ℝ}
    {T : ℝ → X → X} (hT : IsJointlyContinuousOn Γ T) (x : X) : ContinuousOn (fun γ ↦ T γ x) Γ :=
  hT.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hγ ↦ ⟨Set.mem_univ x, hγ⟩

/-- Relocated fixed-point iteration starting at `x₀` with step
`x_{n+1} = Q_{γ_{n+1}←γ_n}(T_{γ_n}(x_n))`. -/
def relocatedIter (Q : ℝ → ℝ → X → X) (T : ℝ → X → X) (γ : ℕ → ℝ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 => Q (γ (n + 1)) (γ n) (T (γ n) (relocatedIter Q T γ x₀ n))

/-- Stepwise definitional equation for `relocatedIter`. -/
theorem relocatedIter_def (Q : ℝ → ℝ → X → X) (T : ℝ → X → X) (γ : ℕ → ℝ) (x₀ : X) :
    ∀ n : ℕ, relocatedIter Q T γ x₀ n = match n with
      | 0 => x₀ | m + 1 => Q (γ (m + 1)) (γ m) (T (γ m) (relocatedIter Q T γ x₀ m))
  | 0 => rfl | _ + 1 => rfl

/-- Initial value of `relocatedIter` at index `0`. -/
@[simp, grind =]
theorem relocatedIter_zero (Q : ℝ → ℝ → X → X) (T : ℝ → X → X) (γ : ℕ → ℝ) (x₀ : X) :
    relocatedIter Q T γ x₀ 0 = x₀ := rfl

/-- Recursive step of `relocatedIter` at index `n + 1`. -/
@[simp, grind =]
theorem relocatedIter_succ (Q : ℝ → ℝ → X → X) (T : ℝ → X → X) (γ : ℕ → ℝ) (x₀ : X) (n : ℕ) :
    relocatedIter Q T γ x₀ (n + 1) =
      Q (γ (n + 1)) (γ n) (T (γ n) (relocatedIter Q T γ x₀ n)) := rfl

end AssumptionsAndIter

section AbstractConvergence

private def relocatedAnchor {X : Type*} (Q : ℝ → ℝ → X → X) (γ : ℕ → ℝ) (γbar : ℝ)
    (c : X) : ℕ → X
  | 0 => Q (γ 0) γbar c
  | n + 1 => Q (γ (n + 1)) (γ n) (relocatedAnchor Q γ γbar c n)

private lemma relocatedAnchor_mem_fixedPoints {X : Type*} [PseudoMetricSpace X] {Γ : Set ℝ}
    {T : ℝ → X → X} {Q : ℝ → ℝ → X → X} {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L)
    {γ : ℕ → ℝ} {γbar : ℝ} (hγ_mem : ∀ n, γ n ∈ Γ) (hγbar : γbar ∈ Γ) {c : X}
    (hc : c ∈ Function.fixedPoints (T γbar)) :
    ∀ n : ℕ, relocatedAnchor Q γ γbar c n ∈ Function.fixedPoints (T (γ n))
  | 0 => hQ.mapsTo hγbar (hγ_mem 0) hc
  | n + 1 =>
    hQ.mapsTo (hγ_mem n) (hγ_mem (n + 1)) (relocatedAnchor_mem_fixedPoints hQ hγ_mem hγbar hc n)

private lemma relocatedAnchor_eq_zero_step {X : Type*} [PseudoMetricSpace X] {Γ : Set ℝ}
    {T : ℝ → X → X} {Q : ℝ → ℝ → X → X} {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L)
    {γ : ℕ → ℝ} {γbar : ℝ} (hγ_mem : ∀ n, γ n ∈ Γ) (hγbar : γbar ∈ Γ) {c : X}
    (hc : c ∈ Function.fixedPoints (T γbar)) :
    ∀ n : ℕ, relocatedAnchor Q γ γbar c n = Q (γ n) (γ 0) (relocatedAnchor Q γ γbar c 0)
  | 0 => (hQ.self_eq (hγ_mem 0) (relocatedAnchor_mem_fixedPoints hQ hγ_mem hγbar hc 0)).symm
  | n + 1 => by
    change Q (γ (n + 1)) (γ n) (relocatedAnchor Q γ γbar c n) =
      Q (γ (n + 1)) (γ 0) (relocatedAnchor Q γ γbar c 0)
    rw [relocatedAnchor_eq_zero_step hQ hγ_mem hγbar hc n, hQ.semigroup (hγ_mem 0) (hγ_mem n)
      (hγ_mem (n + 1)) (relocatedAnchor_mem_fixedPoints hQ hγ_mem hγbar hc 0)]

private lemma relocatedAnchor_tendsto {X : Type*} [PseudoMetricSpace X] {Γ : Set ℝ}
    {T : ℝ → X → X} {Q : ℝ → ℝ → X → X} {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L)
    {γ : ℕ → ℝ} {γbar : ℝ} (hγ_mem : ∀ n, γ n ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γbar))
    (hγbar : γbar ∈ Γ) {c : X} (hc : c ∈ Function.fixedPoints (T γbar)) :
    Tendsto (relocatedAnchor Q γ γbar c) atTop (𝓝 c) := by
  have hc0 := relocatedAnchor_mem_fixedPoints hQ hγ_mem hγbar hc 0
  have hlim := ((hQ.continuousOn (hγ_mem 0) hc0).continuousWithinAt hγbar).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ hγ_lim (Eventually.of_forall hγ_mem))
  rw [show Q γbar (γ 0) (relocatedAnchor Q γ γbar c 0) = c from hQ.inv_eq hγbar (hγ_mem 0) hc]
    at hlim
  exact hlim.congr fun n ↦ (relocatedAnchor_eq_zero_step hQ hγ_mem hγbar hc n).symm

private lemma summable_sq_sub_one {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ a n)
    (hsum : Summable (fun n ↦ a n - 1)) : Summable (fun n ↦ a n ^ 2 - 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hsum.tendsto_atTop_zero).2 1 zero_lt_one)
  refine (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun k ↦ by nlinarith [ha (k + N)])
    (fun k ↦ ?_) (((summable_nat_add_iff N).mpr hsum).mul_left 3))
  have hk1 : a (k + N) - 1 < 1 := hN (k + N) (Nat.le_add_left N k)
  have hk0 : 0 ≤ a (k + N) - 1 := sub_nonneg.mpr (ha (k + N))
  rw [show a (k + N) ^ 2 - 1 = (a (k + N) - 1) * (2 + (a (k + N) - 1)) by ring]; nlinarith

/-- The relocated fixed-point iteration `(x_n)` is an Opial sequence with respect to
`Fix (T γbar)`. -/
theorem relocatedIter_isOpialSeq {X : Type*} [NormedAddCommGroup X] {Γ : Set ℝ} {T : ℝ → X → X}
    {Q : ℝ → ℝ → X → X} {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L)
    (hT_lip : ∀ γ ∈ Γ, LipschitzWith 1 (T γ)) {γ : ℕ → ℝ} {γbar : ℝ} (hγ_mem : ∀ n, γ n ∈ Γ)
    (hγ_lim : Tendsto γ atTop (𝓝 γbar)) (hγbar : γbar ∈ Γ)
    (hL_sum : Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1)) (x₀ : X) :
    IsOpialSeq (Function.fixedPoints (T γbar)) (relocatedIter Q T γ x₀) := by
  intro c hc
  let x : ℕ → X := relocatedIter Q T γ x₀
  let cSeq : ℕ → X := relocatedAnchor Q γ γbar c
  have hc_mem := relocatedAnchor_mem_fixedPoints hQ hγ_mem hγbar hc
  have hrec : ∀ n, ‖x (n + 1) - cSeq (n + 1)‖ ≤
      (1 + (L (γ (n + 1)) (γ n) - 1)) * ‖x n - cSeq n‖ - 0 := fun n ↦ by
    have hT_dist : ‖T (γ n) (x n) - cSeq n‖ ≤ ‖x n - cSeq n‖ := by
      have hd := (hT_lip (γ n) (hγ_mem n)).dist_le_mul (x n) (cSeq n)
      rwa [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
        (hc_mem n : T (γ n) (cSeq n) = cSeq n)] at hd
    calc ‖x (n + 1) - cSeq (n + 1)‖
        ≤ L (γ (n + 1)) (γ n) * ‖T (γ n) (x n) - cSeq n‖ :=
          hQ.norm_sub_le (hγ_mem n) (hγ_mem (n + 1)) _ _
      _ ≤ L (γ (n + 1)) (γ n) * ‖x n - cSeq n‖ :=
          mul_le_mul_of_nonneg_left hT_dist (zero_le_one.trans (hQ.one_le_lip (hγ_mem n)
            (hγ_mem (n + 1))))
      _ = (1 + (L (γ (n + 1)) (γ n) - 1)) * ‖x n - cSeq n‖ - 0 := by ring
  obtain ⟨⟨l, -, hl⟩, -⟩ := robbins_siegmund_paper (α := fun n ↦ ‖x n - cSeq n‖)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ le_rfl)
    (fun n ↦ sub_nonneg.mpr (hQ.one_le_lip (hγ_mem n) (hγ_mem (n + 1)))) hL_sum hrec
  have hdiff : Tendsto (fun n ↦ ‖x n - c‖ - ‖x n - cSeq n‖) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun n ↦ ‖cSeq n - c‖) (fun n ↦ by
      rw [Real.norm_eq_abs, show cSeq n - c = (x n - c) - (x n - cSeq n) by abel]
      exact abs_norm_sub_norm_le _ _)
      (by simpa only [sub_self, norm_zero] using
        ((relocatedAnchor_tendsto hQ hγ_mem hγ_lim hγbar hc).sub_const c).norm)
  exact ⟨l, by simpa only [add_sub_cancel, add_zero] using hl.add hdiff⟩

/-- Norm boundedness of the relocated fixed-point iteration `(x_n)` when `Fix (T γ)` is
nonempty. -/
theorem relocatedIter_isBounded_range {X : Type*} [NormedAddCommGroup X] {Γ : Set ℝ}
    {T : ℝ → X → X} {Q : ℝ → ℝ → X → X} {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L)
    (hT_lip : ∀ γ ∈ Γ, LipschitzWith 1 (T γ))
    (hFix : ∀ γ ∈ Γ, (Function.fixedPoints (T γ)).Nonempty) {γ : ℕ → ℝ} {γbar : ℝ}
    (hγ_mem : ∀ n, γ n ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γbar)) (hγbar : γbar ∈ Γ)
    (hL_sum : Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1)) (x₀ : X) :
    Bornology.IsBounded (Set.range (relocatedIter Q T γ x₀)) :=
  (relocatedIter_isOpialSeq hQ hT_lip hγ_mem hγ_lim hγbar hL_sum x₀).isBounded_range
    (hFix γbar hγbar)

/-- Under uniform averagedness (`HasUniformAveraged Γ T`) and nonempty fixed-point sets,
`∑ ‖T (γ n) (x n) - x n‖ ^ 2` is summable. -/
theorem relocatedIter_summable_residual_sq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {Γ : Set ℝ} {T : ℝ → X → X} {Q : ℝ → ℝ → X → X} {L : ℝ → ℝ → ℝ}
    (hQ : IsFixedPointRelocator Γ T Q L) (hFix : ∀ γ ∈ Γ, (Function.fixedPoints (T γ)).Nonempty)
    (hT_avg : HasUniformAveraged Γ T) {γ : ℕ → ℝ} (hγ_mem : ∀ n, γ n ∈ Γ)
    (hL_sum : Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1)) (x₀ : X) :
    Summable (fun n ↦ ‖T (γ n) (relocatedIter Q T γ x₀ n) - relocatedIter Q T γ x₀ n‖ ^ 2) := by
  obtain ⟨α, hα, hTα⟩ := hT_avg
  obtain ⟨c, hc⟩ := hFix (γ 0) (hγ_mem 0)
  let x : ℕ → X := relocatedIter Q T γ x₀
  let cSeq : ℕ → X := relocatedAnchor Q γ (γ 0) c
  have hc_mem := relocatedAnchor_mem_fixedPoints hQ hγ_mem (hγ_mem 0) hc
  have hr : 0 < (1 - α) / α := div_pos (sub_pos.mpr hα.2) hα.1
  have hL_ge : ∀ n, 1 ≤ L (γ (n + 1)) (γ n) := fun n ↦ hQ.one_le_lip (hγ_mem n) (hγ_mem (n + 1))
  let ε : ℕ → ℝ := fun n ↦ L (γ (n + 1)) (γ n) ^ 2 - 1
  let β : ℕ → ℝ := fun n ↦ L (γ (n + 1)) (γ n) ^ 2 * ((1 - α) / α * ‖T (γ n) (x n) - x n‖ ^ 2)
  have hrec : ∀ n, ‖x (n + 1) - cSeq (n + 1)‖ ^ 2 ≤ (1 + ε n) * ‖x n - cSeq n‖ ^ 2 - β n := by
    intro n
    have hQ_sq : ‖x (n + 1) - cSeq (n + 1)‖ ^ 2 ≤
        L (γ (n + 1)) (γ n) ^ 2 * ‖T (γ n) (x n) - cSeq n‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        (hQ.norm_sub_le (hγ_mem n) (hγ_mem (n + 1)) (T (γ n) (x n)) (cSeq n)) 2
      rwa [mul_pow] at hsq
    have havg := (hTα (γ n) (hγ_mem n)).norm_sub_sq_add_div_le (x n) (cSeq n)
    rw [(hc_mem n : T (γ n) (cSeq n) = cSeq n), sub_self, sub_zero, norm_sub_rev (x n)] at havg
    have hmul := mul_le_mul_of_nonneg_left (show ‖T (γ n) (x n) - cSeq n‖ ^ 2 ≤
      ‖x n - cSeq n‖ ^ 2 - (1 - α) / α * ‖T (γ n) (x n) - x n‖ ^ 2 by linarith)
      (sq_nonneg (L (γ (n + 1)) (γ n)))
    refine hQ_sq.trans ?_; dsimp only [ε, β]; linarith
  obtain ⟨-, hβ_sum⟩ := robbins_siegmund_paper (α := fun n ↦ ‖x n - cSeq n‖ ^ 2) (β := β)
    (ε := ε) (fun _ ↦ sq_nonneg _)
    (fun n ↦ mul_nonneg (sq_nonneg _) (mul_nonneg hr.le (sq_nonneg _)))
    (fun n ↦ by dsimp only [ε]; nlinarith [hL_ge n]) (summable_sq_sub_one hL_ge hL_sum) hrec
  have hscaled : Summable (fun n ↦ (1 - α) / α * ‖T (γ n) (x n) - x n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg hr.le (sq_nonneg _)) (fun n ↦ by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (by nlinarith [hL_ge n] : 1 ≤ L (γ (n + 1)) (γ n) ^ 2)
        (mul_nonneg hr.le (sq_nonneg ‖T (γ n) (x n) - x n‖))) hβ_sum
  exact (hscaled.mul_left (((1 - α) / α)⁻¹)).congr fun n ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

/-- Under uniform averagedness (`HasUniformAveraged Γ T`) and nonempty fixed-point sets, the
residual `x_n - T_{γ_n} x_n` converges strongly to `0`. -/
theorem relocatedIter_tendsto_residual_zero {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {Γ : Set ℝ} {T : ℝ → X → X} {Q : ℝ → ℝ → X → X} {L : ℝ → ℝ → ℝ}
    (hQ : IsFixedPointRelocator Γ T Q L) (hFix : ∀ γ ∈ Γ, (Function.fixedPoints (T γ)).Nonempty)
    (hT_avg : HasUniformAveraged Γ T) {γ : ℕ → ℝ} (hγ_mem : ∀ n, γ n ∈ Γ)
    (hL_sum : Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1)) (x₀ : X) :
    Tendsto (fun n ↦ relocatedIter Q T γ x₀ n - T (γ n) (relocatedIter Q T γ x₀ n))
      atTop (𝓝 0) := by
  have hsqrt :=
    (relocatedIter_summable_residual_sq hQ hFix hT_avg hγ_mem hL_sum x₀).tendsto_atTop_zero.sqrt
  rw [Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (hsqrt.congr fun n ↦ by rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev])

/-- In a real Hilbert space `X`, under uniform averagedness (`HasUniformAveraged Γ T`) and joint
continuity (`IsJointlyContinuousOn Γ T`), both `(x_n)` and `(T_{γ_n} x_n)` converge weakly to the
same point `x_star ∈ Fix (T γbar)`. -/
theorem relocatedIter_exists_mem_tendsto_toWeakSpace {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {Γ : Set ℝ} {T : ℝ → X → X} {Q : ℝ → ℝ → X → X} {L : ℝ → ℝ → ℝ}
    (hQ : IsFixedPointRelocator Γ T Q L) (hFix : ∀ γ ∈ Γ, (Function.fixedPoints (T γ)).Nonempty)
    (hT_avg : HasUniformAveraged Γ T) (hT_cont : IsJointlyContinuousOn Γ T)
    {γ : ℕ → ℝ} {γbar : ℝ}
    (hγ_mem : ∀ n, γ n ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γbar)) (hγbar : γbar ∈ Γ)
    (hL_sum : Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1)) (x₀ : X) :
    ∃ x_star ∈ Function.fixedPoints (T γbar),
      Tendsto (fun n ↦ toWeakSpace ℝ X (relocatedIter Q T γ x₀ n)) atTop
        (𝓝 (toWeakSpace ℝ X x_star)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ X (T (γ n) (relocatedIter Q T γ x₀ n))) atTop
        (𝓝 (toWeakSpace ℝ X x_star)) := by
  let x : ℕ → X := relocatedIter Q T γ x₀
  have hT_lip : ∀ δ ∈ Γ, LipschitzWith 1 (T δ) := fun _ hδ ↦ hT_avg.lipschitzWith_one hδ
  have hres := relocatedIter_tendsto_residual_zero hQ hFix hT_avg hγ_mem hL_sum x₀
  have hx_opial := relocatedIter_isOpialSeq hQ hT_lip hγ_mem hγ_lim hγbar hL_sum x₀
  obtain ⟨x_star, hx_star_mem, hx_star_lim⟩ :=
    (hx_opial.exists_mem_and_tendsto_toWeakSpace_iff (hFix γbar hγbar)).mpr
      fun φ hφ z hz_lim ↦
        (isFixedPt_of_tendsto_toWeakSpace_of_tendsto isWeaklySeqClosed_univ
          (fun δ hδ ↦ (hT_lip δ hδ).lipschitzOnWith) (fun u _ ↦ hT_cont.continuousOn_param u)
          (fun _ ↦ Set.mem_univ _) (fun k ↦ hγ_mem (φ k)) hz_lim
          (hγ_lim.comp hφ.tendsto_atTop) hγbar (hres.comp hφ.tendsto_atTop)).2
  refine ⟨x_star, hx_star_mem, hx_star_lim, ?_⟩
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  have hf_res : Tendsto (fun n ↦ f (x n - T (γ n) (x n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (f.continuous.tendsto 0).comp hres
  have hf_sub := ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_star_lim) f).sub hf_res
  rw [sub_zero] at hf_sub
  exact hf_sub.congr fun n ↦ by rw [map_sub, sub_sub_cancel]

end AbstractConvergence

section ZarantonelloCounterexample

private lemma nearestPointProj_closedBall_lipschitzWith_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    LipschitzWith 1 (Metric.nearestPointProj (Metric.closedBall (0 : E) 1)) := by
  have hB : (Metric.closedBall (0 : E) 1).Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hJ := (MonotoneOperator.isMaximalMonotone_convexNormalCone hB Metric.isClosed_closedBall
    (convex_closedBall 0 1)).isFirmlyNonexpansive_resolvent zero_lt_one
  rw [funext (MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj hB
    Metric.isClosed_closedBall (convex_closedBall 0 1) zero_lt_one)] at hJ
  exact hJ.lipschitzWith_one

private lemma nearestPointProj_closedBall_eq_of_one_le_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {x : E} (hx : 1 ≤ ‖x‖) :
    Metric.nearestPointProj (Metric.closedBall (0 : E) 1) x = ‖x‖⁻¹ • x := by
  let B : Set E := Metric.closedBall 0 1
  have hB : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx
  let p : E := ‖x‖⁻¹ • x
  have hp_norm : ‖p‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have hp_proj : p ∈ Metric.metricProjSet B x := by
    rw [Metric.mem_metricProjSet_iff_inner_le_zero (convex_closedBall 0 1)]
    refine ⟨by simp [Metric.mem_closedBall, hp_norm], fun q hq ↦ ?_⟩
    have hq_norm : ‖q‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hq
    have hp_in : ⟪x, p⟫_ℝ = ‖x‖ := by
      dsimp only [p]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hx_pos.ne', one_mul]
    have hcs := (real_inner_le_norm x q).trans (mul_le_of_le_one_right hx_pos.le hq_norm)
    rw [show x - p = (1 - ‖x‖⁻¹) • x from by dsimp only [p]; rw [sub_smul, one_smul],
      real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (inv_le_one_of_one_le₀ hx))
      (by rw [inner_sub_right, hp_in]; linarith)
  have hunp : x ∈ Metric.unpSet B := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hB Metric.isClosed_closedBall
      (convex_closedBall 0 1)]; trivial
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp hp_proj).symm

/-- Zarantonello's counterexample on `H := lp (fun _ : ℕ ↦ ℝ) 2`: the nearest-point
projection `P` onto the closed unit ball is `1`-Lipschitz (hence strongly continuous), yet for
`e k := lp.single 2 k 1`, `e 0 + e (n + 1)` converges weakly to `e 0`, while
`P (e 0 + e (n + 1)) = (Real.sqrt 2)⁻¹ • (e 0 + e (n + 1))` converges weakly to
`(Real.sqrt 2)⁻¹ • e 0 ≠ e 0 = P (e 0)`. Thus strong continuity does not imply weak sequential
continuity in infinite-dimensional Hilbert spaces. -/
theorem zarantonello_nearestPointProj_not_weakSeqContinuous :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let P : H → H := Metric.nearestPointProj (Metric.closedBall (0 : H) 1)
    let e : ℕ → H := fun k ↦ lp.single 2 k (1 : ℝ)
    LipschitzWith 1 P ∧ Continuous P ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (e 0 + e (n + 1))) atTop
        (𝓝 (toWeakSpace ℝ H (e 0))) ∧
      (∀ n, P (e 0 + e (n + 1)) = (Real.sqrt 2)⁻¹ • (e 0 + e (n + 1))) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (P (e 0 + e (n + 1)))) atTop
        (𝓝 (toWeakSpace ℝ H ((Real.sqrt 2)⁻¹ • e 0))) ∧
      (Real.sqrt 2)⁻¹ • e 0 ≠ e 0 ∧ P (e 0) = e 0 ∧
      ¬ Tendsto (fun n ↦ toWeakSpace ℝ H (P (e 0 + e (n + 1)))) atTop
        (𝓝 (toWeakSpace ℝ H (P (e 0)))) := by
  intro H P e
  have hP_lip : LipschitzWith 1 P := nearestPointProj_closedBall_lipschitzWith_one
  have he_norm : ∀ k : ℕ, ‖e k‖ = 1 := fun k ↦ by
    simpa only [e, norm_one] using
      lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ENNReal) < 2) k (1 : ℝ)
  have he_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (e (n + 1))) atTop (𝓝 (toWeakSpace ℝ H 0)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
    let y : H := (InnerProductSpace.toDual ℝ H).symm f
    have hf_eval : ∀ k : ℕ, f (e k) = y k := fun k ↦ by
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (y := f) (x := e k)]
      change ⟪y, lp.single 2 k (1 : ℝ)⟫_ℝ = y k
      rw [lp.inner_single_right (G := fun _ : ℕ ↦ ℝ)]; simp
    have hy_sum : Summable fun k : ℕ ↦ ‖y k‖ ^ 2 := by
      simpa [Real.rpow_two] using (lp.memℓp y).summable (by simp : (0 : ℝ) < (2 : ENNReal).toReal)
    have hy_norm : Tendsto (fun k : ℕ ↦ ‖y k‖) atTop (𝓝 0) := by
      have hsqrt := hy_sum.tendsto_atTop_zero.sqrt; rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
    rw [map_zero]
    exact ((tendsto_zero_iff_norm_tendsto_zero.mpr hy_norm).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ (hf_eval (n + 1)).symm
  have hadd_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (e 0 + e (n + 1))) atTop
      (𝓝 (toWeakSpace ℝ H (e 0))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
    have hf_e := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp he_weak) f
    rw [map_zero] at hf_e
    have hadd := (tendsto_const_nhds (x := f (e 0))).add hf_e; rw [add_zero] at hadd
    exact hadd.congr fun n ↦ (map_add f (e 0) (e (n + 1))).symm
  have hnorm_sum : ∀ n : ℕ, ‖e 0 + e (n + 1)‖ = Real.sqrt 2 := fun n ↦ by
    have hin : ⟪e 0, e (n + 1)⟫_ℝ = 0 := by
      dsimp only [e]
      rw [lp.inner_single_left (G := fun _ : ℕ ↦ ℝ),
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 (n + 1) (1 : ℝ) (Nat.succ_ne_zero n).symm,
        inner_zero_right]
    have hsq : ‖e 0 + e (n + 1)‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, he_norm 0, he_norm (n + 1), hin]; norm_num
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hP_eval : ∀ n : ℕ, P (e 0 + e (n + 1)) = (Real.sqrt 2)⁻¹ • (e 0 + e (n + 1)) := fun n ↦ by
    dsimp only [P]
    rw [nearestPointProj_closedBall_eq_of_one_le_norm
      (by rw [hnorm_sum n]; exact Real.one_le_sqrt.mpr (by norm_num)), hnorm_sum n]
  have hP_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (P (e 0 + e (n + 1)))) atTop
      (𝓝 (toWeakSpace ℝ H ((Real.sqrt 2)⁻¹ • e 0))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
    have hmul := ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hadd_weak) f).const_mul
      (Real.sqrt 2)⁻¹
    rw [← smul_eq_mul, ← map_smul] at hmul
    exact hmul.congr fun n ↦ by rw [hP_eval n, map_smul, smul_eq_mul]
  have hneq : (Real.sqrt 2)⁻¹ • e 0 ≠ e 0 := fun heq ↦ by
    have h0 := congrArg (fun v : H ↦ v 0) heq
    change (Real.sqrt 2)⁻¹ * (e 0) 0 = (e 0) 0 at h0
    simp only [e, lp.single_apply_self, mul_one] at h0
    have hsq := congrArg (· ^ 2) (inv_eq_one.mp h0); norm_num at hsq
  have hP_e0 : P (e 0) = e 0 :=
    Metric.nearestPointProj_of_mem (by rw [Metric.mem_closedBall, dist_zero_right, he_norm 0])
  exact ⟨hP_lip, hP_lip.continuous, hadd_weak, hP_eval, hP_weak, hneq, hP_e0, fun hlim ↦ by
    rw [hP_e0] at hlim
    exact hneq ((toWeakSpace ℝ H).injective (tendsto_nhds_unique hP_weak hlim))⟩

end ZarantonelloCounterexample

section Witnesses

/-- Joint non-vacuity check for abstract relocated fixed-point convergence on any nontrivial real
Hilbert space `X`: the relocated family `T γ x = (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • (γ • v)` on
`Γ = [1, 2]` (whose fixed-point sets `{γ • v}` vary disjointly with `γ`), together with
`Q δ γ x = (δ / γ) • x`, `L δ γ = max 1 (δ / γ)`, and `γ n = 2 - (2⁻¹ : ℝ) ^ n → 2`,
satisfies all hypotheses of `relocatedIter_exists_mem_tendsto_toWeakSpace` and yields weak
convergence to `2 • v ∈ Fix (T 2)`. -/
theorem relocatedIter_nonstationary_witness {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [Nontrivial X] (x₀ : X) :
    ∃ (Γ : Set ℝ) (T : ℝ → X → X) (Q : ℝ → ℝ → X → X) (L : ℝ → ℝ → ℝ) (γ : ℕ → ℝ) (γbar : ℝ)
      (v : X), v ≠ 0 ∧ (∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ →
          Disjoint (Function.fixedPoints (T γ₁)) (Function.fixedPoints (T γ₂))) ∧
        IsFixedPointRelocator Γ T Q L ∧ Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1) ∧
        ∃ x_star ∈ Function.fixedPoints (T γbar),
          Tendsto (fun n ↦ toWeakSpace ℝ X (relocatedIter Q T γ x₀ n)) atTop
            (𝓝 (toWeakSpace ℝ X x_star)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ X (T (γ n) (relocatedIter Q T γ x₀ n))) atTop
            (𝓝 (toWeakSpace ℝ X x_star)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  let Γ : Set ℝ := Set.Icc 1 2
  let T : ℝ → X → X := fun γ x ↦ (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • (γ • v)
  let Q : ℝ → ℝ → X → X := fun δ γ x ↦ (δ / γ) • x
  let L : ℝ → ℝ → ℝ := fun δ γ ↦ max 1 (δ / γ)
  let γ : ℕ → ℝ := fun n ↦ 2 - (2⁻¹ : ℝ) ^ n
  have hΓ_pos : ∀ δ ∈ Γ, 0 < δ := fun _ hδ ↦ lt_of_lt_of_le zero_lt_one hδ.1
  have hfix : ∀ δ : ℝ, Function.fixedPoints (T δ) = ({δ • v} : Set X) := fun δ ↦ by
    ext x; simp only [Function.mem_fixedPoints_iff, mem_singleton_iff, T]
    refine ⟨fun hx ↦ smul_right_injective X (by norm_num : (2⁻¹ : ℝ) ≠ 0) ?_,
      fun h ↦ by subst h; rw [← add_smul]; norm_num⟩
    calc (2⁻¹ : ℝ) • x = (1 - (2⁻¹ : ℝ)) • x := by norm_num
      _ = x - (2⁻¹ : ℝ) • x := by rw [sub_smul, one_smul]
      _ = (2⁻¹ : ℝ) • (δ • v) := (eq_sub_of_add_eq' hx).symm
  have hQ_fix : ∀ γ₁ ∈ Γ, ∀ δ : ℝ, Q δ γ₁ (γ₁ • v) = δ • v := fun γ₁ hγ₁ δ ↦ by
    simp only [Q, smul_smul, div_mul_cancel₀ _ (hΓ_pos γ₁ hγ₁).ne']
  have hQ : IsFixedPointRelocator Γ T Q L := by
    refine ⟨⟨1, left_mem_Icc.mpr (by norm_num)⟩, hΓ_pos, ?_, ?_, ?_, ?_⟩
    · intro γ₁ hγ₁ γ₂ hγ₂; rw [hfix γ₁, hfix γ₂]
      exact ⟨fun x hx ↦ by rw [mem_singleton_iff] at hx ⊢; subst hx; exact hQ_fix γ₁ hγ₁ γ₂,
        fun x hx y hy _ ↦ by rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy],
        fun y hy ↦ ⟨γ₁ • v, mem_singleton _, by rw [mem_singleton_iff.mp hy, hQ_fix γ₁ hγ₁ γ₂]⟩⟩
    · intro γ₁ hγ₁ x hx; rw [hfix γ₁, mem_singleton_iff] at hx; subst hx
      rw [show (fun δ ↦ Q δ γ₁ (γ₁ • v)) = fun δ ↦ δ • v from funext (hQ_fix γ₁ hγ₁)]
      exact (continuous_id.smul continuous_const).continuousOn
    · intro γ₁ hγ₁ γ₂ hγ₂ _ _ x hx; rw [hfix γ₁, mem_singleton_iff] at hx; subst hx
      rw [hQ_fix γ₁ hγ₁ γ₂, hQ_fix γ₂ hγ₂ _, hQ_fix γ₁ hγ₁ _]
    · intro γ₁ hγ₁ γ₂ hγ₂
      refine ⟨le_max_left _ _, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      rw [Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left _ _)), dist_eq_norm, dist_eq_norm,
        show Q γ₂ γ₁ x - Q γ₂ γ₁ y = (γ₂ / γ₁) • (x - y) from (smul_sub _ x y).symm,
        norm_smul, Real.norm_of_nonneg (div_pos (hΓ_pos γ₂ hγ₂) (hΓ_pos γ₁ hγ₁)).le]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hT_avg : HasUniformAveraged Γ T := ⟨2⁻¹, by norm_num, fun δ _ ↦ isAveraged_iff.mpr
    ⟨by norm_num, fun _ ↦ δ • v, LipschitzWith.const' _, fun x ↦ by norm_num [T]⟩⟩
  have hT_cont : IsJointlyContinuousOn Γ T := (continuousOn_const.smul continuousOn_fst).add
    (continuousOn_const.smul (continuousOn_snd.smul continuousOn_const))
  have hγ_mem : ∀ n, γ n ∈ Γ := fun n ↦ by
    have hp1 : (2⁻¹ : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨by dsimp only [γ]; linarith,
      by dsimp only [γ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n]⟩
  have hL_sum : Summable (fun n ↦ L (γ (n + 1)) (γ n) - 1) := by
    refine Summable.of_nonneg_of_le (fun n ↦ sub_nonneg.mpr (le_max_left _ _)) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num) :
        Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n)
    have hinc : γ n ≤ γ (n + 1) := by
      dsimp only [γ]; rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n]
    dsimp only [L]
    rw [max_eq_right ((one_le_div (hΓ_pos _ (hγ_mem n))).mpr hinc),
      div_sub_one (hΓ_pos _ (hγ_mem n)).ne',
      show γ (n + 1) - γ n = (2⁻¹ : ℝ) ^ n / 2 from by dsimp only [γ]; rw [pow_succ]; ring]
    exact (div_le_self (by positivity) (hγ_mem n).1).trans
      (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n])
  refine ⟨Γ, T, Q, L, γ, 2, v, hv, fun γ₁ _ γ₂ _ hne ↦ ?_, hQ, hL_sum,
    relocatedIter_exists_mem_tendsto_toWeakSpace hQ (fun δ _ ↦ by rw [hfix δ]; exact ⟨_, rfl⟩)
      hT_avg hT_cont hγ_mem ?_ ⟨by norm_num, by norm_num⟩ hL_sum x₀⟩
  · rw [hfix γ₁, hfix γ₂, Set.disjoint_singleton]; exact fun h ↦ hne (smul_left_injective ℝ hv h)
  · simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end Witnesses

end Papers.arxiv_2507_07428
