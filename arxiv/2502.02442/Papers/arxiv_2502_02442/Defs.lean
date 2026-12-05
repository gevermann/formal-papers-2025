module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Orzel, Srikanth Srinivasan, Sébastien
   Tavenas, Amir Yehudayoff, "The Algebraic Cost of a Boolean Sum", arXiv:2502.02442,
   https://arxiv.org/abs/2502.02442. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.DeterminantalComplexity
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
public import CslibFrontier.Computability.Circuit.Formula
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.Ring

/-!
# Core Definitions for "The Algebraic Cost of a Boolean Sum"

Core algebraic definitions and semantic API corresponding to Section 1.2 and Section 2 of
Ian Orzel, Srikanth Srinivasan, Sébastien Tavenas, and Amir Yehudayoff,
*The Algebraic Cost of a Boolean Sum* (`arXiv:2502.02442`).

## Main definitions

* `Papers.arxiv_2502_02442.IsSimpleMap`: projection substitution hitting each variable at most
  once.
* `Papers.arxiv_2502_02442.IsScaledProjection`,
  `Papers.arxiv_2502_02442.IsSimpleScaledProjection`,
  `Papers.arxiv_2502_02442.IsScaledPProjection`: projections with nonzero scalar multipliers
  (`boolean_sum.tex:347-352`).
* `Papers.arxiv_2502_02442.boolSumOn`, `Papers.arxiv_2502_02442.iterBoolSum`: Boolean
  summation `Σ_S f` over a variable subset `S` and iterated Boolean summation
  (`boolean_sum.tex:354-366`, Eq. `form:bool_sum`).
* `Papers.arxiv_2502_02442.SimulatesFormulas`,
  `Papers.arxiv_2502_02442.SufficientBoolSumVars`,
  `Papers.arxiv_2502_02442.boolSumCost`: the three VNP-hardness criteria
  (`boolean_sum.tex:267-283`).
* `Papers.arxiv_2502_02442.scaledDetComplexity`: determinantal complexity `dc(f)` under scaled
  projections (`boolean_sum.tex:389-392`).
* `Papers.arxiv_2502_02442.IsBorderApprox`,
  `Papers.arxiv_2502_02442.borderDetComplexity`,
  `Papers.arxiv_2502_02442.borderBoolSumCost`,
  `Papers.arxiv_2502_02442.borderBoolSumCostLiteral`: border complexity notions
  (`boolean_sum.tex:285-290`, `boolean_sum.tex:400-405`).
* `Papers.arxiv_2502_02442.IsVNPHard`: VNP-hardness under scaled p-projections.
-/

public section

namespace Papers.arxiv_2502_02442

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Scaled and simple projections -/

section SimpleMaps

variable {K σ τ υ : Type*}

/-- A substitution map `ρ : τ → σ ⊕ K` is *simple* if every target variable `x : σ` has at most
one preimage (`boolean_sum.tex:351-352`). -/
@[expose] def IsSimpleMap (ρ : τ → σ ⊕ K) : Prop :=
  ∀ x : σ, ∀ y₁ y₂ : τ, ρ y₁ = Sum.inl x → ρ y₂ = Sum.inl x → y₁ = y₂

/-- The identity substitution `Sum.inl` is simple. -/
theorem isSimpleMap_inl : IsSimpleMap (Sum.inl : σ → σ ⊕ K) := by
  intro _ _ _ h₁ h₂
  exact Sum.inl.inj (h₁.trans h₂.symm)

/-- Composing two simple substitution maps yields a simple substitution map. -/
theorem IsSimpleMap.comp {ρ : σ → υ ⊕ K} {ρ' : τ → σ ⊕ K}
    (hρ : IsSimpleMap ρ) (hρ' : IsSimpleMap ρ') :
    IsSimpleMap (fun i => Sum.elim ρ Sum.inr (ρ' i)) := by
  intro x y₁ y₂ h₁ h₂
  rcases h₁' : ρ' y₁ with a₁ | c₁
  · rcases h₂' : ρ' y₂ with a₂ | c₂
    · simp only [h₁', Sum.elim_inl] at h₁
      simp only [h₂', Sum.elim_inl] at h₂
      have ha : a₁ = a₂ := hρ x a₁ a₂ h₁ h₂
      subst ha
      exact hρ' a₁ y₁ y₂ h₁' h₂'
    · simp [h₂'] at h₂
  · simp [h₁'] at h₁

/-- Substitution sending every variable in `S` to a constant `b : K` and fixing all other
variables. -/
noncomputable def substSetConst (S : Finset σ) (b : K) : σ → σ ⊕ K := by
  classical
  exact fun i => if i ∈ S then Sum.inr b else Sum.inl i

theorem substSetConst_apply_mem {S : Finset σ} {i : σ} (hi : i ∈ S) (b : K) :
    substSetConst S b i = Sum.inr b := by
  classical
  simp [substSetConst, hi]

theorem substSetConst_apply_notMem {S : Finset σ} {i : σ} (hi : i ∉ S) (b : K) :
    substSetConst S b i = Sum.inl i := by
  classical
  simp [substSetConst, hi]

/-- Preimage of a variable subset `T ⊆ σ` under a substitution map `ρ : τ → σ ⊕ K`. -/
noncomputable def preimageVarSet [Fintype τ] (ρ : τ → σ ⊕ K) (T : Finset σ) : Finset τ := by
  classical
  exact Finset.univ.filter fun y => ∃ x ∈ T, ρ y = Sum.inl x

theorem mem_preimageVarSet [Fintype τ] {ρ : τ → σ ⊕ K} {T : Finset σ} {y : τ} :
    y ∈ preimageVarSet ρ T ↔ ∃ x ∈ T, ρ y = Sum.inl x := by
  classical
  simp [preimageVarSet]

/-- Preimages of disjoint variable sets under any substitution map are disjoint. -/
theorem disjoint_preimageVarSet [Fintype τ] (ρ : τ → σ ⊕ K) {S T : Finset σ}
    (h : Disjoint S T) : Disjoint (preimageVarSet ρ S) (preimageVarSet ρ T) := by
  rw [Finset.disjoint_left]
  intro y hyS hyT
  obtain ⟨x₁, hx₁, hρ₁⟩ := mem_preimageVarSet.1 hyS
  obtain ⟨x₂, hx₂, hρ₂⟩ := mem_preimageVarSet.1 hyT
  have hx : x₁ = x₂ := Sum.inl.inj (hρ₁.symm.trans hρ₂)
  exact Finset.disjoint_left.1 h hx₁ (hx ▸ hx₂)

/-- Under a simple substitution map, the preimage of `T` has cardinality at most `T.card`. -/
theorem card_preimageVarSet_le [Fintype τ] {ρ : τ → σ ⊕ K} (hρ : IsSimpleMap ρ)
    (T : Finset σ) : (preimageVarSet ρ T).card ≤ T.card := by
  classical
  let f : τ → Option σ := fun y =>
    match ρ y with
    | Sum.inl x => some x
    | Sum.inr _ => none
  have hmaps : Set.MapsTo f (preimageVarSet ρ T : Set τ) (T.image some : Set (Option σ)) := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_preimageVarSet.1 hy
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx, by simp [f, hxy]⟩)
  have hinj : Set.InjOn f (preimageVarSet ρ T : Set τ) := by
    intro y₁ hy₁ y₂ hy₂ hfeq
    obtain ⟨x₁, -, h₁⟩ := mem_preimageVarSet.1 hy₁
    obtain ⟨x₂, -, h₂⟩ := mem_preimageVarSet.1 hy₂
    simp only [f, h₁, h₂, Option.some.injEq] at hfeq
    subst hfeq
    exact hρ x₁ y₁ y₂ h₁ h₂
  calc (preimageVarSet ρ T).card
      ≤ (T.image some).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ ≤ T.card := Finset.card_image_le

/-- Mapping a pairwise-disjoint list of variable sets by `preimageVarSet ρ` preserves
pairwise disjointness. -/
theorem pairwise_disjoint_map_preimageVarSet [Fintype τ] (ρ : τ → σ ⊕ K)
    {Ss : List (Finset σ)} (hSs : Ss.Pairwise Disjoint) :
    (Ss.map (preimageVarSet ρ)).Pairwise Disjoint :=
  List.pairwise_map.2 (hSs.imp fun h => disjoint_preimageVarSet ρ h)

end SimpleMaps

section Projections

variable {K : Type*} [CommRing K] {σ τ υ : Type*}

/-- `P` is a *projection* of `Q` in the sense of `boolean_sum.tex:348-350`:
there exist a nonzero scalar `c : K` and a substitution `ρ : τ → σ ⊕ K` with
`P = C c * projection ρ Q`. -/
@[expose] def IsScaledProjection (P : MvPolynomial σ K) (Q : MvPolynomial τ K) : Prop :=
  ∃ (c : K) (ρ : τ → σ ⊕ K), c ≠ 0 ∧ C c * projection ρ Q = P

/-- `P` is a *simple projection* of `Q` (`boolean_sum.tex:351-352`): a scaled projection whose
underlying substitution map is simple. -/
@[expose] def IsSimpleScaledProjection (P : MvPolynomial σ K) (Q : MvPolynomial τ K) : Prop :=
  ∃ (c : K) (ρ : τ → σ ⊕ K), c ≠ 0 ∧ IsSimpleMap ρ ∧ C c * projection ρ Q = P

/-- Every unscaled `Cslib` projection is a scaled projection over a nontrivial ring. -/
theorem isScaledProjection_of_isProjection [Nontrivial K] {P : MvPolynomial σ K}
    {Q : MvPolynomial τ K} (h : IsProjection P Q) : IsScaledProjection P Q := by
  obtain ⟨ρ, rfl⟩ := h
  exact ⟨1, ρ, one_ne_zero, by simp⟩

/-- Every simple scaled projection is a scaled projection. -/
theorem IsSimpleScaledProjection.isScaledProjection {P : MvPolynomial σ K}
    {Q : MvPolynomial τ K} (h : IsSimpleScaledProjection P Q) : IsScaledProjection P Q := by
  obtain ⟨c, ρ, hc, -, hP⟩ := h
  exact ⟨c, ρ, hc, hP⟩

/-- Every polynomial is a simple scaled projection of itself over a nontrivial ring. -/
theorem IsSimpleScaledProjection.refl [Nontrivial K] (P : MvPolynomial σ K) :
    IsSimpleScaledProjection P P :=
  ⟨1, Sum.inl, one_ne_zero, isSimpleMap_inl, by simp⟩

/-- Every polynomial is a scaled projection of itself over a nontrivial ring. -/
theorem IsScaledProjection.refl [Nontrivial K] (P : MvPolynomial σ K) :
    IsScaledProjection P P :=
  (IsSimpleScaledProjection.refl P).isScaledProjection

/-- Over a domain, scaled projections compose transitively. -/
theorem IsScaledProjection.trans [IsDomain K] {P : MvPolynomial υ K}
    {Q : MvPolynomial σ K} {R : MvPolynomial τ K}
    (hPQ : IsScaledProjection P Q) (hQR : IsScaledProjection Q R) :
    IsScaledProjection P R := by
  obtain ⟨c₁, ρ₁, hc₁, rfl⟩ := hPQ
  obtain ⟨c₂, ρ₂, hc₂, rfl⟩ := hQR
  refine ⟨c₁ * c₂, fun i => Sum.elim ρ₁ Sum.inr (ρ₂ i), mul_ne_zero hc₁ hc₂, ?_⟩
  rw [MvPolynomial.C_mul, ← projection_projection, map_mul, projection_C, mul_assoc]

/-- Over a domain, simple scaled projections compose transitively. -/
theorem IsSimpleScaledProjection.trans [IsDomain K] {P : MvPolynomial υ K}
    {Q : MvPolynomial σ K} {R : MvPolynomial τ K}
    (hPQ : IsSimpleScaledProjection P Q) (hQR : IsSimpleScaledProjection Q R) :
    IsSimpleScaledProjection P R := by
  obtain ⟨c₁, ρ₁, hc₁, hs₁, rfl⟩ := hPQ
  obtain ⟨c₂, ρ₂, hc₂, hs₂, rfl⟩ := hQR
  refine ⟨c₁ * c₂, fun i => Sum.elim ρ₁ Sum.inr (ρ₂ i), mul_ne_zero hc₁ hc₂, hs₁.comp hs₂, ?_⟩
  rw [MvPolynomial.C_mul, ← projection_projection, map_mul, projection_C, mul_assoc]

/-- Scaling by a nonzero constant preserves `IsSimpleScaledProjection` over a domain. -/
theorem IsSimpleScaledProjection.mul_const [IsDomain K] {P : MvPolynomial σ K}
    {Q : MvPolynomial τ K} {a : K} (ha : a ≠ 0) (h : IsSimpleScaledProjection P Q) :
    IsSimpleScaledProjection (C a * P) Q := by
  obtain ⟨c, ρ, hc, hs, rfl⟩ := h
  exact ⟨a * c, ρ, mul_ne_zero ha hc, hs, by rw [MvPolynomial.C_mul, mul_assoc]⟩

/-- Scaling by a nonzero constant preserves `IsScaledProjection` over a domain. -/
theorem IsScaledProjection.mul_const [IsDomain K] {P : MvPolynomial σ K}
    {Q : MvPolynomial τ K} {a : K} (ha : a ≠ 0) (h : IsScaledProjection P Q) :
    IsScaledProjection (C a * P) Q := by
  obtain ⟨c, ρ, hc, rfl⟩ := h
  exact ⟨a * c, ρ, mul_ne_zero ha hc, by rw [MvPolynomial.C_mul, mul_assoc]⟩

/-- A polynomial family `f` is a *scaled p-projection* of `g` if each `f.poly n` is a scaled
projection of `g.poly (t n)` for some polynomially bounded `t : ℕ → ℕ`. -/
@[expose] def IsScaledPProjection (f g : PolynomialFamily K) : Prop :=
  ∃ t : ℕ → ℕ, PolynomiallyBounded t ∧ ∀ n, IsScaledProjection (f.poly n) (g.poly (t n))

/-- Every unscaled p-projection is a scaled p-projection over a nontrivial ring. -/
theorem isScaledPProjection_of_isPProjection [Nontrivial K] {f g : PolynomialFamily K}
    (h : f.IsPProjection g) : IsScaledPProjection f g := by
  obtain ⟨t, ht, hproj⟩ := h
  exact ⟨t, ht, fun n => isScaledProjection_of_isProjection (hproj n)⟩

/-- Over a domain, scaled p-projections compose transitively. -/
theorem IsScaledPProjection.trans [IsDomain K] {f g h : PolynomialFamily K}
    (hfg : IsScaledPProjection f g) (hgh : IsScaledPProjection g h) :
    IsScaledPProjection f h := by
  obtain ⟨t₁, ht₁, hf⟩ := hfg
  obtain ⟨t₂, ht₂, hg⟩ := hgh
  exact ⟨fun n => t₂ (t₁ n), ht₂.comp ht₁, fun n => (hf n).trans (hg (t₁ n))⟩

end Projections

/-! ### Boolean summation `Σ_S f` and iterated Boolean summation -/

section BoolSum

variable {K : Type*} [CommRing K] {σ τ : Type*}

/-- The Boolean sum `Σ_S f = f|_{S := 0} + f|_{S := 1}` (`boolean_sum.tex:354-364`,
Eq. `form:bool_sum`). -/
noncomputable def boolSumOn (S : Finset σ) (P : MvPolynomial σ K) : MvPolynomial σ K :=
  projection (substSetConst S 0) P + projection (substSetConst S 1) P

/-- Evaluation form of `boolSumOn`. -/
theorem boolSumOn_eq (S : Finset σ) (P : MvPolynomial σ K) :
    boolSumOn S P =
      projection (substSetConst S 0) P + projection (substSetConst S 1) P := by
  rfl

/-- `boolSumOn` is additive in the polynomial. -/
@[simp] theorem boolSumOn_add (S : Finset σ) (P Q : MvPolynomial σ K) :
    boolSumOn S (P + Q) = boolSumOn S P + boolSumOn S Q := by
  simp only [boolSumOn, map_add]
  ring

/-- `boolSumOn` commutes with multiplication by a constant polynomial `C c`. -/
@[simp] theorem boolSumOn_C_mul (S : Finset σ) (c : K) (P : MvPolynomial σ K) :
    boolSumOn S (C c * P) = C c * boolSumOn S P := by
  simp only [boolSumOn, map_mul, projection_C]
  ring

/-- Summing over the empty set doubles the polynomial. -/
@[simp] theorem boolSumOn_empty (P : MvPolynomial σ K) :
    boolSumOn (∅ : Finset σ) P = C (2 : K) * P := by
  have h0 : substSetConst (∅ : Finset σ) (0 : K) = Sum.inl := by
    funext i
    exact substSetConst_apply_notMem (Finset.notMem_empty i) 0
  have h1 : substSetConst (∅ : Finset σ) (1 : K) = Sum.inl := by
    funext i
    exact substSetConst_apply_notMem (Finset.notMem_empty i) 1
  simp only [boolSumOn, h0, h1, projection_inl, AlgHom.id_apply, map_ofNat]
  ring

/-- `boolSumOn` commutes with `MvPolynomial.eval` via setting coordinates in `S` to `0` and `1`. -/
theorem eval_boolSumOn (S : Finset σ) (P : MvPolynomial σ K) (x : σ → K) :
    eval x (boolSumOn S P) =
      (by classical exact eval (fun i => if i ∈ S then 0 else x i) P) +
      (by classical exact eval (fun i => if i ∈ S then 1 else x i) P) := by
  classical
  have hsub (b : K) : eval x (projection (substSetConst S b) P) =
      eval (fun i => if i ∈ S then b else x i) P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, projection_X, eval_X, hp]
      by_cases hi : i ∈ S
      · simp [substSetConst_apply_mem hi, hi]
      · simp [substSetConst_apply_notMem hi, hi]
  rw [boolSumOn, map_add, hsub 0, hsub 1]

/-- For disjoint sets `S` and `T`, `boolSumOn S` and `boolSumOn T` commute. -/
theorem boolSumOn_comm {S T : Finset σ} (hST : Disjoint S T) (P : MvPolynomial σ K) :
    boolSumOn S (boolSumOn T P) = boolSumOn T (boolSumOn S P) := by
  have hcomp (a b : K) :
      projection (substSetConst S a) (projection (substSetConst T b) P) =
      projection (substSetConst T b) (projection (substSetConst S a) P) := by
    rw [projection_projection, projection_projection]
    congr 2
    funext i
    by_cases hiS : i ∈ S
    · have hiT : i ∉ T := Finset.disjoint_left.1 hST hiS
      simp [substSetConst_apply_mem hiS, substSetConst_apply_notMem hiT]
    · by_cases hiT : i ∈ T
      · simp [substSetConst_apply_mem hiT, substSetConst_apply_notMem hiS]
      · simp [substSetConst_apply_notMem hiS, substSetConst_apply_notMem hiT]
  simp only [boolSumOn, map_add, hcomp]
  ring

/-- Pulling a Boolean sum `Σ_T` through a projection `projection ρ`:
`Σ_T (projection ρ Q) = projection ρ (Σ_{ρ⁻¹(T)} Q)`. -/
theorem boolSumOn_projection [Fintype τ] (ρ : τ → σ ⊕ K) (T : Finset σ)
    (Q : MvPolynomial τ K) :
    boolSumOn T (projection ρ Q) = projection ρ (boolSumOn (preimageVarSet ρ T) Q) := by
  have hstep (b : K) :
      projection (substSetConst T b) (projection ρ Q) =
      projection ρ (projection (substSetConst (preimageVarSet ρ T) b) Q) := by
    rw [projection_projection, projection_projection]
    congr 2
    funext y
    rcases hy : ρ y with x | a
    · by_cases hx : x ∈ T
      · have hy' : y ∈ preimageVarSet ρ T := mem_preimageVarSet.2 ⟨x, hx, hy⟩
        simp [substSetConst_apply_mem hx, substSetConst_apply_mem hy']
      · have hy' : y ∉ preimageVarSet ρ T := by
          rw [mem_preimageVarSet]
          rintro ⟨x', hx', h'⟩
          exact hx (Sum.inl.inj (hy.symm.trans h') ▸ hx')
        simp [substSetConst_apply_notMem hx, substSetConst_apply_notMem hy', hy]
    · have hy' : y ∉ preimageVarSet ρ T := by
        rw [mem_preimageVarSet]
        rintro ⟨x', -, h'⟩
        exact absurd (hy.symm.trans h') (by simp)
      simp [substSetConst_apply_notMem hy', hy]
  simp only [boolSumOn, map_add, hstep]

/-- Iterated Boolean sum `Σ_{S_1} ... Σ_{S_ℓ} P` (`boolean_sum.tex:366`). -/
noncomputable def iterBoolSum (Ss : List (Finset σ)) (P : MvPolynomial σ K) :
    MvPolynomial σ K :=
  Ss.foldr boolSumOn P

@[simp] theorem iterBoolSum_nil (P : MvPolynomial σ K) :
    iterBoolSum ([] : List (Finset σ)) P = P := by
  rfl

@[simp] theorem iterBoolSum_cons (S : Finset σ) (Ss : List (Finset σ)) (P : MvPolynomial σ K) :
    iterBoolSum (S :: Ss) P = boolSumOn S (iterBoolSum Ss P) := by
  rfl

theorem iterBoolSum_append (Ss Ts : List (Finset σ)) (P : MvPolynomial σ K) :
    iterBoolSum (Ss ++ Ts) P = iterBoolSum Ss (iterBoolSum Ts P) := by
  induction Ss with
  | nil => rfl
  | cons S Ss ih => simp [ih]

@[simp] theorem iterBoolSum_C_mul (Ss : List (Finset σ)) (c : K) (P : MvPolynomial σ K) :
    iterBoolSum Ss (C c * P) = C c * iterBoolSum Ss P := by
  induction Ss with
  | nil => rfl
  | cons S Ss ih => simp [ih]

@[simp] theorem iterBoolSum_add (Ss : List (Finset σ)) (P Q : MvPolynomial σ K) :
    iterBoolSum Ss (P + Q) = iterBoolSum Ss P + iterBoolSum Ss Q := by
  induction Ss with
  | nil => rfl
  | cons S Ss ih => simp [ih]

/-- Pulling an iterated Boolean sum through a projection `projection ρ`. -/
theorem iterBoolSum_projection [Fintype τ] (ρ : τ → σ ⊕ K) (Ss : List (Finset σ))
    (Q : MvPolynomial τ K) :
    iterBoolSum Ss (projection ρ Q) =
      projection ρ (iterBoolSum (Ss.map (preimageVarSet ρ)) Q) := by
  induction Ss with
  | nil => rfl
  | cons S Ss ih =>
    simp only [iterBoolSum_cons, List.map_cons, ih, boolSumOn_projection]

/-- Pulling a Boolean sum over a variable set disjoint from the support of `Q` factors `Q` out. -/
theorem boolSumOn_mul_of_disjoint_vars (S : Finset σ)
    (P Q : MvPolynomial σ K) (hQ : ∀ i ∈ S, i ∉ Q.vars) :
    boolSumOn S (P * Q) = boolSumOn S P * Q := by
  classical
  have hQfix (b : K) : projection (substSetConst S b) Q = Q := by
    conv_lhs => rw [Q.as_sum]
    conv_rhs => rw [Q.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [projection, aeval_monomial, algebraMap_eq, Finsupp.prod, monomial_eq]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hiQ : i ∈ Q.vars := by
      rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.degrees_def]
      exact Multiset.mem_of_le (Finset.le_sup (f := fun s : σ →₀ ℕ => s.toMultiset) hd)
        ((Finsupp.mem_toMultiset d i).2 hi)
    have hiS : i ∉ S := fun h => hQ i h hiQ
    simp [substSetConst_apply_notMem hiS]
  simp only [boolSumOn, map_mul, hQfix]
  ring

/-- Renaming variables along an injection commutes with `boolSumOn`. -/
theorem boolSumOn_rename_of_injective [DecidableEq τ] {f : σ → τ} (hf : Function.Injective f)
    (S : Finset σ) (P : MvPolynomial σ K) :
    boolSumOn (S.image f) (rename f P) = rename f (boolSumOn S P) := by
  have hstep (b : K) :
      projection (substSetConst (S.image f) b) (rename f P) =
      rename f (projection (substSetConst S b) P) := by
    rw [projection, projection, aeval_rename]
    change aeval _ P = ((rename f).comp (aeval _)) P
    congr 1
    refine algHom_ext fun i => ?_
    by_cases hi : i ∈ S
    · have hfi : f i ∈ S.image f := Finset.mem_image_of_mem f hi
      simp [substSetConst_apply_mem hi, substSetConst_apply_mem hfi]
    · have hfi : f i ∉ S.image f := by
        intro hmem
        obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.1 hmem
        exact hi (hf hjeq ▸ hj)
      simp [substSetConst_apply_notMem hi, substSetConst_apply_notMem hfi]
  simp only [boolSumOn, map_add, hstep]

/-- Explicit substitution map for a Boolean vector `b : Fin Ss.length → Bool` acting on a list of
variable subsets `Ss`: each variable in `Ss[j]` is sent to `0` or `1` according to `b j`. -/
noncomputable def multiSubstConst (Ss : List (Finset σ)) (b : Fin Ss.length → Bool) :
    σ → σ ⊕ K :=
  fun i =>
    match (List.finRange Ss.length).find?
        fun j => @decide (i ∈ Ss[j]) (Classical.propDecidable _) with
    | some j => Sum.inr (bif b j then 1 else 0)
    | none => Sum.inl i

theorem multiSubstConst_eq_inl {Ss : List (Finset σ)} (b : Fin Ss.length → Bool) {i : σ}
    (hi : ∀ j : Fin Ss.length, i ∉ Ss[j]) :
    multiSubstConst (K := K) Ss b i = Sum.inl i := by
  unfold multiSubstConst
  have hnone : (List.finRange Ss.length).find?
      (fun j => @decide (i ∈ Ss[j]) (Classical.propDecidable _)) = none := by
    rw [List.find?_eq_none]
    intro j _
    simp only [decide_eq_true_eq]
    exact hi j
  rw [hnone]

theorem multiSubstConst_eq_inr {Ss : List (Finset σ)} (hSs : Ss.Pairwise Disjoint)
    (b : Fin Ss.length → Bool) {i : σ} (j : Fin Ss.length) (hij : i ∈ Ss[j]) :
    multiSubstConst (K := K) Ss b i = Sum.inr (bif b j then 1 else 0) := by
  unfold multiSubstConst
  cases hq : (List.finRange Ss.length).find?
      (fun k => @decide (i ∈ Ss[k]) (Classical.propDecidable _)) with
  | none =>
    have hfalse := (List.find?_eq_none.1 hq) j (List.mem_finRange j)
    simp only [decide_eq_true_eq] at hfalse
    exact absurd hij hfalse
  | some k =>
    have hk : i ∈ Ss[k] := by
      have := List.find?_some hq
      simpa using this
    have hkj : k = j := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact Finset.disjoint_left.1
          ((List.pairwise_iff_getElem.1 hSs) k.1 j.1 k.2 j.2 hlt) hk hij
      · exact Finset.disjoint_left.1
          ((List.pairwise_iff_getElem.1 hSs) j.1 k.1 j.2 k.2 hgt) hij hk
    subst hkj
    rfl

/-- Expansion of an iterated Boolean sum over pairwise disjoint sets as a sum over all `2^ℓ`
Boolean assignments. -/
theorem iterBoolSum_eq_sum_bool (Ss : List (Finset σ)) (hSs : Ss.Pairwise Disjoint)
    (P : MvPolynomial σ K) :
    iterBoolSum Ss P = ∑ b : Fin Ss.length → Bool, projection (multiSubstConst Ss b) P := by
  induction Ss with
  | nil =>
    simp only [iterBoolSum_nil]
    have hsub (b : Fin ([] : List (Finset σ)).length → Bool) :
        multiSubstConst (K := K) [] b = (Sum.inl : σ → σ ⊕ K) :=
      funext fun i => multiSubstConst_eq_inl b fun j => j.elim0
    simp_rw [hsub, projection_inl, AlgHom.id_apply]
    simp
  | cons S Ss ih =>
    have hSs' := List.pairwise_cons.1 hSs
    rw [iterBoolSum_cons, ih hSs'.2, boolSumOn, map_sum, map_sum, ← Finset.sum_add_distrib]
    let consEquiv : Bool × (Fin Ss.length → Bool) ≃ (Fin (S :: Ss).length → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun j => f j.succ)
        left_inv := fun ⟨c, g⟩ => Prod.ext (by simp) (funext fun j => by simp)
        right_inv := fun f => funext fun j => Fin.cases (by simp) (fun k => by simp) j }
    rw [← consEquiv.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hbranch (c : Bool) :
        projection (substSetConst S (bif c then (1 : K) else 0))
          (projection (multiSubstConst Ss b) P) =
        projection (multiSubstConst (S :: Ss) (consEquiv (c, b))) P := by
      rw [projection_projection]
      congr 2
      funext i
      by_cases hiS : i ∈ S
      · have hnot : ∀ j : Fin Ss.length, i ∉ Ss[j] := fun j =>
          Finset.disjoint_left.1 (hSs'.1 Ss[j] (List.getElem_mem j.isLt)) hiS
        rw [multiSubstConst_eq_inl b hnot, Sum.elim_inl, substSetConst_apply_mem hiS,
          multiSubstConst_eq_inr hSs _ (0 : Fin (S :: Ss).length) (by simpa using hiS)]
        rfl
      · by_cases hex : ∃ j : Fin Ss.length, i ∈ Ss[j]
        · obtain ⟨j, hj⟩ := hex
          rw [multiSubstConst_eq_inr hSs'.2 b j hj, Sum.elim_inr,
            multiSubstConst_eq_inr hSs _ j.succ (by simpa using hj)]
          rfl
        · push Not at hex
          rw [multiSubstConst_eq_inl b hex, Sum.elim_inl, substSetConst_apply_notMem hiS,
            multiSubstConst_eq_inl _ fun k => by
              rcases k with ⟨kv, hkv⟩
              cases kv with
              | zero => exact hiS
              | succ kv => exact hex ⟨kv, Nat.lt_of_succ_lt_succ hkv⟩]
    rw [add_comm]
    have h0 := hbranch false
    have h1 := hbranch true
    simpa only [Bool.cond_false, Bool.cond_true] using congrArg₂ (· + ·) h1 h0

/-- Bridge between `Cslib.Circuits.Arithmetic.booleanSum` and `iterBoolSum` on singletons of
the last `m` variables. -/
theorem rename_castAdd_booleanSum_eq_iterBoolSum {n m : ℕ}
    (P : MvPolynomial (Fin (n + m)) K) :
    rename (Fin.castAdd m) (booleanSum m P) =
      iterBoolSum (List.ofFn fun j : Fin m => {Fin.natAdd n j}) P := by
  have hdisj : (List.ofFn fun j : Fin m => ({Fin.natAdd n j} : Finset (Fin (n + m)))).Pairwise
      Disjoint := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn, Finset.disjoint_singleton]
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd] at this
    omega
  rw [iterBoolSum_eq_sum_bool _ hdisj, booleanSum, map_sum]
  let eLen : Fin (List.ofFn fun j : Fin m => ({Fin.natAdd n j} : Finset (Fin (n + m)))).length ≃
      Fin m := finCongr (List.length_ofFn ..)
  rw [← (Equiv.arrowCongr eLen (Equiv.refl Bool)).sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [rename_eq_aeval, projection, projection]
  change ((aeval _).comp (aeval _)) P = aeval _ P
  congr 1
  refine algHom_ext fun i => ?_
  simp only [AlgHom.comp_apply, aeval_X]
  induction i using Fin.addCases with
  | left a =>
    rw [multiSubstConst_eq_inl]
    · simp [booleanAssignment]
    · intro j
      simp only [Fin.getElem_fin, List.getElem_ofFn, Finset.mem_singleton]
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
  | right k =>
    rw [multiSubstConst_eq_inr hdisj b (eLen.symm k) (by simp [eLen])]
    simp [booleanAssignment, Equiv.arrowCongr]

end BoolSum

/-! ### The three VNP-hardness properties, `α_f`, `dc`, and border complexity -/

section ComplexityDefinitions

variable {K : Type*} [CommRing K]

/-- Property (1) of `boolean_sum.tex:268`: `f` *simulates formulas* (`VF`-hard) if every
arithmetic formula of size `s` computes a polynomial that is a scaled projection of `f.poly i`
for some `i ≤ t s`, where `t : ℕ → ℕ` is polynomially bounded. -/
@[expose] def SimulatesFormulas (f : PolynomialFamily K) : Prop :=
  ∃ t : ℕ → ℕ, PolynomiallyBounded t ∧
    ∀ {n : ℕ} (F : Formula (arithSignature K) n),
      ∃ i ≤ t F.size,
        IsScaledProjection (F.eval (arithInterpretationWith K C) X) (f.poly i)

/-- Property (2) of `boolean_sum.tex:275`: `k` variable instances are sufficient for Boolean
sums of `f` if every iterated Boolean sum `Σ_{S_1} ... Σ_{S_ℓ} f_i` over pairwise disjoint
subsets is a scaled projection of `Σ_{T_1} ... Σ_{T_{ℓ'}} f_m` with pairwise disjoint `T_j` of
size `k`, where `m` and `ℓ'` are polynomially bounded in `i + ℓ`. -/
@[expose] def SufficientBoolSumVars (k : ℕ) (f : PolynomialFamily K) : Prop :=
  ∃ (pL pM : ℕ → ℕ), PolynomiallyBounded pL ∧ PolynomiallyBounded pM ∧
    ∀ (i : ℕ) (Ss : List (Finset (Fin (f.vars i)))), Ss.Pairwise Disjoint →
      ∃ (m : ℕ) (Ts : List (Finset (Fin (f.vars m)))),
        m ≤ pM (i + Ss.length) ∧ Ts.length ≤ pL (i + Ss.length) ∧
        Ts.Pairwise Disjoint ∧ (∀ T ∈ Ts, T.card = k) ∧
        IsScaledProjection (iterBoolSum Ss (f.poly i)) (iterBoolSum Ts (f.poly m))

/-- Property (3) / Definition of `α_f(s)` (`boolean_sum.tex:277-283`): the additive cost of
eliminating a Boolean sum over at most `s` variables of `f` by a simple scaled projection. -/
noncomputable def boolSumCost (f : PolynomialFamily K) (s : ℕ) : ℕ∞ :=
  ⨅ (k : ℕ)
    (_ : ∀ (n : ℕ) (S : Finset (Fin (f.vars n))), S.card ≤ s →
      IsSimpleScaledProjection (boolSumOn S (f.poly n)) (f.poly (n + k))),
    (k : ℕ∞)

theorem boolSumCost_le {f : PolynomialFamily K} {s k : ℕ}
    (h : ∀ (n : ℕ) (S : Finset (Fin (f.vars n))), S.card ≤ s →
      IsSimpleScaledProjection (boolSumOn S (f.poly n)) (f.poly (n + k))) :
    boolSumCost f s ≤ k :=
  iInf₂_le k h

theorem le_boolSumCost_iff {f : PolynomialFamily K} {s : ℕ} {b : ℕ∞} :
    b ≤ boolSumCost f s ↔
      ∀ k : ℕ, (∀ (n : ℕ) (S : Finset (Fin (f.vars n))), S.card ≤ s →
        IsSimpleScaledProjection (boolSumOn S (f.poly n)) (f.poly (n + k))) →
        b ≤ k :=
  le_iInf₂_iff

theorem boolSumCost_eq_top_iff {f : PolynomialFamily K} {s : ℕ} :
    boolSumCost f s = ⊤ ↔
      ∀ k : ℕ, ¬ ∀ (n : ℕ) (S : Finset (Fin (f.vars n))), S.card ≤ s →
        IsSimpleScaledProjection (boolSumOn S (f.poly n)) (f.poly (n + k)) := by
  rw [eq_top_iff, le_boolSumCost_iff]
  simp

theorem boolSumCost_ne_top_iff {f : PolynomialFamily K} {s : ℕ} :
    boolSumCost f s ≠ ⊤ ↔
      ∃ k : ℕ, ∀ (n : ℕ) (S : Finset (Fin (f.vars n))), S.card ≤ s →
        IsSimpleScaledProjection (boolSumOn S (f.poly n)) (f.poly (n + k)) := by
  rw [ne_eq, boolSumCost_eq_top_iff]
  push Not
  rfl

/-- Determinantal complexity `dc(P)` under scaled projections (`boolean_sum.tex:389-392`): the
minimum `k` such that `P` is a scaled projection of `det_k`. -/
noncomputable def scaledDetComplexity {σ : Type*} (P : MvPolynomial σ K) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : IsScaledProjection P (genericMatrix K k).det), (k : ℕ∞)

theorem scaledDetComplexity_le {σ : Type*} {P : MvPolynomial σ K} {k : ℕ}
    (h : IsScaledProjection P (genericMatrix K k).det) :
    scaledDetComplexity P ≤ k :=
  iInf₂_le k h

theorem le_scaledDetComplexity_iff {σ : Type*} {P : MvPolynomial σ K} {b : ℕ∞} :
    b ≤ scaledDetComplexity P ↔
      ∀ k : ℕ, IsScaledProjection P (genericMatrix K k).det → b ≤ k :=
  le_iInf₂_iff

/-- A polynomial family `f` is *VNP-hard* (`boolean_sum.tex:302`) if every family in `VNP K` is a
scaled p-projection of `f`. -/
@[expose] def IsVNPHard (f : PolynomialFamily K) : Prop :=
  ∀ g ∈ VNP K, IsScaledPProjection g f

end ComplexityDefinitions

/-! ### Border approximation and border complexity -/

section BorderDefinitions

variable {K : Type*} [Field K]

/-- `F ∈ K(ε)[σ]` is a *border approximation* of `f ∈ K[σ]` (`boolean_sum.tex:286-290`,
`boolean_sum.tex:400-405`): there exist `g ∈ K[ε][σ]`, `Q ∈ K[ε]`, and `M ∈ ℤ` such that
`F = (ε^M * f + ε^(M+1) * g) / (1 + ε * Q(ε))`. -/
@[expose] def IsBorderApprox {σ : Type*} (F : MvPolynomial σ (RatFunc K))
    (f : MvPolynomial σ K) : Prop :=
  ∃ (g : MvPolynomial σ (Polynomial K)) (Q : Polynomial K) (M : ℤ),
    F = C (RatFunc.X ^ M / (1 + RatFunc.X * algebraMap (Polynomial K) (RatFunc K) Q)) *
      (MvPolynomial.map RatFunc.C f +
        C (RatFunc.X : RatFunc K) *
          MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K)) g)

/-- Every polynomial is a border approximation of itself (`M = 0`, `g = 0`, `Q = 0`). -/
theorem isBorderApprox_map_C {σ : Type*} (f : MvPolynomial σ K) :
    IsBorderApprox (MvPolynomial.map RatFunc.C f) f :=
  ⟨0, 0, 0, by simp⟩

/-- Border determinantal complexity `underline{dc}(f)` (`boolean_sum.tex:400-405`,
`boolean_sum.tex:592`): the minimum `k` such that some border approximation `F` of `f` has
`scaledDetComplexity F ≤ k`. -/
noncomputable def borderDetComplexity {σ : Type*} (f : MvPolynomial σ K) : ℕ∞ :=
  ⨅ (k : ℕ)
    (_ : ∃ F : MvPolynomial σ (RatFunc K), IsBorderApprox F f ∧
      IsScaledProjection F (genericMatrix (RatFunc K) k).det),
    (k : ℕ∞)

theorem borderDetComplexity_le {σ : Type*} {f : MvPolynomial σ K} {k : ℕ}
    {F : MvPolynomial σ (RatFunc K)} (hF : IsBorderApprox F f)
    (hproj : IsScaledProjection F (genericMatrix (RatFunc K) k).det) :
    borderDetComplexity f ≤ k :=
  iInf₂_le k ⟨F, hF, hproj⟩

theorem le_borderDetComplexity_iff {σ : Type*} {f : MvPolynomial σ K} {b : ℕ∞} :
    b ≤ borderDetComplexity f ↔
      ∀ (k : ℕ) (F : MvPolynomial σ (RatFunc K)), IsBorderApprox F f →
        IsScaledProjection F (genericMatrix (RatFunc K) k).det → b ≤ k := by
  simp only [borderDetComplexity, le_iInf₂_iff, exists_imp, and_imp]

/-- Literal border Boolean-sum cost from `boolean_sum.tex:285-290`: minimum `k` for which there
exists a border sequence `F = (F_i)` over `K(ε)` approximating `f = (f_i)` componentwise with
`α_F(s) ≤ k`. See `borderBoolSumCostLiteral_det_two_le_one` for a proof that this literal
formulation collapses to `≤ 1` for the determinant. -/
noncomputable def borderBoolSumCostLiteral (f : PolynomialFamily K) (s : ℕ) : ℕ∞ :=
  ⨅ (k : ℕ)
    (_ : ∃ F : ∀ i, MvPolynomial (Fin (f.vars i)) (RatFunc K),
      (∀ i, IsBorderApprox (F i) (f.poly i)) ∧
      boolSumCost (⟨f.vars, F⟩ : PolynomialFamily (RatFunc K)) s ≤ k),
    (k : ℕ∞)

theorem borderBoolSumCostLiteral_le {f : PolynomialFamily K} {s k : ℕ}
    (F : ∀ i, MvPolynomial (Fin (f.vars i)) (RatFunc K))
    (happrox : ∀ i, IsBorderApprox (F i) (f.poly i))
    (hcost : boolSumCost (⟨f.vars, F⟩ : PolynomialFamily (RatFunc K)) s ≤ k) :
    borderBoolSumCostLiteral f s ≤ k :=
  iInf₂_le k ⟨F, happrox, hcost⟩

/-- Repaired border Boolean-sum cost (`boolean_sum.tex:285-290`, `boolean_sum.tex:400-405`):
minimum `k` such that for every `n` and `S` with `S.card ≤ s`, the Boolean sum `Σ_S f_n` admits
a border approximation over `K(ε)` that is a simple scaled projection of `f_{n + k}` (with its
coefficients lifted into `K(ε)`). -/
noncomputable def borderBoolSumCost (f : PolynomialFamily K) (s : ℕ) : ℕ∞ :=
  ⨅ (k : ℕ)
    (_ : ∀ (n : ℕ) (S : Finset (Fin (f.vars n))), S.card ≤ s →
      ∃ F : MvPolynomial (Fin (f.vars n)) (RatFunc K),
        IsBorderApprox F (boolSumOn S (f.poly n)) ∧
        IsSimpleScaledProjection F (MvPolynomial.map RatFunc.C (f.poly (n + k)))),
    (k : ℕ∞)

theorem borderBoolSumCost_eq_top_iff {f : PolynomialFamily K} {s : ℕ} :
    borderBoolSumCost f s = ⊤ ↔
      ∀ k : ℕ, ¬ ∀ (n : ℕ) (S : Finset (Fin (f.vars n))), S.card ≤ s →
        ∃ F : MvPolynomial (Fin (f.vars n)) (RatFunc K),
          IsBorderApprox F (boolSumOn S (f.poly n)) ∧
          IsSimpleScaledProjection F (MvPolynomial.map RatFunc.C (f.poly (n + k))) := by
  rw [eq_top_iff, borderBoolSumCost, le_iInf₂_iff]
  simp

end BorderDefinitions

end Papers.arxiv_2502_02442
