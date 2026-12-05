module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Bugra Kilictas, Taylan Alpay,
   "Transfinite Fixed Points in Alpay Algebra as Ordinal Game Equilibria in Dependent Type
   Theory", arXiv:2507.19245, https://arxiv.org/abs/2507.19245. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19245.GameEquilibria
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Non-Vacuity Witnesses

This module proves unconditional, concrete, intended-domain non-vacuity witnesses for every
headline theorem and custom predicate in `Papers.arxiv_2507_19245`, including:

* `nonvacuity_pairwiseContractive_nat`: infinite-state pairwise contraction `n ↦ n / 2` on `ℕ`.
* `nonvacuity_metric_banach_strictly_omega`: `x ↦ x / 2` on `ℝ` starting at `1`, which does not
  stabilize at any finite stage `n : ℕ` and reaches its unique fixed point `0` strictly at
  `Ordinal.omega0`.
* `nonvacuity_lattice_stabilizes_strictly_omega_add_one`: a monotone operator on the complete
  lattice `Set (Option ℕ)` whose transfinite iteration fails to stabilize at every finite stage
  and at `Ordinal.omega0`, stabilizing for the first time strictly at `Ordinal.omega0 + 1`.
* `nonvacuity_nested_banach_game`: coupled affine two-layer Banach game on `ℝ × ℝ` converging
  at `Ordinal.omega0` to the unique complete semantic equilibrium `(3 / 8, 1 / 8)`.
* `nonvacuity_potential_game_convergence`: a 2-player coordination `Cslib.GameTheory.CostGame`
  with exact potential and deterministic improvement dynamics converging from a non-Nash profile.
* `nonvacuity_lambek_nat_initial_algebra`: concrete initial algebra `ℕ` for `X ↦ PUnit ⊕ X`
  instantiating Lambek's Lemma `PUnit ⊕ ℕ ≅ ℕ`.
-/

public section

namespace Papers.arxiv_2507_19245

section ConcreteFixedPointWitnesses

/-- Unconditional intended-domain witness for `IsPairwiseContractive`, `IsProgressive`, and
`formal_transfinite_fixed_point_unique_of_pairwiseContractive` on the infinite carrier `ℕ` with
nontrivial map `n ↦ n / 2` and discrepancy `max`. -/
theorem nonvacuity_pairwiseContractive_nat :
    let phi : ℕ → ℕ := fun n ↦ n / 2
    WellFounded ((· < ·) : ℕ → ℕ → Prop) ∧
      IsPairwiseContractive phi (· < ·) max ∧
      IsProgressive phi (· < ·) (fun n ↦ max n (phi n)) ∧
      phi 7 ≠ 7 ∧
      discreteTransfiniteIter.{0} phi 7 (3 : Ordinal.{0}) = 0 ∧
      Function.IsFixedPt phi 0 ∧
      ∀ y : ℕ, Function.IsFixedPt phi y → y = 0 := by
  let phi : ℕ → ℕ := fun n ↦ n / 2
  have hContr : IsPairwiseContractive phi (· < ·) max := by
    rw [isPairwiseContractive_iff]
    intro x y hxy
    change max (x / 2) (y / 2) < max x y
    omega
  refine ⟨wellFounded_lt, hContr, hContr.isProgressive, by decide, ?_, rfl, ?_⟩
  · have h3 : discreteTransfiniteIter.{0} phi 7 ((3 : ℕ) : Ordinal.{0}) = phi^[3] 7 :=
      discreteTransfiniteIter_natCast phi 7 3
    simpa [phi] using h3
  · intro y hy
    change y / 2 = y at hy
    omega

/-- Unconditional intended-domain witness for `formal_transfinite_fixed_point_unique_of_contracting`
on `ℝ` (`phi x = x / 2`, `x₀ = 1`), showing genuine stabilization strictly at the limit ordinal
`Ordinal.omega0` and non-stabilization at every finite stage `n : ℕ`. -/
theorem nonvacuity_metric_banach_strictly_omega :
    let phi : ℝ → ℝ := fun x ↦ x / 2
    ∃ (_ : ContractingWith (1 / 2 : NNReal) phi),
      (∀ n : ℕ, topologicalTransfiniteIter.{0} phi 1 (n : Ordinal.{0}) = (1 / 2 : ℝ) ^ n) ∧
      (∀ n : ℕ, topologicalTransfiniteIter.{0} phi 1 (n : Ordinal.{0}) ≠ 0) ∧
      topologicalTransfiniteIter.{0} phi 1 Ordinal.omega0 = 0 ∧
      IsStableIter (topologicalTransfiniteIter.{0} phi 1) 0 ∧
      Function.IsFixedPt phi 0 ∧
      (∀ y : ℝ, Function.IsFixedPt phi y → y = 0) := by
  let phi : ℝ → ℝ := fun x ↦ x / 2
  have hf : ContractingWith (1 / 2 : NNReal) phi := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have heq : x / 2 - y / 2 = (1 / 2 : ℝ) * (x - y) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hiter : ∀ n : ℕ, phi^[n] (1 : ℝ) = (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ]
      change (1 / 2 : ℝ) ^ n / 2 = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ)
      ring
  have hfix0 : Function.IsFixedPt phi (0 : ℝ) := by
    change (0 : ℝ) / 2 = 0
    norm_num
  have hfpEq : hf.fixedPoint phi = 0 := (hf.fixedPoint_unique hfix0).symm
  obtain ⟨hω, _, hStab, _, _, hUniq⟩ :=
    formal_transfinite_fixed_point_unique_of_contracting.{0} hf (1 : ℝ)
  rw [hfpEq] at hω hStab hUniq
  refine ⟨hf, ?_, ?_, hω, hStab, hfix0, hUniq⟩
  · intro n
    rw [topologicalTransfiniteIter_natCast, hiter n]
  · intro n
    rw [topologicalTransfiniteIter_natCast, hiter n]
    exact pow_ne_zero n (by norm_num)

/-- Monotone operator on `Set (Option ℕ)` whose transfinite iteration from `∅` requires
`Ordinal.omega0 + 1` steps to stabilize: inserts `some 0`, shifts `some n` to `some (n + 1)`, and
inserts `none` only once every `some n` is present. -/
def omegaSuccOp : Set (Option ℕ) →o Set (Option ℕ) where
  toFun s :=
    { x | match x with
      | some 0 => True
      | some (n + 1) => some n ∈ s
      | none => ∀ n : ℕ, some n ∈ s }
  monotone' := by
    intro s t hst x hx
    cases x with
    | none => exact fun n ↦ hst (hx n)
    | some k =>
      cases k with
      | zero => trivial
      | succ n => exact hst hx

/-- Unconditional intended-domain witness for `latticeTransfiniteIter_stabilizes_at_lfp`
stabilizing strictly at `Ordinal.omega0 + 1` (neither at any finite stage `n < ω` nor at `ω`). -/
theorem nonvacuity_lattice_stabilizes_strictly_omega_add_one :
    let X := latticeTransfiniteIter.{0} omegaSuccOp ⊥
    (∀ n : ℕ, X (n : Ordinal.{0}) = { x : Option ℕ | ∃ k < n, x = some k }) ∧
      (∀ n : ℕ, ¬ Function.IsFixedPt omegaSuccOp (X (n : Ordinal.{0}))) ∧
      X Ordinal.omega0 = { x : Option ℕ | ∃ k : ℕ, x = some k } ∧
      ¬ Function.IsFixedPt omegaSuccOp (X Ordinal.omega0) ∧
      X (Ordinal.omega0 + 1) = Set.univ ∧
      omegaSuccOp.lfp = Set.univ ∧
      Function.IsFixedPt omegaSuccOp (X (Ordinal.omega0 + 1)) ∧
      IsStableIter X Set.univ := by
  let X := latticeTransfiniteIter.{0} omegaSuccOp ⊥
  have hnat : ∀ n : ℕ, X (n : Ordinal.{0}) = { x : Option ℕ | ∃ k < n, x = some k } := by
    intro n
    induction n with
    | zero =>
      ext x
      simp [X]
    | succ n ih =>
      have hsucc : X ((n + 1 : ℕ) : Ordinal.{0}) = omegaSuccOp (X (n : Ordinal.{0})) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact latticeTransfiniteIter_add_one (⇑omegaSuccOp) (⊥ : Set (Option ℕ)) (n : Ordinal.{0})
      rw [hsucc, ih]
      ext x
      cases x with
      | none =>
        constructor
        · intro h
          obtain ⟨k, hk, hkn⟩ := h n
          cases hkn
          omega
        · rintro ⟨k, -, hEq⟩
          cases hEq
      | some m =>
        cases m with
        | zero =>
          constructor
          · intro _
            exact ⟨0, Nat.zero_lt_succ n, rfl⟩
          · intro _
            trivial
        | succ k =>
          constructor
          · rintro ⟨j, hj, hEq⟩
            cases hEq
            exact ⟨k + 1, Nat.succ_lt_succ hj, rfl⟩
          · rintro ⟨j, hj, hEq⟩
            cases hEq
            exact ⟨k, Nat.lt_of_succ_lt_succ hj, rfl⟩
  have hnotFin : ∀ n : ℕ, ¬ Function.IsFixedPt omegaSuccOp (X (n : Ordinal.{0})) := by
    intro n hfix
    have hmem : some n ∈ omegaSuccOp (X (n : Ordinal.{0})) := by
      cases n with
      | zero => trivial
      | succ k =>
        rw [hnat (k + 1)]
        exact ⟨k, Nat.lt_succ_self k, rfl⟩
    rw [hfix.eq, hnat n] at hmem
    rcases hmem with ⟨k, hk, hEq⟩
    cases hEq
    omega
  have hω : X Ordinal.omega0 = { x : Option ℕ | ∃ k : ℕ, x = some k } := by
    have hlim : X Ordinal.omega0 = ⨆ β : Set.Iio (Ordinal.omega0 : Ordinal.{0}), X β.1 :=
      latticeTransfiniteIter_limit (⇑omegaSuccOp) (⊥ : Set (Option ℕ)) Ordinal.isSuccLimit_omega0
    rw [hlim, Set.iSup_eq_iUnion]
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨β, hβ⟩, hx⟩
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
      rw [hnat n] at hx
      rcases hx with ⟨k, _, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      refine ⟨⟨((k + 1 : ℕ) : Ordinal.{0}), Ordinal.natCast_lt_omega0 (k + 1)⟩, ?_⟩
      rw [hnat (k + 1)]
      exact ⟨k, Nat.lt_succ_self k, rfl⟩
  have hnotω : ¬ Function.IsFixedPt omegaSuccOp (X Ordinal.omega0) := by
    intro hfix
    have hnone : (none : Option ℕ) ∈ omegaSuccOp (X Ordinal.omega0) := by
      intro k
      rw [hω]
      exact ⟨k, rfl⟩
    rw [hfix.eq, hω] at hnone
    rcases hnone with ⟨k, hEq⟩
    cases hEq
  have hω1 : X (Ordinal.omega0 + 1) = Set.univ := by
    rw [show X (Ordinal.omega0 + 1) = omegaSuccOp (X Ordinal.omega0) from
      latticeTransfiniteIter_add_one (⇑omegaSuccOp) (⊥ : Set (Option ℕ)) Ordinal.omega0, hω]
    ext x
    cases x with
    | none =>
      simp only [Set.mem_univ, iff_true]
      intro k
      exact ⟨k, rfl⟩
    | some m =>
      cases m with
      | zero =>
        simp only [Set.mem_univ, iff_true]
        trivial
      | succ k =>
        simp only [Set.mem_univ, iff_true]
        exact ⟨k, rfl⟩
  have hfixω1 : Function.IsFixedPt omegaSuccOp (X (Ordinal.omega0 + 1)) := by
    rw [hω1]
    change omegaSuccOp Set.univ = Set.univ
    ext x
    cases x with
    | none =>
      simp only [Set.mem_univ, iff_true]
      intro _
      trivial
    | some m =>
      cases m with
      | zero =>
        simp only [Set.mem_univ, iff_true]
        trivial
      | succ _ =>
        simp only [Set.mem_univ, iff_true]
        trivial
  have hlfp : omegaSuccOp.lfp = Set.univ := by
    apply le_antisymm le_top
    have hle := latticeTransfiniteIter_le_lfp omegaSuccOp (Ordinal.omega0 + 1)
    have hEq : latticeTransfiniteIter.{0} omegaSuccOp ⊥ (Ordinal.omega0 + 1) = Set.univ := hω1
    rw [hEq] at hle
    exact hle
  have hStab : IsStableIter X Set.univ := by
    rw [isStableIter_iff]
    refine ⟨Ordinal.omega0 + 1, fun β hβ ↦ ?_⟩
    apply le_antisymm le_top
    have hmono := latticeTransfiniteIter_monotone omegaSuccOp hβ
    rw [show latticeTransfiniteIter.{0} omegaSuccOp ⊥ (Ordinal.omega0 + 1) = Set.univ from hω1]
      at hmono
    exact hmono
  exact ⟨hnat, hnotFin, hω, hnotω, hω1, hlfp, hfixω1, hStab⟩

end ConcreteFixedPointWitnesses

section ConcreteGameAndCategoryWitnesses

/-- Unconditional intended-domain witness for `semantic_convergence_game_nested_banach` on
`ℝ × ℝ`: inner sub-game `inner x y = (x + y) / 4` and outer update `phiExt x y = (x + y + 1) / 4`
converge at `Ordinal.omega0` to the unique complete semantic equilibrium `(3 / 8, 1 / 8)`. -/
theorem nonvacuity_nested_banach_game :
    let phiExt : ℝ → ℝ → ℝ := fun x y ↦ (x + y + 1) / 4
    let inner : ℝ → ℝ → ℝ := fun x y ↦ (x + y) / 4
    ∃ (hSub : ∀ x : ℝ, ∃! y : ℝ, Function.IsFixedPt (inner x) y)
      (_ : ContractingWith (1 / 2 : NNReal) (reducedGlobalOp phiExt inner hSub)),
      IsCompleteSemanticEquilibrium phiExt inner (3 / 8, 1 / 8) ∧
      (∀ p : ℝ × ℝ, IsCompleteSemanticEquilibrium phiExt inner p → p = (3 / 8, 1 / 8)) ∧
      ∀ x₀ : ℝ,
        topologicalTransfiniteIter.{0} (reducedGlobalOp phiExt inner hSub) x₀ Ordinal.omega0 =
          3 / 8 := by
  let phiExt : ℝ → ℝ → ℝ := fun x y ↦ (x + y + 1) / 4
  let inner : ℝ → ℝ → ℝ := fun x y ↦ (x + y) / 4
  have hInner : ∀ x : ℝ, ContractingWith (1 / 4 : NNReal) (inner x) := by
    intro x
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have heq : inner x y₁ - inner x y₂ = (1 / 4 : ℝ) * (y₁ - y₂) := by
      simp only [inner]; ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  have hCtx : ∀ x₁ x₂ y : ℝ,
      dist (inner x₁ y) (inner x₂ y) ≤ ((1 / 4 : NNReal) : ℝ) * dist x₁ x₂ := by
    intro x₁ x₂ y
    rw [Real.dist_eq, Real.dist_eq]
    have heq : inner x₁ y - inner x₂ y = (1 / 4 : ℝ) * (x₁ - x₂) := by
      simp only [inner]; ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  have hExt : ∀ x₁ x₂ y₁ y₂ : ℝ,
      dist (phiExt x₁ y₁) (phiExt x₂ y₂) ≤
        ((1 / 4 : NNReal) : ℝ) * dist x₁ x₂ + ((1 / 4 : NNReal) : ℝ) * dist y₁ y₂ := by
    intro x₁ x₂ y₁ y₂
    rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
    have heq : phiExt x₁ y₁ - phiExt x₂ y₂ =
        (1 / 4 : ℝ) * (x₁ - x₂) + (1 / 4 : ℝ) * (y₁ - y₂) := by
      simp only [phiExt]; ring
    rw [heq]
    calc
      |(1 / 4 : ℝ) * (x₁ - x₂) + (1 / 4 : ℝ) * (y₁ - y₂)|
        ≤ |(1 / 4 : ℝ) * (x₁ - x₂)| + |(1 / 4 : ℝ) * (y₁ - y₂)| := abs_add_le _ _
      _ = (1 / 4 : ℝ) * |x₁ - x₂| + (1 / 4 : ℝ) * |y₁ - y₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      _ = ((1 / 4 : NNReal) : ℝ) * |x₁ - x₂| + ((1 / 4 : NNReal) : ℝ) * |y₁ - y₂| := by
          norm_num
  have hBound : ((1 / 4 : NNReal) : ℝ) +
      ((1 / 4 : NNReal) : ℝ) * ((1 / 4 : NNReal) : ℝ) / (1 - ((1 / 4 : NNReal) : ℝ)) ≤
      ((1 / 2 : NNReal) : ℝ) := by
    norm_num
  obtain ⟨hSub, hPhi, _, hUniq, hConv⟩ :=
    semantic_convergence_game_nested_banach.{0, 0} hInner hCtx hExt (by norm_num) hBound
  have hEq : IsCompleteSemanticEquilibrium phiExt inner (3 / 8, 1 / 8) := by
    rw [isCompleteSemanticEquilibrium_iff]
    constructor <;> simp only [phiExt, inner] <;> norm_num
  have hstar : (hPhi.fixedPoint (reducedGlobalOp phiExt inner hSub),
      subgameEquilibrium inner hSub (hPhi.fixedPoint (reducedGlobalOp phiExt inner hSub))) =
      (3 / 8, 1 / 8) :=
    (hUniq (3 / 8, 1 / 8) hEq).symm
  have hxstar : hPhi.fixedPoint (reducedGlobalOp phiExt inner hSub) = 3 / 8 :=
    congrArg Prod.fst hstar
  refine ⟨hSub, hPhi, hEq, ?_, ?_⟩
  · intro p hp
    exact (hUniq p hp).trans hstar
  · intro x₀
    rw [(hConv x₀).1, hxstar]

/-- Concrete 2-player coordination `Cslib.GameTheory.CostGame`: both players pay `0` on `(0, 0)`,
`1` on `(1, 1)`, and `3` when miscoordinated (`main.tex:117, 260`). -/
def coordinationGame : Cslib.GameTheory.CostGame (Fin 2) (fun _ ↦ Fin 2) where
  cost _ s := if s 0 = s 1 then (if s 0 = 0 then 0 else 1) else 3

/-- Exact potential for `coordinationGame`. -/
def coordinationPotential (s : Fin 2 → Fin 2) : ℝ :=
  if s 0 = s 1 then (if s 0 = 0 then 0 else 1) else 3

/-- Deterministic best-response improvement rule for `coordinationGame`: keeps coordinated
profiles fixed and updates player `0` to match player `1` on miscoordinated profiles. -/
def coordinationImprove (s : Fin 2 → Fin 2) : Fin 2 → Fin 2 :=
  if s 0 = s 1 then s else Function.update s 0 (s 1)

/-- Unconditional intended-domain witness for `potentialGame_transfinite_convergence` on
`coordinationGame`, starting from the non-Nash profile `fun i ↦ i` (`(0, 1)`) and converging to
a pure Nash equilibrium. -/
theorem nonvacuity_potential_game_convergence :
    coordinationGame.IsExactPotential coordinationPotential ∧
      coordinationGame.IsGeneralizedOrdinalPotential coordinationPotential ∧
      IsImprovementRule coordinationGame coordinationImprove ∧
      ¬ coordinationGame.IsPureNash (fun i : Fin 2 ↦ i) ∧
      ∃ Ω : Ordinal.{0}, Ω < Ordinal.omega0 ∧
        coordinationGame.IsPureNash
          (discreteTransfiniteIter.{0} coordinationImprove (fun i : Fin 2 ↦ i) Ω) ∧
        IsStableIter (discreteTransfiniteIter.{0} coordinationImprove (fun i : Fin 2 ↦ i))
          (discreteTransfiniteIter.{0} coordinationImprove (fun i : Fin 2 ↦ i) Ω) := by
  have hExact : coordinationGame.IsExactPotential coordinationPotential := by
    intro s i a
    rfl
  have hPot : coordinationGame.IsGeneralizedOrdinalPotential coordinationPotential :=
    hExact.isGeneralizedOrdinalPotential
  have hNash_iff : ∀ s : Fin 2 → Fin 2, coordinationGame.IsPureNash s ↔ s 0 = s 1 := by
    intro s
    constructor
    · intro hN
      by_contra hne
      have hle := hN 0 (s 1)
      have h1 : coordinationGame.cost 0 s = 3 := by
        simp [coordinationGame, hne]
      have h2 : coordinationGame.cost 0 (Function.update s 0 (s 1)) ≤ 1 := by
        simp only [coordinationGame, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        split_ifs <;> norm_num
      linarith
    · intro heq i a
      by_cases hi : i = 0
      · subst hi
        by_cases ha : a = s 1
        · simp [coordinationGame, heq, ha]
        · have h1 : coordinationGame.cost 0 s ≤ 1 := by
            simp only [coordinationGame, heq, ↓reduceIte]
            split_ifs <;> norm_num
          have h2 : coordinationGame.cost 0 (Function.update s 0 a) = 3 := by
            simp [coordinationGame, ha]
          linarith
      · have hi1 : i = 1 := by omega
        subst hi1
        by_cases ha : s 0 = a
        · simp [coordinationGame, ← ha, heq]
        · have h1 : coordinationGame.cost 1 s ≤ 1 := by
            simp only [coordinationGame, heq, ↓reduceIte]
            split_ifs <;> norm_num
          have h2 : coordinationGame.cost 1 (Function.update s 1 a) = 3 := by
            simp [coordinationGame, ha]
          linarith
  have hRule : IsImprovementRule coordinationGame coordinationImprove := by
    rw [isImprovementRule_iff]
    constructor
    · intro s hN
      have heq : s 0 = s 1 := (hNash_iff s).mp hN
      simp [coordinationImprove, heq]
    · intro s hNotN
      have hne : s 0 ≠ s 1 := mt (hNash_iff s).mpr hNotN
      refine ⟨0, s 1, by simp [coordinationImprove, hne], ?_⟩
      have h1 : coordinationGame.cost 0 s = 3 := by
        simp [coordinationGame, hne]
      have h2 : coordinationGame.cost 0 (Function.update s 0 (s 1)) ≤ 1 := by
        simp only [coordinationGame, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        split_ifs <;> norm_num
      have himpEq : coordinationImprove s = Function.update s 0 (s 1) := by
        simp [coordinationImprove, hne]
      rw [himpEq]
      linarith
  have hNotNash0 : ¬ coordinationGame.IsPureNash (fun i : Fin 2 ↦ i) := by
    rw [hNash_iff]
    decide
  obtain ⟨Ω, hΩlt, hNash, _, hStab⟩ :=
    potentialGame_transfinite_convergence.{0, 0} hPot hRule (fun i : Fin 2 ↦ i)
  exact ⟨hExact, hPot, hRule, hNotNash0, Ω, hΩlt, hNash, hStab⟩

section LambekWitness

open CategoryTheory

/-- The polynomial endofunctor `F(X) = PUnit ⊕ X` on `Type 0`. -/
@[expose] def natStepFunctor : Type 0 ⥤ Type 0 where
  obj X := PUnit ⊕ X
  map f := TypeCat.ofHom (Sum.map id f)
  map_id X := by
    ext x
    cases x <;> rfl
  map_comp f g := by
    ext x
    cases x <;> rfl

/-- The canonical initial `natStepFunctor`-algebra carried by `ℕ`. -/
@[expose] def natInitialAlgebra : Endofunctor.Algebra natStepFunctor where
  a := ℕ
  str := TypeCat.ofHom fun
    | Sum.inl PUnit.unit => 0
    | Sum.inr n => n + 1

/-- Unconditional intended-domain witness for `lambekInitialAlgebraIso`: `ℕ` is an initial
`(PUnit ⊕ ·)`-algebra in `Type 0`, yielding the Lambek isomorphism `PUnit ⊕ ℕ ≅ ℕ`. -/
theorem nonvacuity_lambek_nat_initial_algebra :
    ∃ (hInit : Limits.IsInitial natInitialAlgebra),
      (lambekInitialAlgebraIso hInit).hom (Sum.inl PUnit.unit) = (0 : ℕ) ∧
      (∀ n : ℕ, (lambekInitialAlgebraIso hInit).hom (Sum.inr n) = n + 1) := by
  have hInit : Limits.IsInitial natInitialAlgebra :=
    Limits.IsInitial.ofUniqueHom
      (fun B ↦
        { f := TypeCat.ofHom fun n ↦
            Nat.rec (B.str (Sum.inl PUnit.unit)) (fun _ acc ↦ B.str (Sum.inr acc)) n
          h := by
            ext x
            cases x with
            | inl u =>
              cases u
              rfl
            | inr n =>
              rfl })
      (fun B m ↦ by
        apply Endofunctor.Algebra.ext
        ext n
        induction n with
        | zero =>
          have h0 := congrArg (fun g : PUnit ⊕ ℕ ⟶ B.a ↦ g (Sum.inl PUnit.unit)) m.h
          exact h0.symm
        | succ n ih =>
          have hs := congrArg (fun g : PUnit ⊕ ℕ ⟶ B.a ↦ g (Sum.inr n)) m.h
          exact hs.symm.trans (congrArg (fun k ↦ B.str (Sum.inr k)) ih))
  refine ⟨hInit, ?_, ?_⟩
  · rw [lambekInitialAlgebraIso_hom]
    rfl
  · intro n
    rw [lambekInitialAlgebraIso_hom]
    rfl

end LambekWitness

end ConcreteGameAndCategoryWitnesses

end Papers.arxiv_2507_19245
