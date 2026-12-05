module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anders Rantzer, "Minimax Optimal Adaptive Control for Systems on Cones", arXiv:2511.22758,
https://arxiv.org/abs/2511.22758v1. Original paper copyright (c) 2025 Anders Rantzer, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2511.22758/README.md. -/

public import Papers.arxiv_2511_22758.LQProblem
public import PaperLib.Optimization.Minimax.SionMinimax

/-!
# Linear-Quadratic Conic Bellman Duality, Randomization, and Gain-Bound Theorems

This module formalizes Section 5 (`\label{sec:solution}`) of Anders Rantzer, *Minimax Optimal
Adaptive Control for Systems on Cones* (`arXiv:2511.22758`,
`25cdcArxiv.tex`):

1. **Finitely supported action mixtures**: `pmfFinPure`, `pmfFinMix`, and affine expectation
   identities on `{ p : PMF E // p.support.Finite }`.
2. **LQ Bellman value & backup operators (`\label{eqn:BellmanQ}`)**: `lqBellmanVal`,
   `lqBellmanDistVal`, `lqBellmanSingleBackup`, `lqBellmanStep`, `lqBellmanRHS`, and the Sion
   minimax swap theorem `lqBellmanStep_eq_lqBellmanRHS` over finitely supported randomized policies.
3. **Remark 1 (randomization restores convexity)**:
   `remark1_deterministic_nonconvex_vs_randomized_affine`, contrasting deterministic non-convexity
   against affine expectation under `pmfFinMix`.
4. **Theorem 2 sufficiency (`(ii) => (i)`, `\label{thm:LQ}`)**: `lqBellmanDeterministicLaw`,
   `lqBellman_sufficiency_of_dirac_attained`, and `lqBellman_eps_sufficiency_of_dirac`.
5. **Theorem 2 converse (`(i) => (ii)`, `\label{thm:LQ}`)**: `IsLQCostToGoDual`, `lqCostToGoCone`,
   `lqTrajPathZ`, `lqRandTrajBackup`, `lqCostToGoCone_converse` (for arbitrary randomized causal
   laws `μ` on single-model `mod`), and `lqDetCostToGoCone` / `lqBellman_fixedPoint_converse`
   (multi-model deterministic `act`).

## Main declarations

- `pmfFinPure`, `pmfFinMix`, `pmfFinExpect_pmfFinMix`.
- `lqBellmanVal`, `lqBellmanDistVal`, `lqBellmanSingleBackup`, `lqBellmanStep`, `lqBellmanRHS`,
  `lqBellmanStep_eq_lqBellmanRHS`.
- `remark1_deterministic_nonconvex_vs_randomized_affine`.
- `lqBellmanDeterministicLaw`, `lqBellman_sufficiency_of_dirac_attained`,
  `lqBellman_eps_sufficiency_of_dirac`.
- `IsLQCostToGoDual`, `lqCostToGoCone`, `lqTrajPathZ`, `lqRandTrajBackup`,
  `lqCostToGoCone_converse`, `lqDetCostToGoCone`, `lqBellman_fixedPoint_converse`.

## Source correspondence

- `\label{eqn:BellmanQ}` (`lines 285–289`): `lqBellmanVal`, `lqBellmanDistVal`,
  `lqBellmanSingleBackup`, `lqBellmanStep`, `lqBellmanRHS`, `lqBellmanStep_eq_lqBellmanRHS`.
- `\label{thm:LQ}` (`lines 277–301`, `307–309`): `lqBellmanDeterministicLaw`,
  `lqBellman_sufficiency_of_dirac_attained`, `lqBellman_eps_sufficiency_of_dirac`,
  `lqCostToGoCone_converse`, `lqBellman_fixedPoint_converse`.
- Remark 1 (`lines 303–305`): `remark1_deterministic_nonconvex_vs_randomized_affine`.
-/

public section

namespace Papers.arxiv_2511_22758

open Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal

/-! ### Finitely supported action mixtures -/

section ActionMixtures

/-- Point-mass finitely supported `PMF` concentrated at `a`. -/
@[expose] noncomputable def pmfFinPure {α : Type*} (a : α) : { p : PMF α // p.support.Finite } :=
  ⟨PMF.pure a, by rw [PMF.support_pure]; exact Set.finite_singleton a⟩

/-- Definitional formula for `pmfFinPure`. -/
lemma pmfFinPure_def {α : Type*} (a : α) : (pmfFinPure a).1 = PMF.pure a := rfl

/-- Expectation under `pmfFinPure a` evaluates `f a`. -/
@[simp, grind =] theorem pmfFinExpect_pmfFinPure {α F : Type*} [AddCommMonoid F] [Module ℝ F]
    (a : α) (f : α → F) : pmfFinExpect (pmfFinPure a) f = f a :=
  pmfFinExpect_pure a f

/-- Convex combination `a • p + b • q` (`a, b ≥ 0`, `a + b = 1`) of two finitely supported
`PMF`s. -/
noncomputable def pmfFinMix {α : Type*} (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (p q : { r : PMF α // r.support.Finite }) : { r : PMF α // r.support.Finite } :=
  let w : Bool → ℝ≥0∞ := fun c ↦ cond c (ENNReal.ofReal a) (ENNReal.ofReal b)
  have hw : ∑ c : Bool, w c = 1 := by
    simp [w, ← ENNReal.ofReal_add ha hb, hab]
  ⟨(PMF.ofFintype w hw).bind (fun c ↦ cond c p.1 q.1), by
    refine (p.2.union q.2).subset fun x hx ↦ ?_
    rw [PMF.mem_support_bind_iff] at hx
    obtain ⟨c, _, hcx⟩ := hx
    cases c with
    | true => exact Or.inl hcx
    | false => exact Or.inr hcx⟩

/-- `pmfFinExpect` is affine with respect to `pmfFinMix`. -/
theorem pmfFinExpect_pmfFinMix {α F : Type*} [AddCommMonoid F] [Module ℝ F]
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (p q : { r : PMF α // r.support.Finite }) (f : α → F) :
    pmfFinExpect (pmfFinMix a b ha hb hab p q) f =
      a • pmfFinExpect p f + b • pmfFinExpect q f := by
  classical
  let S : Finset α := p.2.toFinset ∪ q.2.toFinset
  have hpS : p.1.support ⊆ (S : Set α) := fun x hx ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ (p.2.mem_toFinset.mpr hx))
  have hqS : q.1.support ⊆ (S : Set α) := fun x hx ↦
    Finset.mem_coe.mpr (Finset.mem_union_right _ (q.2.mem_toFinset.mpr hx))
  have hrS : (pmfFinMix a b ha hb hab p q).1.support ⊆ (S : Set α) := fun x hx ↦ by
    dsimp only [pmfFinMix] at hx
    rw [PMF.mem_support_bind_iff] at hx
    obtain ⟨c, _, hcx⟩ := hx
    cases c with
    | true => exact hpS hcx
    | false => exact hqS hcx
  rw [pmfFinExpect_eq_sum_of_subset _ S hrS, pmfFinExpect_eq_sum_of_subset p S hpS,
    pmfFinExpect_eq_sum_of_subset q S hqS]
  have hterm : ∀ x : α, ((pmfFinMix a b ha hb hab p q).1 x).toReal =
      a * (p.1 x).toReal + b * (q.1 x).toReal := by
    intro x
    change ((PMF.ofFintype _ _).bind (fun c ↦ cond c p.1 q.1) x).toReal = _
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.ofFintype_apply, PMF.ofFintype_apply]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (p.1.apply_ne_top x))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (q.1.apply_ne_top x)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  simp_rw [hterm, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

end ActionMixtures

/-! ### LQ Bellman operators and Sion minimax duality (`\label{eqn:BellmanQ}`) -/

section LQBellmanOperators

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Pointwise LQ Bellman value $\sup_{(S, Q) \in \mathcal{Q}} (\langle S, Z \rangle +
|(x, u)|^2_Q)$. -/
@[expose] noncomputable def lqBellmanVal (Q : Set (LQBellmanPair n m))
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) : ℝ :=
  sSup ((fun p : LQBellmanPair n m ↦
    inner ℝ p.fst Z + inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u))) '' Q)

/-- Definitional formula for `lqBellmanVal`. -/
lemma lqBellmanVal_def (Q : Set (LQBellmanPair n m)) :
    lqBellmanVal Q = fun Z x u ↦ sSup ((fun p : LQBellmanPair n m ↦
      inner ℝ p.fst Z + inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u))) '' Q) :=
  rfl

/-- Evaluation formula for `lqBellmanVal`. -/
@[simp, grind =] lemma lqBellmanVal_apply (Q : Set (LQBellmanPair n m))
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    lqBellmanVal Q Z x u = sSup ((fun p : LQBellmanPair n m ↦
      inner ℝ p.fst Z + inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u))) '' Q) :=
  rfl

/-- Distribution-lifted LQ Bellman value $\sup_{(S, Q) \in \mathcal{Q}} (\langle S, Z \rangle +
\mathbb{E}_{u \sim \nu} |(x, u)|^2_Q)$. -/
@[expose] noncomputable def lqBellmanDistVal (Q : Set (LQBellmanPair n m))
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite }) : ℝ :=
  sSup ((fun p : LQBellmanPair n m ↦ inner ℝ p.fst Z +
    pmfFinExpect ν (fun u ↦ inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)))) '' Q)

/-- Definitional formula for `lqBellmanDistVal`. -/
lemma lqBellmanDistVal_def (Q : Set (LQBellmanPair n m)) :
    lqBellmanDistVal Q = fun Z x ν ↦ sSup ((fun p : LQBellmanPair n m ↦ inner ℝ p.fst Z +
      pmfFinExpect ν (fun u ↦ inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)))) ''
      Q) := rfl

/-- Evaluation formula for `lqBellmanDistVal`. -/
@[simp, grind =] lemma lqBellmanDistVal_apply (Q : Set (LQBellmanPair n m))
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite }) :
    lqBellmanDistVal Q Z x ν = sSup ((fun p : LQBellmanPair n m ↦ inner ℝ p.fst Z +
      pmfFinExpect ν (fun u ↦ inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)))) ''
      Q) := rfl

/-- On Dirac masses `pmfFinPure u`, `lqBellmanDistVal` coincides with `lqBellmanVal`. -/
theorem lqBellmanDistVal_pmfFinPure (Q : Set (LQBellmanPair n m))
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    lqBellmanDistVal Q Z x (pmfFinPure u) = lqBellmanVal Q Z x u := by
  simp only [lqBellmanDistVal_apply, lqBellmanVal_apply, pmfFinExpect_pmfFinPure]

/-- At `(0, 0, 0)`, `lqBellmanVal Q 0 0 0 = 0` for any nonempty set `Q`. -/
theorem lqBellmanVal_zero {Q : Set (LQBellmanPair n m)} (hQ : Q.Nonempty) :
    lqBellmanVal Q 0 0 0 = 0 := by
  rw [lqBellmanVal_apply]
  have himg : (fun p : LQBellmanPair n m ↦
      inner ℝ p.fst (0 : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) +
        inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf
          (sumPairLp (0 : EuclideanSpace ℝ n) (0 : EuclideanSpace ℝ m)))) '' Q = {0} := by
    ext r
    simp only [inner_zero_right, sumPairLp_zero, Matrix.SymmFrobenius.outerSelf_zero,
      add_zero, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨hQ.some, hQ.some_mem, hr.symm⟩⟩
  rw [himg, csSup_singleton]

private lemma bddAbove_lqBellman_image {Q : Set (LQBellmanPair n m)}
    (hQ_comp : IsCompact Q) (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n))
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    BddAbove ((fun p : LQBellmanPair n m ↦ inner ℝ p.fst Z +
      inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u))) '' Q) :=
  (hQ_comp.image_of_continuousOn
    (((WithLp.fstL 2 ℝ _ _).continuous.inner continuous_const).add
      ((WithLp.sndL 2 ℝ _ _).continuous.inner continuous_const)).continuousOn).bddAbove

/-- Boundedness above of the linear image defining `lqBellmanDistVal` over compact `Q`. -/
lemma bddAbove_lqBellmanDist_image {Q : Set (LQBellmanPair n m)}
    (hQ_comp : IsCompact Q) (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n))
    (x : EuclideanSpace ℝ n) (ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite }) :
    BddAbove ((fun p : LQBellmanPair n m ↦ inner ℝ p.fst Z +
      pmfFinExpect ν (fun u ↦ inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)))) ''
      Q) := by
  have heq : (fun p : LQBellmanPair n m ↦ inner ℝ p.fst Z +
      pmfFinExpect ν (fun u ↦ inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)))) =
      fun p ↦ inner ℝ p.fst Z + inner ℝ p.snd
        (pmfFinExpect ν (fun u ↦ Matrix.SymmFrobenius.outerSelf (sumPairLp x u))) := by
    ext p; rw [inner_pmfFinExpect_right]
  rw [heq]
  exact (hQ_comp.image_of_continuousOn
    (((WithLp.fstL 2 ℝ _ _).continuous.inner continuous_const).add
      ((WithLp.sndL 2 ℝ _ _).continuous.inner continuous_const)).continuousOn).bddAbove

/-- Every `p ∈ Q` is bounded above by `lqBellmanVal Q Z x u` when `Q` is compact. -/
lemma inner_le_lqBellmanVal {Q : Set (LQBellmanPair n m)} (hQ_comp : IsCompact Q)
    {p : LQBellmanPair n m} (hp : p ∈ Q) (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n))
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    inner ℝ p.fst Z + inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ≤
      lqBellmanVal Q Z x u :=
  le_csSup (bddAbove_lqBellman_image hQ_comp Z x u) ⟨p, hp, rfl⟩

/-- Characterization of `lqBellmanVal Q Z x u ≤ c` for nonempty compact `Q`. -/
lemma lqBellmanVal_le_iff {Q : Set (LQBellmanPair n m)}
    (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q)
    {Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)} {x : EuclideanSpace ℝ n}
    {u : EuclideanSpace ℝ m} {c : ℝ} :
    lqBellmanVal Q Z x u ≤ c ↔ ∀ p ∈ Q,
      inner ℝ p.fst Z + inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ≤ c := by
  rw [lqBellmanVal_apply]
  refine ⟨fun h p hp ↦ (inner_le_lqBellmanVal hQ_comp hp Z x u).trans h, fun h ↦ ?_⟩
  refine csSup_le (hQ_ne.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact h p hp

/-- Single-multiplier LQ Bellman backup operator in `EReal`. -/
@[expose] noncomputable def lqBellmanSingleBackup (p : LQBellmanPair n m)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) : EReal :=
  ⨆ ζ : EuclideanSpace ℝ n,
    ⨅ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
      ((inner ℝ p.fst Z + inner ℝ p.fst (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
        pmfFinExpect ν (fun v ↦
          inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) : ℝ) : EReal)

/-- Definitional formula for `lqBellmanSingleBackup`. -/
lemma lqBellmanSingleBackup_def (p : LQBellmanPair n m) :
    lqBellmanSingleBackup p = fun Z x u ↦
      ⨆ ζ : EuclideanSpace ℝ n,
        ⨅ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
          ((inner ℝ p.fst Z + inner ℝ p.fst (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
            pmfFinExpect ν (fun v ↦
              inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) : ℝ) : EReal) := rfl

/-- Evaluation formula for `lqBellmanSingleBackup`. -/
@[simp, grind =] lemma lqBellmanSingleBackup_apply (p : LQBellmanPair n m)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    lqBellmanSingleBackup p Z x u =
      ⨆ ζ : EuclideanSpace ℝ n,
        ⨅ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
          ((inner ℝ p.fst Z + inner ℝ p.fst (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
            pmfFinExpect ν (fun v ↦
              inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) : ℝ) : EReal) := rfl

/-- One-step minimax LQ Bellman operator over `lqBellmanDistVal Q` in `EReal`. -/
@[expose] noncomputable def lqBellmanStep (Q : Set (LQBellmanPair n m))
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) : EReal :=
  ⨆ ζ : EuclideanSpace ℝ n,
    ⨅ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
      (lqBellmanDistVal Q (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) ζ ν : EReal)

/-- Definitional formula for `lqBellmanStep`. -/
lemma lqBellmanStep_def (Q : Set (LQBellmanPair n m)) :
    lqBellmanStep Q = fun Z x u ↦
      ⨆ ζ : EuclideanSpace ℝ n,
        ⨅ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
          (lqBellmanDistVal Q (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ))
            ζ ν : EReal) :=
  rfl

/-- Evaluation formula for `lqBellmanStep`. -/
@[simp, grind =] lemma lqBellmanStep_apply (Q : Set (LQBellmanPair n m))
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    lqBellmanStep Q Z x u =
      ⨆ ζ : EuclideanSpace ℝ n,
        ⨅ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
          (lqBellmanDistVal Q (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ))
            ζ ν : EReal) :=
  rfl

/-- Right-hand side of the LQ dual Bellman operator (`\label{eqn:BellmanQ}`) in `EReal`. -/
@[expose] noncomputable def lqBellmanRHS (Q : Set (LQBellmanPair n m))
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) : EReal :=
  ⨆ p ∈ Q, lqBellmanSingleBackup p Z x u

/-- Definitional formula for `lqBellmanRHS`. -/
lemma lqBellmanRHS_def (Q : Set (LQBellmanPair n m)) :
    lqBellmanRHS Q = fun Z x u ↦ ⨆ p ∈ Q, lqBellmanSingleBackup p Z x u := rfl

/-- Evaluation formula for `lqBellmanRHS`. -/
@[simp, grind =] lemma lqBellmanRHS_apply (Q : Set (LQBellmanPair n m))
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    lqBellmanRHS Q Z x u = ⨆ p ∈ Q, lqBellmanSingleBackup p Z x u := rfl

private lemma ereal_coe_sSup_image_lq {α : Type*} {s : Set α} {g : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddAbove (g '' s)) :
    ((sSup (g '' s) : ℝ) : EReal) = ⨆ x ∈ s, (g x : EReal) := by
  apply le_antisymm
  · obtain ⟨x₀, hx₀⟩ := hs
    have hbot : (⨆ x ∈ s, (g x : EReal)) ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup₂_of_le x₀ hx₀ le_rfl)).ne'
    obtain ⟨B, hB⟩ := hbdd
    have htop : (⨆ x ∈ s, (g x : EReal)) ≠ ⊤ :=
      (lt_of_le_of_lt (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (hB ⟨x, hx, rfl⟩))
        (EReal.coe_lt_top B)).ne
    have hM : (((⨆ x ∈ s, (g x : EReal)).toReal : ℝ) : EReal) = ⨆ x ∈ s, (g x : EReal) :=
      EReal.coe_toReal htop hbot
    rw [← hM]
    refine EReal.coe_le_coe_iff.mpr (csSup_le (Set.Nonempty.image g ⟨x₀, hx₀⟩) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le x hx le_rfl).trans_eq hM.symm)
  · refine iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨x, hx, rfl⟩)

/-- **Sion minimax swap for the LQ Bellman operator (`\label{eqn:BellmanQ}`)**: whenever `Q` is
nonempty, compact, and convex in `LQBellmanPair n m`, lifting actions `ν` to finitely supported
`PMF`s convexifies the second-moment image in `SymmFrobenius (n ⊕ m)` so Sion duality swaps
`⨆ p ∈ Q` and `⨅ ν` in `EReal`, yielding `lqBellmanStep = lqBellmanRHS`. -/
theorem lqBellmanStep_eq_lqBellmanRHS {Q : Set (LQBellmanPair n m)}
    (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    lqBellmanStep Q Z x u = lqBellmanRHS Q Z x u := by
  rw [lqBellmanStep_apply, lqBellmanRHS_apply]
  have hswap : (⨆ p ∈ Q, lqBellmanSingleBackup p Z x u) =
      ⨆ ζ : EuclideanSpace ℝ n, ⨆ p ∈ Q,
        ⨅ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
          ((inner ℝ p.fst Z + inner ℝ p.fst (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
            pmfFinExpect ν (fun v ↦
              inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) : ℝ) : EReal) :=
    le_antisymm
      (iSup₂_le fun p hp ↦ iSup_le fun ζ ↦ le_iSup_of_le ζ (le_iSup₂_of_le p hp le_rfl))
      (iSup_le fun ζ ↦ iSup₂_le fun p hp ↦ le_iSup₂_of_le p hp (le_iSup_of_le ζ le_rfl))
  rw [hswap]
  refine iSup_congr fun ζ ↦ ?_
  let wZ : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n) :=
    Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)
  let obs : EuclideanSpace ℝ m → Matrix.SymmFrobenius (n ⊕ m) :=
    fun v ↦ Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v)
  let C : Set (Matrix.SymmFrobenius (n ⊕ m)) :=
    Set.range fun ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite } ↦ pmfFinExpect ν obs
  have hC_conv : Convex ℝ C := by
    rintro _ ⟨ν₁, rfl⟩ _ ⟨ν₂, rfl⟩ a b ha hb hab
    exact ⟨pmfFinMix a b ha hb hab ν₁ ν₂, pmfFinExpect_pmfFinMix a b ha hb hab ν₁ ν₂ obs⟩
  let L : Matrix.SymmFrobenius (n ⊕ m) → LQBellmanPair n m → ℝ :=
    fun M p ↦ inner ℝ p.fst wZ + inner ℝ p.snd M
  have hSion := Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    (L := L) hQ_ne hQ_conv hQ_comp
    (fun p _ ↦ (continuous_const.add (continuous_const.inner continuous_id)).continuousOn)
    (fun p _ ↦ by
      let φ : Matrix.SymmFrobenius (n ⊕ m) →ₗ[ℝ] ℝ :=
        { toFun := fun M ↦ inner ℝ p.snd M
          map_add' := fun _ _ ↦ inner_add_right _ _ _
          map_smul' := fun c _ ↦ inner_smul_right _ _ _ }
      exact (convexOn_const (inner ℝ p.fst wZ) hC_conv).add (φ.convexOn hC_conv))
    (fun M _ ↦ (((WithLp.fstL 2 ℝ _ _).continuous.inner continuous_const).add
      ((WithLp.sndL 2 ℝ _ _).continuous.inner continuous_const)).continuousOn)
    (fun M _ ↦ by
      let ψ : LQBellmanPair n m →ₗ[ℝ] ℝ :=
        { toFun := fun p ↦ inner ℝ p.fst wZ + inner ℝ p.snd M
          map_add' := fun _ _ ↦ by simp only [WithLp.add_fst, WithLp.add_snd, inner_add_left]; ring
          map_smul' := fun c _ ↦ by
            simp only [WithLp.smul_fst, WithLp.smul_snd, inner_smul_left, RCLike.conj_to_real,
              smul_eq_mul, RingHom.id_apply]; ring }
      exact ψ.concaveOn hQ_conv)
  have hlhs : (⨅ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
      (lqBellmanDistVal Q wZ ζ ν : EReal)) = ⨅ M ∈ C, ⨆ p ∈ Q, (L M p : EReal) := by
    have hC_eq : (⨅ M ∈ C, ⨆ p ∈ Q, (L M p : EReal)) =
        ⨅ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
          ⨆ p ∈ Q, (L (pmfFinExpect ν obs) p : EReal) := by
      simp only [C, iInf_range]
    rw [hC_eq]
    refine iInf_congr fun ν ↦ ?_
    rw [lqBellmanDistVal_apply,
      ereal_coe_sSup_image_lq hQ_ne (bddAbove_lqBellmanDist_image hQ_comp wZ ζ ν)]
    refine iSup_congr fun p ↦ iSup_congr fun _ ↦ ?_
    simp only [L, inner_pmfFinExpect_right, obs]
  have hrhs : (⨆ p ∈ Q, ⨅ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
      ((inner ℝ p.fst Z + inner ℝ p.fst (Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) +
        pmfFinExpect ν (fun v ↦
          inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v))) : ℝ) : EReal)) =
      ⨆ p ∈ Q, ⨅ M ∈ C, (L M p : EReal) := by
    refine iSup_congr fun p ↦ iSup_congr fun _ ↦ ?_
    have hC_eq : (⨅ M ∈ C, (L M p : EReal)) =
        ⨅ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
          (L (pmfFinExpect ν obs) p : EReal) := by
      simp only [C, iInf_range]
    rw [hC_eq]
    refine iInf_congr fun ν ↦ ?_
    simp only [L, wZ, inner_add_right, inner_pmfFinExpect_right, obs]
  rw [hlhs, hrhs, ← hSion]

/-- **Weak minimax duality for the LQ Bellman operator**: for any nonempty compact set
`Q : Set (LQBellmanPair n m)`, `lqBellmanRHS Q Z x u ≤ lqBellmanStep Q Z x u`. -/
theorem lqBellmanRHS_le_lqBellmanStep {Q : Set (LQBellmanPair n m)}
    (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    lqBellmanRHS Q Z x u ≤ lqBellmanStep Q Z x u := by
  rw [lqBellmanRHS_apply, lqBellmanStep_apply]
  refine iSup₂_le fun p hp ↦ iSup_le fun ζ ↦ le_iSup_of_le ζ ?_
  refine iInf_mono fun ν ↦ ?_
  rw [lqBellmanDistVal_apply,
    ereal_coe_sSup_image_lq hQ_ne (bddAbove_lqBellmanDist_image hQ_comp _ ζ ν)]
  exact le_iSup₂_of_le p hp (by simp [inner_add_right])

/-- **Affine hull invariance of `lqBellmanVal`**: for any nonempty compact set
`G : Set (LQBellmanPair n m)`, `lqBellmanVal (convexHull ℝ G) Z x u = lqBellmanVal G Z x u`. -/
theorem lqBellmanVal_convexHull_eq {G : Set (LQBellmanPair n m)}
    (hG_ne : G.Nonempty) (hG_comp : IsCompact G)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    lqBellmanVal (convexHull ℝ G) Z x u = lqBellmanVal G Z x u := by
  have hC_ne : (convexHull ℝ G).Nonempty := hG_ne.convexHull
  apply le_antisymm
  · rw [lqBellmanVal_apply]
    refine csSup_le (hC_ne.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    have hsub : p ∈ {q : LQBellmanPair n m |
        inner ℝ q.fst Z + inner ℝ q.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ≤
          lqBellmanVal G Z x u} := by
      refine convexHull_min (fun g hg ↦ inner_le_lqBellmanVal hG_comp hg Z x u) ?_ hp
      intro a ha b hb s t hs ht hst
      simp only [Set.mem_ofPred_eq, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst,
        WithLp.smul_snd, inner_add_left, inner_smul_left, RCLike.conj_to_real] at ha hb ⊢
      have h1 := mul_le_mul_of_nonneg_left ha hs
      have h2 := mul_le_mul_of_nonneg_left hb ht
      calc s * inner ℝ a.fst Z + t * inner ℝ b.fst Z +
            (s * inner ℝ a.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) +
              t * inner ℝ b.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)))
        _ = s * (inner ℝ a.fst Z +
              inner ℝ a.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u))) +
            t * (inner ℝ b.fst Z +
              inner ℝ b.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u))) := by ring
        _ ≤ s * lqBellmanVal G Z x u + t * lqBellmanVal G Z x u := add_le_add h1 h2
        _ = (s + t) * lqBellmanVal G Z x u := by ring
        _ = lqBellmanVal G Z x u := by rw [hst, one_mul]
    exact hsub
  · rw [lqBellmanVal_le_iff hG_ne hG_comp]
    intro g hg
    refine le_csSup ?_ ⟨g, subset_convexHull ℝ G hg, rfl⟩
    refine ⟨lqBellmanVal G Z x u, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hsub : p ∈ {q : LQBellmanPair n m |
        inner ℝ q.fst Z + inner ℝ q.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ≤
          lqBellmanVal G Z x u} := by
      refine convexHull_min (fun g' hg' ↦ inner_le_lqBellmanVal hG_comp hg' Z x u) ?_ hp
      intro a ha b hb s t hs ht hst
      simp only [Set.mem_ofPred_eq, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst,
        WithLp.smul_snd, inner_add_left, inner_smul_left, RCLike.conj_to_real] at ha hb ⊢
      have h1 := mul_le_mul_of_nonneg_left ha hs
      have h2 := mul_le_mul_of_nonneg_left hb ht
      calc s * inner ℝ a.fst Z + t * inner ℝ b.fst Z +
            (s * inner ℝ a.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) +
              t * inner ℝ b.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)))
        _ = s * (inner ℝ a.fst Z +
              inner ℝ a.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u))) +
            t * (inner ℝ b.fst Z +
              inner ℝ b.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u))) := by ring
        _ ≤ s * lqBellmanVal G Z x u + t * lqBellmanVal G Z x u := add_le_add h1 h2
        _ = (s + t) * lqBellmanVal G Z x u := by ring
        _ = lqBellmanVal G Z x u := by rw [hst, one_mul]
    exact hsub

end LQBellmanOperators

/-! ### Remark 1: Non-convexity of deterministic actions vs. affine randomized expectations -/

section RemarkRandomization

/-- **Remark 1 (`lines 303–305`)**: when `Q` is not positive semidefinite (for instance `Q = -I` on
`Fin 1`), the deterministic stage cost `u ↦ |(0, u)|_Q^2 = -u_0^2` violates midpoint convexity
(`-1/2 * 1^2 + -1/2 * (-1)^2 = -1 < 0 = -0^2`), whereas lifting to finitely supported probability
distributions `ν ↦ pmfFinExpect ν (fun u ↦ |(0, u)|_Q^2)` is exact affine under `pmfFinMix`. -/
theorem remark1_deterministic_nonconvex_vs_randomized_affine :
    let Qmat : Matrix.SymmFrobenius (Fin 1 ⊕ Fin 1) :=
      -(Matrix.SymmFrobenius.symmSingle (.inr 0) (.inr 0))
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦
      inner ℝ Qmat (Matrix.SymmFrobenius.outerSelf (sumPairLp (0 : EuclideanSpace ℝ (Fin 1)) u))
    let u₁ : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let u₂ : EuclideanSpace ℝ (Fin 1) := !₂[-1]
    (f ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) > (1 / 2 : ℝ) * f u₁ + (1 / 2 : ℝ) * f u₂) ∧
      (pmfFinExpect
        (pmfFinMix (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
          (pmfFinPure u₁) (pmfFinPure u₂)) f =
        (1 / 2 : ℝ) * f u₁ + (1 / 2 : ℝ) * f u₂) := by
  intro Qmat f u₁ u₂
  have hf_eval : ∀ u : EuclideanSpace ℝ (Fin 1), f u = -(u.ofLp 0) ^ 2 := by
    intro u
    simp only [f, Qmat, inner_neg_left, Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumPairLp_apply_inr, sq]
  have hmid : (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ = 0 := by
    ext i; fin_cases i; simp [u₁, u₂]
  refine ⟨?_, ?_⟩
  · rw [hmid, hf_eval, hf_eval, hf_eval]
    simp [u₁, u₂]
  · rw [pmfFinExpect_pmfFinMix, pmfFinExpect_pmfFinPure, pmfFinExpect_pmfFinPure, smul_eq_mul,
      smul_eq_mul]

end RemarkRandomization

/-! ### Theorem 2 sufficiency (`(ii) => (i)`, `\label{thm:LQ}`) -/

section LQSufficiency

/-- Accumulated transition outer-product matrix $Z_t$ along a state trajectory `x` under causal
feedback action law `act`. -/
@[expose] noncomputable def lqPolicyStateZ {n m : Type*}
    (act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    (x : ℕ → EuclideanSpace ℝ n) : ℕ → Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)
  | 0 => 0
  | t + 1 =>
    lqPolicyStateZ act x t + Matrix.SymmFrobenius.outerSelf
      (sumTripleLp (x t) (act t (fun k ↦ x k)) (x (t + 1)))

private lemma fin_sum_outerSelf_eq_lqPolicyStateZ {n m : Type*}
    (act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    (x : ℕ → EuclideanSpace ℝ n) (t : ℕ) :
    (∑ k : Fin t, Matrix.SymmFrobenius.outerSelf
      (sumTripleLp (x k.castSucc.val)
        (act k.val (fun j ↦ x (Fin.castLE (Nat.succ_le_of_lt k.isLt) j).val))
        (x k.succ.val))) = lqPolicyStateZ act x t := by
  induction t with
  | zero => simp [lqPolicyStateZ]
  | succ s ih =>
    rw [Fin.sum_univ_castSucc, lqPolicyStateZ, ← ih]
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last]
    rfl

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Deterministic action selector $\eta(Z, x) \in \arg\min_{u \in \mathbb{R}^m}
V_{\mathcal{Q}}(Z, x, u)$ selecting a minimizer via `Classical.choose` when attained. -/
noncomputable def lqBellmanDeterministicSelect (Q : Set (LQBellmanPair n m))
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ m :=
  @dite (EuclideanSpace ℝ m)
    (∃ u : EuclideanSpace ℝ m, ∀ u' : EuclideanSpace ℝ m,
      lqBellmanVal Q Z x u ≤ lqBellmanVal Q Z x u')
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Specification of `lqBellmanDeterministicSelect` when the infimum over `u` is attained. -/
theorem lqBellmanDeterministicSelect_spec {Q : Set (LQBellmanPair n m)}
    {Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)} {x : EuclideanSpace ℝ n}
    (h : ∃ u : EuclideanSpace ℝ m, ∀ u' : EuclideanSpace ℝ m,
      lqBellmanVal Q Z x u ≤ lqBellmanVal Q Z x u') :
    ∀ u' : EuclideanSpace ℝ m,
      lqBellmanVal Q Z x (lqBellmanDeterministicSelect Q Z x) ≤ lqBellmanVal Q Z x u' := by
  unfold lqBellmanDeterministicSelect
  rw [dite_eq_left h]
  exact h.choose_spec

/-- Deterministic causal state-feedback law rolled out along a state trajectory
`(x₀, …, x_t)` using the accumulated empirical outer-product matrix `Z_t`. -/
noncomputable def lqBellmanDeterministicAction (Q : Set (LQBellmanPair n m)) :
    ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → EuclideanSpace ℝ m
  | 0, xs => lqBellmanDeterministicSelect Q 0 (xs 0)
  | t + 1, xs =>
    let xsInit : Fin (t + 1) → EuclideanSpace ℝ n := fun i ↦ xs i.castSucc
    let uPrev : EuclideanSpace ℝ m := lqBellmanDeterministicAction Q t xsInit
    let ZPrev : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n) :=
      ∑ k : Fin t, Matrix.SymmFrobenius.outerSelf
        (sumTripleLp (xs k.castSucc.castSucc)
          (lqBellmanDeterministicAction Q k.val (fun j ↦ xs (Fin.castLE (by omega) j)))
          (xs k.castSucc.succ))
    let ZCurr : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n) :=
      ZPrev + Matrix.SymmFrobenius.outerSelf
        (sumTripleLp (xs (Fin.last t).castSucc) uPrev (xs (Fin.last (t + 1))))
    lqBellmanDeterministicSelect Q ZCurr (xs (Fin.last (t + 1)))

private lemma lqBellmanDeterministicAction_eq_select (Q : Set (LQBellmanPair n m))
    (x : ℕ → EuclideanSpace ℝ n) (t : ℕ) :
    lqBellmanDeterministicAction Q t (fun k ↦ x k) =
      lqBellmanDeterministicSelect Q
        (lqPolicyStateZ (lqBellmanDeterministicAction Q) x t) (x t) := by
  cases t with
  | zero => simp [lqBellmanDeterministicAction, lqPolicyStateZ]
  | succ t =>
    have hZ := fin_sum_outerSelf_eq_lqPolicyStateZ (lqBellmanDeterministicAction Q) x t
    simp only [lqBellmanDeterministicAction, lqPolicyStateZ, Fin.val_castSucc, Fin.val_succ,
      Fin.val_last]
    exact congrArg (fun Z₀ ↦ lqBellmanDeterministicSelect Q
      (Z₀ + Matrix.SymmFrobenius.outerSelf
        (sumTripleLp (x t) (lqBellmanDeterministicAction Q t fun k ↦ x k) (x (t + 1))))
      (x (t + 1))) hZ

/-- Causal state-feedback law `LQFinitelySupportedLaw n m` induced by
`lqBellmanDeterministicAction Q` via `pmfFinPure`. -/
noncomputable def lqBellmanDeterministicLaw (Q : Set (LQBellmanPair n m)) :
    LQFinitelySupportedLaw n m :=
  fun t xs ↦ pmfFinPure (lqBellmanDeterministicAction Q t xs)

private noncomputable def lqGenericRollout (mod : LQModel n m)
    (act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    (w : ℕ → EuclideanSpace ℝ n) : ℕ → EuclideanSpace ℝ n
  | 0 => 0
  | t + 1 =>
    let xPrev := lqGenericRollout mod act w t
    let uPrev := act t (fun k ↦ lqGenericRollout mod act w k)
    eucMulVec mod.A xPrev + eucMulVec mod.B uPrev + w t

private lemma lqGenericRollout_zero (mod : LQModel n m)
    (act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    (w : ℕ → EuclideanSpace ℝ n) : lqGenericRollout mod act w 0 = 0 := by
  simp [lqGenericRollout]

private lemma lqGenericRollout_succ (mod : LQModel n m)
    (act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    (w : ℕ → EuclideanSpace ℝ n) (t : ℕ) :
    lqGenericRollout mod act w (t + 1) =
      eucMulVec mod.A (lqGenericRollout mod act w t) +
        eucMulVec mod.B (act t (fun k ↦ lqGenericRollout mod act w k)) + w t := by
  simp [lqGenericRollout]

private lemma lqTrajPMF_generic_eq_pure (mod : LQModel n m)
    (act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    (w : ℕ → EuclideanSpace ℝ n) (t : ℕ) :
    lqTrajPMF mod (fun k xs ↦ pmfFinPure (act k xs)) w t =
      pmfFinPure (fun i : Fin (t + 1) ↦
        (lqGenericRollout mod act w i, act i (fun k ↦ lqGenericRollout mod act w k))) := by
  induction t with
  | zero =>
    apply Subtype.ext
    ext τ
    rw [lqTrajPMF_zero, pmfFinMap_def, pmfFinPure_def, pmfFinPure_def, PMF.map_apply,
      PMF.pure_apply]
    have hfun : (fun _ : Fin 1 ↦ ((0 : EuclideanSpace ℝ n), act 0 (fun _ ↦ 0))) =
        fun i : Fin 1 ↦
          (lqGenericRollout mod act w i, act i (fun k ↦ lqGenericRollout mod act w k)) := by
      ext i : 1
      fin_cases i
      dsimp only [Fin.zero_eta, Fin.val_zero]
      rw [lqGenericRollout_zero]
      refine Prod.ext rfl (congrArg (act 0) (funext fun k ↦ ?_))
      fin_cases k
      exact (lqGenericRollout_zero mod act w).symm
    by_cases hτ : τ = fun i : Fin 1 ↦
        (lqGenericRollout mod act w i, act i (fun k ↦ lqGenericRollout mod act w k))
    · have hτ' : τ = fun _ : Fin 1 ↦ ((0 : EuclideanSpace ℝ n), act 0 (fun _ ↦ 0)) :=
        hτ.trans hfun.symm
      rw [ite_eq_left hτ, tsum_eq_single (act 0 (fun _ ↦ 0))]
      · rw [ite_eq_left hτ', PMF.pure_apply, ite_eq_left rfl]
      · intro b hb
        refine ite_eq_right fun heq ↦ hb ?_
        rw [hτ'] at heq
        exact (congrArg Prod.snd (congrFun heq 0)).symm
    · have hτ' : τ ≠ fun _ : Fin 1 ↦ ((0 : EuclideanSpace ℝ n), act 0 (fun _ ↦ 0)) :=
        fun h ↦ hτ (h.trans hfun)
      rw [ite_eq_right hτ]
      refine (tsum_congr fun a ↦ ?_).trans tsum_zero
      by_cases ha : a = act 0 (fun _ ↦ 0)
      · subst ha; exact ite_eq_right hτ'
      · simp [PMF.pure_apply, ha]
  | succ t ih =>
    apply Subtype.ext
    ext τ
    rw [lqTrajPMF_succ, pmfFinBind_def, ih, pmfFinPure_def, pmfFinPure_def, PMF.pure_bind,
      pmfFinMap_def, pmfFinPure_def, PMF.map_apply, PMF.pure_apply]
    let τ₀ : Fin (t + 1) → EuclideanSpace ℝ n × EuclideanSpace ℝ m := fun i ↦
      (lqGenericRollout mod act w i, act i (fun k ↦ lqGenericRollout mod act w k))
    let ζ₀ : EuclideanSpace ℝ n :=
      eucMulVec mod.A (τ₀ (Fin.last t)).1 + eucMulVec mod.B (τ₀ (Fin.last t)).2 + w t
    let u₀ : EuclideanSpace ℝ m := act (t + 1) (Fin.snoc (fun i ↦ (τ₀ i).1) ζ₀)
    have hsnoc : Fin.snoc τ₀ (ζ₀, u₀) =
        fun i : Fin (t + 2) ↦
          (lqGenericRollout mod act w i, act i (fun k ↦ lqGenericRollout mod act w k)) := by
      ext i : 1
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hhist : Fin.snoc (fun i : Fin (t + 1) ↦ (τ₀ i).1) ζ₀ =
            fun k : Fin (t + 2) ↦ lqGenericRollout mod act w k := by
          ext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
          · simp [ζ₀, τ₀, lqGenericRollout_succ]
          · simp [τ₀]
        simp only [Fin.snoc_last, Fin.val_last]
        exact Prod.ext (lqGenericRollout_succ mod act w t).symm (congrArg (act (t + 1)) hhist)
      · simp [Fin.snoc_castSucc, τ₀]
    by_cases hτ : τ = fun i : Fin (t + 2) ↦
        (lqGenericRollout mod act w i, act i (fun k ↦ lqGenericRollout mod act w k))
    · have hτ' : τ = Fin.snoc τ₀ (ζ₀, u₀) := hτ.trans hsnoc.symm
      rw [ite_eq_left hτ, tsum_eq_single u₀]
      · rw [ite_eq_left hτ', PMF.pure_apply, ite_eq_left rfl]
      · intro b hb
        refine ite_eq_right fun heq ↦ hb ?_
        rw [hτ'] at heq
        have hlast := congrArg Prod.snd (congrFun heq (Fin.last (t + 1)))
        simpa [Fin.snoc_last] using hlast.symm
    · have hτ' : τ ≠ Fin.snoc τ₀ (ζ₀, u₀) := fun h ↦ hτ (h.trans hsnoc)
      rw [ite_eq_right hτ]
      refine (tsum_congr fun b ↦ ?_).trans tsum_zero
      by_cases hb : b = u₀
      · subst hb; exact ite_eq_right hτ'
      · rw [PMF.pure_apply, ite_eq_right hb, ite_self]

/-- **Theorem 2 sufficiency for Dirac-attained Bellman policies (`(ii) => (i)`, `\label{thm:LQ}`)**:
if `Q` is nonempty, compact, and convex, contains `(lqCostMatrix mod γ, 0)` for all `mod ∈ Mset`,
satisfies `lqBellmanRHS Q Z x u ≤ (lqBellmanVal Q Z x u : EReal)`, and has attained `argmin_u`
and Dirac-attained step infima, then `lqBellmanDeterministicLaw Q` satisfies `lqGainBound` for
all `mod ∈ Mset`, all disturbances `w`, and all horizons `T`. -/
theorem lqBellman_sufficiency_of_dirac_attained {Mset : Set (LQModel n m)} {γ : ℝ}
    {Q : Set (LQBellmanPair n m)}
    (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hM_sub : ∀ mod ∈ Mset, lqModelBellmanPair mod γ ∈ Q)
    (hBellman : ∀ Z x u, lqBellmanRHS Q Z x u ≤ (lqBellmanVal Q Z x u : EReal))
    (hAttU : ∀ Z x, ∃ u : EuclideanSpace ℝ m, ∀ u' : EuclideanSpace ℝ m,
      lqBellmanVal Q Z x u ≤ lqBellmanVal Q Z x u')
    (hAttDirac : ∀ Z x u ζ, ∃ u' : EuclideanSpace ℝ m,
      (lqBellmanVal Q (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) ζ u' : EReal) ≤
        ⨅ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
          (lqBellmanDistVal Q (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ))
            ζ ν : EReal)) :
    ∀ mod ∈ Mset, ∀ (w : ℕ → EuclideanSpace ℝ n) (T : ℕ),
      lqGainBound mod (lqBellmanDeterministicLaw Q) w γ T := by
  intro mod hmod w T
  let x : ℕ → EuclideanSpace ℝ n := lqGenericRollout mod (lqBellmanDeterministicAction Q) w
  let u : ℕ → EuclideanSpace ℝ m :=
    fun t ↦ lqBellmanDeterministicAction Q t (fun k ↦ x k)
  let Z : ℕ → Matrix.SymmFrobenius ((n ⊕ m) ⊕ n) :=
    lqPolicyStateZ (lqBellmanDeterministicAction Q) x
  have hval_nonpos : ∀ t : ℕ, lqBellmanVal Q (Z t) (x t) (u t) ≤ 0 := by
    intro t
    induction t with
    | zero =>
      have hx0 : x 0 = 0 := lqGenericRollout_zero _ _ _
      have hZ0 : Z 0 = 0 := rfl
      have hsel := lqBellmanDeterministicSelect_spec (hAttU (Z 0) (x 0)) 0
      have hu0 : u 0 = lqBellmanDeterministicSelect Q (Z 0) (x 0) :=
        lqBellmanDeterministicAction_eq_select Q x 0
      rw [hu0]
      exact hsel.trans_eq (by rw [hZ0, hx0, lqBellmanVal_zero hQ_ne])
    | succ t ih =>
      have hBell := hBellman (Z t) (x t) (u t)
      rw [← lqBellmanStep_eq_lqBellmanRHS hQ_ne hQ_comp hQ_conv, lqBellmanStep_apply] at hBell
      obtain ⟨u', hu'⟩ := hAttDirac (Z t) (x t) (u t) (x (t + 1))
      have hsel := lqBellmanDeterministicSelect_spec (hAttU (Z (t + 1)) (x (t + 1))) u'
      have hu_succ : u (t + 1) = lqBellmanDeterministicSelect Q (Z (t + 1)) (x (t + 1)) :=
        lqBellmanDeterministicAction_eq_select Q x (t + 1)
      have hZ_succ : Z (t + 1) =
          Z t + Matrix.SymmFrobenius.outerSelf (sumTripleLp (x t) (u t) (x (t + 1))) := rfl
      rw [hu_succ]
      refine hsel.trans (EReal.coe_le_coe_iff.mp ?_)
      rw [hZ_succ]
      exact hu'.trans ((le_iSup_of_le (x (t + 1)) le_rfl).trans (hBell.trans
        (EReal.coe_le_coe_iff.mpr ih)))
  have hZ_eq : lqHistoryZ mod (lqBellmanDeterministicLaw Q) w T = Z T := by
    induction T with
    | zero => simp [Z, lqPolicyStateZ]
    | succ t ih =>
      have hlaw : lqBellmanDeterministicLaw Q =
          fun k xs ↦ pmfFinPure (lqBellmanDeterministicAction Q k xs) := rfl
      rw [lqHistoryZ_succ, ih, lqStepMoment_def, hlaw, lqTrajPMF_generic_eq_pure,
        pmfFinExpect_pmfFinPure]
      simp only [Fin.val_last]
      rfl
  rw [lqGainBound_iff_inner_lqCostMatrix_nonpos, hZ_eq]
  have hpair := inner_le_lqBellmanVal hQ_comp (hM_sub mod hmod) (Z T) (x T) (u T)
  simp only [fst_lqModelBellmanPair, snd_lqModelBellmanPair, inner_zero_left, add_zero] at hpair
  exact hpair.trans (hval_nonpos T)

/-- Geometric slack budget `∑_{k < t} ε / 2^(k + 2)` used in `ε`-suboptimal rollouts. -/
@[expose] noncomputable def lqEpsBudget (ε : ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range t, ε / 2 ^ (k + 2)

/-- Definitional formula for `lqEpsBudget`. -/
lemma lqEpsBudget_def (ε : ℝ) (t : ℕ) :
    lqEpsBudget ε t = ∑ k ∈ Finset.range t, ε / 2 ^ (k + 2) := rfl

/-- For `ε > 0`, `lqEpsBudget ε t ≤ ε` for every horizon `t : ℕ`. -/
lemma lqEpsBudget_le {ε : ℝ} (hε : 0 < ε) (t : ℕ) : lqEpsBudget ε t ≤ ε := by
  have hsum : ∀ k : ℕ, (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 2)) =
      1 / 2 - (1 / 2 : ℝ) ^ (k + 1) := by
    intro k; induction k with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have heq : lqEpsBudget ε t = ε * ∑ k ∈ Finset.range t, (1 / 2 : ℝ) ^ (k + 2) := by
    rw [lqEpsBudget, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_eq_mul_inv, one_div, inv_pow]
  rw [heq, hsum t]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (t + 1)]

private noncomputable def lqEpsActionSelect (Q : Set (LQBellmanPair n m)) (ε : ℝ) (t : ℕ)
    (Z : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n)) (x : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ m :=
  @dite (EuclideanSpace ℝ m)
    (∃ u : EuclideanSpace ℝ m, lqBellmanVal Q Z x u ≤ lqEpsBudget ε (t + 1))
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

private noncomputable def lqEpsActionRollout (Q : Set (LQBellmanPair n m)) (ε : ℝ) :
    ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → EuclideanSpace ℝ m
  | 0, xs => lqEpsActionSelect Q ε 0 0 (xs 0)
  | t + 1, xs =>
    let xsInit : Fin (t + 1) → EuclideanSpace ℝ n := fun i ↦ xs i.castSucc
    let uPrev : EuclideanSpace ℝ m := lqEpsActionRollout Q ε t xsInit
    let ZPrev : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n) :=
      ∑ k : Fin t, Matrix.SymmFrobenius.outerSelf
        (sumTripleLp (xs k.castSucc.castSucc)
          (lqEpsActionRollout Q ε k.val (fun j ↦ xs (Fin.castLE (by omega) j)))
          (xs k.castSucc.succ))
    let ZCurr : Matrix.SymmFrobenius ((n ⊕ m) ⊕ n) :=
      ZPrev + Matrix.SymmFrobenius.outerSelf
        (sumTripleLp (xs (Fin.last t).castSucc) uPrev (xs (Fin.last (t + 1))))
    lqEpsActionSelect Q ε (t + 1) ZCurr (xs (Fin.last (t + 1)))

private lemma lqEpsActionRollout_eq_select (Q : Set (LQBellmanPair n m)) (ε : ℝ)
    (x : ℕ → EuclideanSpace ℝ n) (t : ℕ) :
    lqEpsActionRollout Q ε t (fun k ↦ x k) =
      lqEpsActionSelect Q ε t (lqPolicyStateZ (lqEpsActionRollout Q ε) x t) (x t) := by
  cases t with
  | zero => simp [lqEpsActionRollout, lqPolicyStateZ]
  | succ t =>
    have hZ := fin_sum_outerSelf_eq_lqPolicyStateZ (lqEpsActionRollout Q ε) x t
    simp only [lqEpsActionRollout, lqPolicyStateZ, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
    exact congrArg (fun Z₀ ↦ lqEpsActionSelect Q ε (t + 1)
      (Z₀ + Matrix.SymmFrobenius.outerSelf
        (sumTripleLp (x t) (lqEpsActionRollout Q ε t fun k ↦ x k) (x (t + 1))))
      (x (t + 1))) hZ

/-- **Theorem 2 `ε`-sufficiency without attainment (`(ii) => (i)`, `\label{thm:LQ}`)**: for any
nonempty compact convex `Q` containing `(lqCostMatrix mod γ, 0)` for all `mod ∈ Mset`, satisfying
`lqBellmanRHS Q Z x u ≤ (lqBellmanVal Q Z x u : EReal)`, and whose step infima are matched by
Dirac actions, for every `ε > 0` there exists a causal law `μ : LQFinitelySupportedLaw n m`
achieving `lqAccumCost mod μ w T ≤ γ^2 * ∑ t ∈ Finset.range T, ‖w t‖^2 + ε` for all `mod ∈ Mset`,
all `w`, and all `T`. -/
theorem lqBellman_eps_sufficiency_of_dirac {Mset : Set (LQModel n m)} {γ : ℝ}
    {Q : Set (LQBellmanPair n m)}
    (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hM_sub : ∀ mod ∈ Mset, lqModelBellmanPair mod γ ∈ Q)
    (hBellman : ∀ Z x u, lqBellmanRHS Q Z x u ≤ (lqBellmanVal Q Z x u : EReal))
    (hDiracStep : ∀ Z x u ζ,
      (⨅ u' : EuclideanSpace ℝ m,
        (lqBellmanVal Q (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) ζ u' : EReal)) ≤
      ⨅ ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
        (lqBellmanDistVal Q (Z + Matrix.SymmFrobenius.outerSelf (sumTripleLp x u ζ)) ζ ν : EReal))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : LQFinitelySupportedLaw n m, ∀ mod ∈ Mset, ∀ (w : ℕ → EuclideanSpace ℝ n) (T : ℕ),
      lqAccumCost mod μ w T ≤ γ ^ 2 * (∑ t ∈ Finset.range T, ‖w t‖ ^ 2) + ε := by
  let μ : LQFinitelySupportedLaw n m := fun t xs ↦ pmfFinPure (lqEpsActionRollout Q ε t xs)
  refine ⟨μ, fun mod hmod w T ↦ ?_⟩
  let x : ℕ → EuclideanSpace ℝ n := lqGenericRollout mod (lqEpsActionRollout Q ε) w
  let u : ℕ → EuclideanSpace ℝ m := fun t ↦ lqEpsActionRollout Q ε t (fun k ↦ x k)
  let Z : ℕ → Matrix.SymmFrobenius ((n ⊕ m) ⊕ n) :=
    lqPolicyStateZ (lqEpsActionRollout Q ε) x
  have hval_budget : ∀ t : ℕ, lqBellmanVal Q (Z t) (x t) (u t) ≤ lqEpsBudget ε (t + 1) := by
    intro t
    induction t with
    | zero =>
      have hx0 : x 0 = 0 := lqGenericRollout_zero _ _ _
      have hZ0 : Z 0 = 0 := rfl
      have h0 : ∃ u₀ : EuclideanSpace ℝ m,
          lqBellmanVal Q (Z 0) (x 0) u₀ ≤ lqEpsBudget ε 1 := by
        refine ⟨0, ?_⟩
        rw [hZ0, hx0, lqBellmanVal_zero hQ_ne, lqEpsBudget]
        simp only [Finset.sum_range_one]; positivity
      have hu0 : u 0 = lqEpsActionSelect Q ε 0 (Z 0) (x 0) :=
        lqEpsActionRollout_eq_select Q ε x 0
      rw [hu0, lqEpsActionSelect, dite_eq_left h0]
      exact h0.choose_spec
    | succ t ih =>
      have hBell := hBellman (Z t) (x t) (u t)
      rw [← lqBellmanStep_eq_lqBellmanRHS hQ_ne hQ_comp hQ_conv, lqBellmanStep_apply] at hBell
      have hZ_succ : Z (t + 1) =
          Z t + Matrix.SymmFrobenius.outerSelf (sumTripleLp (x t) (u t) (x (t + 1))) := rfl
      have hbud : lqEpsBudget ε (t + 2) = lqEpsBudget ε (t + 1) + ε / 2 ^ (t + 3) := by
        rw [lqEpsBudget, Finset.sum_range_succ, ← lqEpsBudget]
      have hlt : (⨅ u' : EuclideanSpace ℝ m,
          (lqBellmanVal Q (Z (t + 1)) (x (t + 1)) u' : EReal)) <
          (lqEpsBudget ε (t + 2) : EReal) := by
        have hstep_le : (⨅ u' : EuclideanSpace ℝ m,
            (lqBellmanVal Q (Z (t + 1)) (x (t + 1)) u' : EReal)) ≤
            (lqEpsBudget ε (t + 1) : EReal) := by
          rw [hZ_succ]
          exact (hDiracStep (Z t) (x t) (u t) (x (t + 1))).trans
            (((le_iSup_of_le (x (t + 1)) le_rfl).trans hBell).trans
              (EReal.coe_le_coe_iff.mpr ih))
        refine hstep_le.trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
        rw [hbud]; linarith [div_pos hε (by positivity : (0 : ℝ) < 2 ^ (t + 3))]
      rw [iInf_lt_iff] at hlt
      obtain ⟨u', hu'⟩ := hlt
      have hex_u : ∃ u' : EuclideanSpace ℝ m,
          lqBellmanVal Q (Z (t + 1)) (x (t + 1)) u' ≤ lqEpsBudget ε (t + 2) :=
        ⟨u', (EReal.coe_lt_coe_iff.mp hu').le⟩
      have hu_succ : u (t + 1) = lqEpsActionSelect Q ε (t + 1) (Z (t + 1)) (x (t + 1)) :=
        lqEpsActionRollout_eq_select Q ε x (t + 1)
      rw [hu_succ, lqEpsActionSelect, dite_eq_left hex_u]
      exact hex_u.choose_spec
  have hZ_eq : lqHistoryZ mod μ w T = Z T := by
    induction T with
    | zero => simp [Z, lqPolicyStateZ]
    | succ t ih =>
      rw [lqHistoryZ_succ, ih, lqStepMoment_def, lqTrajPMF_generic_eq_pure,
        pmfFinExpect_pmfFinPure]
      simp only [Fin.val_last]
      rfl
  rw [← sub_le_iff_le_add', lqAccumCost_sub_gain_eq_inner_lqCostMatrix, hZ_eq]
  have hpair := inner_le_lqBellmanVal hQ_comp (hM_sub mod hmod) (Z T) (x T) (u T)
  simp only [fst_lqModelBellmanPair, snd_lqModelBellmanPair, inner_zero_left, add_zero] at hpair
  exact (hpair.trans (hval_budget T)).trans (lqEpsBudget_le hε (T + 1))

end LQSufficiency

/-! ### Theorem 2 converse (`(i) => (ii)`, `\label{thm:LQ}`) -/

section LQConverse

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Cost-to-go dual invariant predicate under a causal policy `μ : LQFinitelySupportedLaw n m`
for a model `mod : LQModel n m`: along every disturbance `w` and every time `t`,
`⟪S, Z_t⟫ + ⟪Q, 𝔼[(x_t, u_t)(x_t, u_t)^⊤]⟫ ≤ 0`. -/
def IsLQCostToGoDual (mod : LQModel n m)
    (μ : LQFinitelySupportedLaw n m) (p : LQBellmanPair n m) : Prop :=
  ∀ (w : ℕ → EuclideanSpace ℝ n) (t : ℕ),
    inner ℝ p.fst (lqHistoryZ mod μ w t) + inner ℝ p.snd (lqJointMoment mod μ w t) ≤ 0

/-- Characterization of `IsLQCostToGoDual`. -/
@[simp, grind =] lemma isLQCostToGoDual_iff {mod : LQModel n m}
    {μ : LQFinitelySupportedLaw n m} {p : LQBellmanPair n m} :
    IsLQCostToGoDual mod μ p ↔ ∀ (w : ℕ → EuclideanSpace ℝ n) (t : ℕ),
      inner ℝ p.fst (lqHistoryZ mod μ w t) + inner ℝ p.snd (lqJointMoment mod μ w t) ≤ 0 :=
  .rfl

/-- Maximal proper cone of LQ cost-to-go dual multipliers `p : LQBellmanPair n m` for `mod`. -/
def lqCostToGoCone (mod : LQModel n m)
    (μ : LQFinitelySupportedLaw n m) : ProperCone ℝ (LQBellmanPair n m) where
  carrier := {p | IsLQCostToGoDual mod μ p}
  add_mem' {a b} ha hb w t := by
    simp only [WithLp.add_fst, WithLp.add_snd, inner_add_left]
    linarith [ha w t, hb w t]
  zero_mem' _ _ := by simp
  smul_mem' c {a} ha w t := by
    have h1 : (c : ℝ) * (inner ℝ a.fst (lqHistoryZ mod μ w t) +
        inner ℝ a.snd (lqJointMoment mod μ w t)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos c.2 (ha w t)
    have h2 : inner ℝ ((c : ℝ) • a.fst) (lqHistoryZ mod μ w t) +
        inner ℝ ((c : ℝ) • a.snd) (lqJointMoment mod μ w t) =
        (c : ℝ) * (inner ℝ a.fst (lqHistoryZ mod μ w t) +
          inner ℝ a.snd (lqJointMoment mod μ w t)) := by
      rw [real_inner_smul_left, real_inner_smul_left]; ring
    exact h2.trans_le h1
  isClosed' := by
    have hset : {p : LQBellmanPair n m | IsLQCostToGoDual mod μ p} =
        ⋂ w : ℕ → EuclideanSpace ℝ n, ⋂ t : ℕ,
          {p : LQBellmanPair n m | inner ℝ p.fst (lqHistoryZ mod μ w t) +
            inner ℝ p.snd (lqJointMoment mod μ w t) ≤ 0} := by
      ext p; simp only [Set.mem_iInter, Set.mem_ofPred_eq, isLQCostToGoDual_iff]
    rw [hset]
    refine isClosed_iInter fun w ↦ isClosed_iInter fun t ↦ ?_
    have hcont : Continuous fun p : LQBellmanPair n m ↦
        inner ℝ p.fst (lqHistoryZ mod μ w t) + inner ℝ p.snd (lqJointMoment mod μ w t) :=
      ((WithLp.fstL 2 ℝ _ _).continuous.inner continuous_const).add
        ((WithLp.sndL 2 ℝ _ _).continuous.inner continuous_const)
    exact isClosed_le hcont continuous_const

/-- Membership in `lqCostToGoCone` means `IsLQCostToGoDual`. -/
@[simp, grind =] lemma mem_lqCostToGoCone_iff {mod : LQModel n m}
    {μ : LQFinitelySupportedLaw n m} {p : LQBellmanPair n m} :
    p ∈ lqCostToGoCone mod μ ↔ IsLQCostToGoDual mod μ p := .rfl

/-- If `μ` satisfies `lqGainBound mod μ w γ T` for all `w` and `T`, then
`lqModelBellmanPair mod γ ∈ lqCostToGoCone mod μ`. -/
theorem lqModelBellmanPair_mem_lqCostToGoCone {mod : LQModel n m} {γ : ℝ}
    {μ : LQFinitelySupportedLaw n m}
    (hμ : ∀ (w : ℕ → EuclideanSpace ℝ n) (T : ℕ), lqGainBound mod μ w γ T) :
    lqModelBellmanPair mod γ ∈ lqCostToGoCone mod μ := by
  intro w t
  simp only [fst_lqModelBellmanPair, snd_lqModelBellmanPair, inner_zero_left, add_zero]
  exact (lqGainBound_iff_inner_lqCostMatrix_nonpos mod μ w γ t).mp (hμ w t)

omit [Fintype n] [Fintype m] in
/-- Pathwise accumulated step outer-product matrix along a trajectory prefix `τ` of length `t`. -/
@[expose] noncomputable def lqTrajPathZ (t : ℕ)
    (τ : Fin (t + 1) → EuclideanSpace ℝ n × EuclideanSpace ℝ m) :
    Matrix.SymmFrobenius ((n ⊕ m) ⊕ n) :=
  ∑ k : Fin t, Matrix.SymmFrobenius.outerSelf
    (sumTripleLp (τ k.castSucc).1 (τ k.castSucc).2 (τ k.succ).1)

/-- Expresses `lqHistoryZ mod μ w t` as the `pmfFinExpect` of `lqTrajPathZ t`. -/
theorem lqHistoryZ_eq_pmfFinExpect_lqTrajPathZ (mod : LQModel n m)
    (μ : LQFinitelySupportedLaw n m) (w : ℕ → EuclideanSpace ℝ n) (t : ℕ) :
    lqHistoryZ mod μ w t = pmfFinExpect (lqTrajPMF mod μ w t) (lqTrajPathZ t) := by
  induction t with
  | zero => simp [lqTrajPathZ, pmfFinExpect_def]
  | succ s ih =>
    rw [lqHistoryZ_succ, ih, lqStepMoment_def]
    have hcast := pmfFinExpect_lqTrajPMF_castLE mod μ w (Nat.le_succ s) (lqTrajPathZ s)
    rw [← hcast, ← pmfFinExpect_add]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    dsimp only
    congr 1
    simp only [lqTrajPathZ, Fin.sum_univ_castSucc, Fin.castLE_succ]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
    · have h1 : Fin.castLE (Nat.le_succ (s + 1)) k.castSucc = k.castSucc.castSucc := Fin.ext rfl
      have h2 : (Fin.castLE (Nat.le_succ s) k).succ = k.castSucc.succ := Fin.ext rfl
      rw [h1, h2]
    · have h3 : Fin.last (s + 1) = (Fin.last s).succ := Fin.ext rfl
      rw [h3]

private lemma lqTrajPMF_congr_w (mod : LQModel n m) (μ : LQFinitelySupportedLaw n m)
    {w₁ w₂ : ℕ → EuclideanSpace ℝ n} {t : ℕ} (hw : ∀ k < t, w₁ k = w₂ k) :
    lqTrajPMF mod μ w₁ t = lqTrajPMF mod μ w₂ t := by
  induction t with
  | zero => rfl
  | succ s ih =>
    have hs : lqTrajPMF mod μ w₁ s = lqTrajPMF mod μ w₂ s :=
      ih fun k hk ↦ hw k (Nat.lt_succ_of_lt hk)
    have hws : w₁ s = w₂ s := hw s (Nat.lt_succ_self s)
    simp only [lqTrajPMF_succ, hs, hws]

/-- Closed-loop trajectory-distribution LQ Bellman backup in `EReal` for model `mod`,
multiplier `p : LQBellmanPair n m`, and finitely supported prefix distribution `D`. -/
@[expose] noncomputable def lqRandTrajBackup (mod : LQModel n m) (p : LQBellmanPair n m) {t : ℕ}
    (D : { r : PMF (Fin (t + 1) → EuclideanSpace ℝ n × EuclideanSpace ℝ m) //
      r.support.Finite }) : EReal :=
  ⨆ wNext : EuclideanSpace ℝ n,
    ⨅ κ : (Fin (t + 2) → EuclideanSpace ℝ n) →
        { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
      ((pmfFinExpect D (fun τ ↦
        let ζ := eucMulVec mod.A (τ (Fin.last t)).1 +
          eucMulVec mod.B (τ (Fin.last t)).2 + wNext
        let xHist : Fin (t + 2) → EuclideanSpace ℝ n := Fin.snoc (fun i ↦ (τ i).1) ζ
        inner ℝ p.fst (lqTrajPathZ t τ + Matrix.SymmFrobenius.outerSelf
          (sumTripleLp (τ (Fin.last t)).1 (τ (Fin.last t)).2 ζ)) +
        pmfFinExpect (κ xHist) (fun v ↦
          inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v)))) : ℝ) : EReal)

/-- Definitional evaluation formula for `lqRandTrajBackup`. -/
@[simp, grind =] lemma lqRandTrajBackup_apply (mod : LQModel n m) (p : LQBellmanPair n m)
    {t : ℕ} (D : { r : PMF (Fin (t + 1) → EuclideanSpace ℝ n × EuclideanSpace ℝ m) //
      r.support.Finite }) :
    lqRandTrajBackup mod p D = ⨆ wNext : EuclideanSpace ℝ n,
      ⨅ κ : (Fin (t + 2) → EuclideanSpace ℝ n) →
          { r : PMF (EuclideanSpace ℝ m) // r.support.Finite },
        ((pmfFinExpect D (fun τ ↦
          let ζ := eucMulVec mod.A (τ (Fin.last t)).1 +
            eucMulVec mod.B (τ (Fin.last t)).2 + wNext
          let xHist : Fin (t + 2) → EuclideanSpace ℝ n := Fin.snoc (fun i ↦ (τ i).1) ζ
          inner ℝ p.fst (lqTrajPathZ t τ + Matrix.SymmFrobenius.outerSelf
            (sumTripleLp (τ (Fin.last t)).1 (τ (Fin.last t)).2 ζ)) +
          pmfFinExpect (κ xHist) (fun v ↦
            inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v)))) : ℝ) : EReal) := rfl

/-- At `p = 0`, `lqRandTrajBackup mod 0 D = 0`. -/
lemma lqRandTrajBackup_zero (mod : LQModel n m) {t : ℕ}
    (D : { r : PMF (Fin (t + 1) → EuclideanSpace ℝ n × EuclideanSpace ℝ m) //
      r.support.Finite }) :
    lqRandTrajBackup mod 0 D = 0 := by
  have : Nonempty ((Fin (t + 2) → EuclideanSpace ℝ n) →
      { r : PMF (EuclideanSpace ℝ m) // r.support.Finite }) := ⟨fun _ ↦ pmfFinPure 0⟩
  simp [lqRandTrajBackup_apply, pmfFinExpect_def]

/-- Along any closed-loop trajectory distribution `lqTrajPMF mod μ w t`, every dual multiplier
`p ∈ lqCostToGoCone mod μ` satisfies `lqRandTrajBackup mod p (lqTrajPMF mod μ w t) ≤ 0`. -/
theorem lqRandTrajBackup_lqTrajPMF_nonpos {mod : LQModel n m}
    {μ : LQFinitelySupportedLaw n m} {p : LQBellmanPair n m}
    (hp : p ∈ lqCostToGoCone mod μ) (w : ℕ → EuclideanSpace ℝ n) (t : ℕ) :
    lqRandTrajBackup mod p (lqTrajPMF mod μ w t) ≤ 0 := by
  classical
  rw [lqRandTrajBackup_apply]
  refine iSup_le fun wNext ↦ ?_
  let w' : ℕ → EuclideanSpace ℝ n := fun k ↦ if k = t then wNext else w k
  have hw' : lqTrajPMF mod μ w' t = lqTrajPMF mod μ w t :=
    lqTrajPMF_congr_w mod μ fun k hk ↦ by simp [w', hk.ne]
  refine iInf_le_of_le (μ (t + 1)) (EReal.coe_le_coe_iff.mpr ?_)
  have hnext_eq : inner ℝ p.fst (lqHistoryZ mod μ w' (t + 1)) +
      inner ℝ p.snd (lqJointMoment mod μ w' (t + 1)) =
      pmfFinExpect (lqTrajPMF mod μ w t) (fun τ ↦
        let ζ := eucMulVec mod.A (τ (Fin.last t)).1 +
          eucMulVec mod.B (τ (Fin.last t)).2 + wNext
        let xHist : Fin (t + 2) → EuclideanSpace ℝ n := Fin.snoc (fun i ↦ (τ i).1) ζ
        inner ℝ p.fst (lqTrajPathZ t τ + Matrix.SymmFrobenius.outerSelf
          (sumTripleLp (τ (Fin.last t)).1 (τ (Fin.last t)).2 ζ)) +
        pmfFinExpect (μ (t + 1) xHist) (fun v ↦
          inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp ζ v)))) := by
    rw [lqHistoryZ_succ, lqHistoryZ_eq_pmfFinExpect_lqTrajPathZ, inner_add_right,
      inner_pmfFinExpect_right, lqStepMoment_def, lqJointMoment_def, inner_pmfFinExpect_right,
      inner_pmfFinExpect_right, lqTrajPMF_succ, pmfFinExpect_bind, pmfFinExpect_bind, hw']
    simp only [pmfFinExpect_def, ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    congr 1
    have hwt : w' t = wNext := by simp [w']
    rw [hwt]
    have hmap1 := pmfFinExpect_map
      (fun uNext ↦ Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ
        (eucMulVec mod.A (τ (Fin.last t)).1 + eucMulVec mod.B (τ (Fin.last t)).2 + wNext, uNext))
      (μ (t + 1) (Fin.snoc (fun i ↦ (τ i).1)
        (eucMulVec mod.A (τ (Fin.last t)).1 + eucMulVec mod.B (τ (Fin.last t)).2 + wNext)))
      (fun τ' ↦ inner ℝ p.fst (Matrix.SymmFrobenius.outerSelf
        (sumTripleLp (τ' (Fin.last t).castSucc).1 (τ' (Fin.last t).castSucc).2
          (τ' (Fin.last (t + 1))).1)))
    have hmap2 := pmfFinExpect_map
      (fun uNext ↦ Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ n × EuclideanSpace ℝ m) τ
        (eucMulVec mod.A (τ (Fin.last t)).1 + eucMulVec mod.B (τ (Fin.last t)).2 + wNext, uNext))
      (μ (t + 1) (Fin.snoc (fun i ↦ (τ i).1)
        (eucMulVec mod.A (τ (Fin.last t)).1 + eucMulVec mod.B (τ (Fin.last t)).2 + wNext)))
      (fun τ' ↦ inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf
        (sumPairLp (τ' (Fin.last (t + 1))).1 (τ' (Fin.last (t + 1))).2)))
    rw [pmfFinExpect_def, pmfFinExpect_def] at hmap1 hmap2
    rw [hmap1, hmap2]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, inner_add_right]
    rw [← Finset.sum_smul, sum_toReal_pmfFin, one_smul]
  rw [← hnext_eq]
  exact (mem_lqCostToGoCone_iff.mp hp) w' (t + 1)

/-- **Theorem 2 randomized converse (`(i) => (ii)`, `\label{thm:LQ}`)**: for any randomized causal
control law `μ : LQFinitelySupportedLaw n m` satisfying `lqGainBound mod μ w γ T` for all `w` and
`T`, the maximal cost-to-go dual cone `K := lqCostToGoCone mod μ` contains
`lqModelBellmanPair mod γ`, places every realized moment pair
`(lqHistoryZ mod μ w t, lqJointMoment mod μ w t)` in `K.polar`, and satisfies exact closed-loop
trajectory-distribution Bellman fixed-point equality `0 = 0` along all `lqTrajPMF mod μ w t`. -/
theorem lqCostToGoCone_converse {mod : LQModel n m} {γ : ℝ}
    {μ : LQFinitelySupportedLaw n m}
    (hμ : ∀ (w : ℕ → EuclideanSpace ℝ n) (T : ℕ), lqGainBound mod μ w γ T) :
    let K : ProperCone ℝ (LQBellmanPair n m) := lqCostToGoCone mod μ
    lqModelBellmanPair mod γ ∈ K ∧
      (∀ (w : ℕ → EuclideanSpace ℝ n) (t : ℕ),
        WithLp.toLp 2 (lqHistoryZ mod μ w t, lqJointMoment mod μ w t) ∈ K.polar) ∧
      (∀ (w : ℕ → EuclideanSpace ℝ n) (t : ℕ),
        (⨆ p ∈ (K : Set (LQBellmanPair n m)),
          lqRandTrajBackup mod p (lqTrajPMF mod μ w t)) = 0 ∧
        (⨆ p ∈ (K : Set (LQBellmanPair n m)),
          ((inner ℝ p.fst (lqHistoryZ mod μ w t) +
            inner ℝ p.snd (lqJointMoment mod μ w t) : ℝ) : EReal)) = 0) := by
  intro K
  refine ⟨lqModelBellmanPair_mem_lqCostToGoCone hμ, fun w t ↦ ?_,
    fun w t ↦ ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩⟩
  · rw [ProperCone.mem_polar_iff]
    intro p hp
    rw [WithLp.prod_inner_apply]
    exact (mem_lqCostToGoCone_iff.mp hp) w t
  · exact iSup₂_le fun p hp ↦ lqRandTrajBackup_lqTrajPMF_nonpos hp w t
  · refine le_iSup₂_of_le (0 : LQBellmanPair n m) K.zero_mem ?_
    rw [lqRandTrajBackup_zero]
  · exact iSup₂_le fun p hp ↦ EReal.coe_le_coe_iff.mpr ((mem_lqCostToGoCone_iff.mp hp) w t)
  · refine le_iSup₂_of_le (0 : LQBellmanPair n m) K.zero_mem ?_
    simp

omit [Fintype n] [Fintype m] in
/-- Base case `lqPolicyStateZ act x 0 = 0`. -/
@[simp, grind =] lemma lqPolicyStateZ_zero
    (act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    (x : ℕ → EuclideanSpace ℝ n) : lqPolicyStateZ act x 0 = 0 := rfl

omit [Fintype n] [Fintype m] in
/-- Recursive step for `lqPolicyStateZ`. -/
@[simp, grind =] lemma lqPolicyStateZ_succ
    (act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    (x : ℕ → EuclideanSpace ℝ n) (t : ℕ) :
    lqPolicyStateZ act x (t + 1) = lqPolicyStateZ act x t +
      Matrix.SymmFrobenius.outerSelf
        (sumTripleLp (x t) (act t (fun k ↦ x k)) (x (t + 1))) := rfl

/-- Deterministic-policy cost-to-go dual invariant predicate under a causal action law `act`:
along every state trajectory `x` starting at `x 0 = 0` and every time `t`,
`⟪p.fst, lqPolicyStateZ act x t⟫ + ⟪p.snd, outerSelf (x t, act t (x₀, …, x_t))⟫ ≤ 0`. -/
@[expose] def IsLQDetCostToGoDual
    (act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    (p : LQBellmanPair n m) : Prop :=
  ∀ (x : ℕ → EuclideanSpace ℝ n) (t : ℕ), x 0 = 0 →
    inner ℝ p.fst (lqPolicyStateZ act x t) +
      inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf
        (sumPairLp (x t) (act t (fun k ↦ x k)))) ≤ 0

/-- Definitional formula for `IsLQDetCostToGoDual`. -/
lemma isLQDetCostToGoDual_def
    (act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    (p : LQBellmanPair n m) :
    IsLQDetCostToGoDual act p = (∀ (x : ℕ → EuclideanSpace ℝ n) (t : ℕ), x 0 = 0 →
      inner ℝ p.fst (lqPolicyStateZ act x t) +
        inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf
          (sumPairLp (x t) (act t (fun k ↦ x k)))) ≤ 0) := rfl

/-- Characterization of `IsLQDetCostToGoDual`. -/
@[simp, grind =] lemma isLQDetCostToGoDual_iff
    {act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    {p : LQBellmanPair n m} :
    IsLQDetCostToGoDual act p ↔ ∀ (x : ℕ → EuclideanSpace ℝ n) (t : ℕ), x 0 = 0 →
      inner ℝ p.fst (lqPolicyStateZ act x t) +
        inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf
          (sumPairLp (x t) (act t (fun k ↦ x k)))) ≤ 0 := .rfl

/-- Maximal proper cone of deterministic-policy LQ cost-to-go dual multipliers
`p : LQBellmanPair n m` under causal action law `act`. -/
def lqDetCostToGoCone
    (act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → EuclideanSpace ℝ m) :
    ProperCone ℝ (LQBellmanPair n m) where
  carrier := {p | IsLQDetCostToGoDual act p}
  add_mem' {a b} ha hb x t hx₀ := by
    simp only [Set.mem_ofPred_eq, isLQDetCostToGoDual_iff] at ha hb ⊢
    simp only [WithLp.add_fst, WithLp.add_snd, inner_add_left]
    linarith [ha x t hx₀, hb x t hx₀]
  zero_mem' _ _ _ := by simp
  smul_mem' c {a} ha x t hx₀ := by
    simp only [Set.mem_ofPred_eq, isLQDetCostToGoDual_iff] at ha ⊢
    have h1 : (c : ℝ) * (inner ℝ a.fst (lqPolicyStateZ act x t) +
        inner ℝ a.snd (Matrix.SymmFrobenius.outerSelf
          (sumPairLp (x t) (act t (fun k ↦ x k))))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos c.2 (ha x t hx₀)
    have h2 : inner ℝ ((c : ℝ) • a.fst) (lqPolicyStateZ act x t) +
        inner ℝ ((c : ℝ) • a.snd) (Matrix.SymmFrobenius.outerSelf
          (sumPairLp (x t) (act t (fun k ↦ x k)))) =
        (c : ℝ) * (inner ℝ a.fst (lqPolicyStateZ act x t) +
          inner ℝ a.snd (Matrix.SymmFrobenius.outerSelf
            (sumPairLp (x t) (act t (fun k ↦ x k))))) := by
      rw [real_inner_smul_left, real_inner_smul_left]; ring
    exact h2.trans_le h1
  isClosed' := by
    have hset : {p : LQBellmanPair n m | IsLQDetCostToGoDual act p} =
        ⋂ x : ℕ → EuclideanSpace ℝ n, ⋂ t : ℕ, ⋂ _ : x 0 = 0,
          {p : LQBellmanPair n m | inner ℝ p.fst (lqPolicyStateZ act x t) +
            inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf
              (sumPairLp (x t) (act t (fun k ↦ x k)))) ≤ 0} := by
      ext p; simp only [Set.mem_iInter, Set.mem_ofPred_eq, isLQDetCostToGoDual_iff]
    rw [hset]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ ?_
    have hcont : Continuous fun p : LQBellmanPair n m ↦
        inner ℝ p.fst (lqPolicyStateZ act x t) +
          inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf
            (sumPairLp (x t) (act t (fun k ↦ x k)))) :=
      ((WithLp.fstL 2 ℝ _ _).continuous.inner continuous_const).add
        ((WithLp.sndL 2 ℝ _ _).continuous.inner continuous_const)
    exact isClosed_le hcont continuous_const

/-- Membership in `lqDetCostToGoCone` means `IsLQDetCostToGoDual`. -/
@[simp, grind =] lemma mem_lqDetCostToGoCone_iff
    {act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    {p : LQBellmanPair n m} :
    p ∈ lqDetCostToGoCone act ↔ IsLQDetCostToGoDual act p := .rfl

/-- If deterministic causal feedback `act` satisfies `lqGainBound` for `mod` at gain `γ`, then
`lqModelBellmanPair mod γ ∈ lqDetCostToGoCone act`. -/
theorem lqModelBellmanPair_mem_lqDetCostToGoCone {mod : LQModel n m} {γ : ℝ}
    {act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    (hμ : ∀ (w : ℕ → EuclideanSpace ℝ n) (T : ℕ),
      lqGainBound mod (fun k xs ↦ pmfFinPure (act k xs)) w γ T) :
    lqModelBellmanPair mod γ ∈ lqDetCostToGoCone act := by
  rw [mem_lqDetCostToGoCone_iff, isLQDetCostToGoDual_iff]
  intro x t hx₀
  simp only [fst_lqModelBellmanPair, snd_lqModelBellmanPair, inner_zero_left, add_zero]
  let w : ℕ → EuclideanSpace ℝ n := fun k ↦
    x (k + 1) - eucMulVec mod.A (x k) - eucMulVec mod.B (act k (fun j ↦ x j))
  have hroll : ∀ k : ℕ, lqGenericRollout mod act w k = x k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => exact (lqGenericRollout_zero mod act w).trans hx₀.symm
      | succ s =>
        rw [lqGenericRollout_succ]
        have hprev : lqGenericRollout mod act w s = x s := ih s (Nat.lt_succ_self s)
        have hhist : (fun j : Fin (s + 1) ↦ lqGenericRollout mod act w j) =
            fun j : Fin (s + 1) ↦ x j :=
          funext fun j ↦ ih j.val j.isLt
        rw [hprev, hhist]
        simp only [w]
        abel
  have hZ_eq : lqHistoryZ mod (fun k xs ↦ pmfFinPure (act k xs)) w t =
      lqPolicyStateZ act x t := by
    induction t with
    | zero => simp
    | succ s ih =>
      rw [lqHistoryZ_succ, ih, lqStepMoment_def, lqTrajPMF_generic_eq_pure,
        pmfFinExpect_pmfFinPure, lqPolicyStateZ_succ]
      simp only [Fin.val_last, Fin.val_castSucc, hroll]
  rw [← hZ_eq]
  exact (lqGainBound_iff_inner_lqCostMatrix_nonpos mod
    (fun k xs ↦ pmfFinPure (act k xs)) w γ t).mp (hμ w t)

/-- Along any state trajectory `x` starting at `x 0 = 0`, any dual multiplier
`p ∈ lqDetCostToGoCone act` has nonpositive single-step Bellman backup
`lqBellmanSingleBackup p (lqPolicyStateZ act x t) (x t) (act t (x₀, …, x_t)) ≤ 0`. -/
theorem isLQDetCostToGoDual_singleBackup_nonpos
    {act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    {p : LQBellmanPair n m} (hp : p ∈ lqDetCostToGoCone act)
    {x : ℕ → EuclideanSpace ℝ n} (hx₀ : x 0 = 0) (t : ℕ) :
    lqBellmanSingleBackup p (lqPolicyStateZ act x t) (x t) (act t (fun k ↦ x k)) ≤ 0 := by
  rw [lqBellmanSingleBackup_apply]
  refine iSup_le fun ζ ↦ ?_
  let x' : ℕ → EuclideanSpace ℝ n := fun k ↦ if k = t + 1 then ζ else x k
  have hx'₀ : x' 0 = 0 := by simp [x', hx₀]
  have hx'_le : ∀ k ≤ t, x' k = x k := fun k hk ↦ by
    simp [x', Nat.ne_of_lt (Nat.lt_succ_of_le hk)]
  have hZ_eq : lqPolicyStateZ act x' (t + 1) =
      lqPolicyStateZ act x t +
        Matrix.SymmFrobenius.outerSelf (sumTripleLp (x t) (act t (fun k ↦ x k)) ζ) := by
    have hZ_congr : ∀ s ≤ t, lqPolicyStateZ act x' s = lqPolicyStateZ act x s := by
      intro s hs
      induction s with
      | zero => simp
      | succ s ih =>
        have hhist_s : (fun k : Fin (s + 1) ↦ x' k) = fun k : Fin (s + 1) ↦ x k :=
          funext fun k ↦ hx'_le k.val (by have := k.isLt; omega)
        rw [lqPolicyStateZ_succ, lqPolicyStateZ_succ, ih (Nat.le_of_succ_le hs),
          hx'_le s (Nat.le_of_succ_le hs), hx'_le (s + 1) hs, hhist_s]
    have hhist_t : (fun k : Fin (t + 1) ↦ x' k) = fun k : Fin (t + 1) ↦ x k :=
      funext fun k ↦ hx'_le k.val (by have := k.isLt; omega)
    rw [lqPolicyStateZ_succ, hZ_congr t le_rfl, hx'_le t le_rfl, hhist_t]
    simp [x']
  let ν : { r : PMF (EuclideanSpace ℝ m) // r.support.Finite } :=
    pmfFinPure (act (t + 1) (fun k ↦ x' k))
  refine iInf_le_of_le ν ?_
  have hp_dual := (mem_lqDetCostToGoCone_iff.mp hp) x' (t + 1) hx'₀
  have hx'_last : x' (t + 1) = ζ := by simp [x']
  rw [hx'_last] at hp_dual
  simp only [ν, pmfFinExpect_pmfFinPure]
  rw [← inner_add_right, ← hZ_eq]
  exact EReal.coe_le_coe_iff.mpr hp_dual

/-- **Single-backup closure of `lqDetCostToGoCone`**: if `p ∈ lqDetCostToGoCone act` and `p'` is
globally dominated by `lqBellmanSingleBackup p`, then `p' ∈ lqDetCostToGoCone act`. -/
theorem mem_lqDetCostToGoCone_of_singleBackup_le
    {act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    {p p' : LQBellmanPair n m} (hp : p ∈ lqDetCostToGoCone act)
    (hback : ∀ Z x u,
      (inner ℝ p'.fst Z + inner ℝ p'.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) :
        EReal) ≤ lqBellmanSingleBackup p Z x u) :
    p' ∈ lqDetCostToGoCone act := by
  rw [mem_lqDetCostToGoCone_iff, isLQDetCostToGoDual_iff]
  intro x t hx₀
  have h1 := hback (lqPolicyStateZ act x t) (x t) (act t (fun k ↦ x k))
  have h2 := isLQDetCostToGoDual_singleBackup_nonpos hp hx₀ t
  exact EReal.coe_le_coe_iff.mp (h1.trans h2)

/-- **Theorem 2 converse (`(i) => (ii)`, `\label{thm:LQ}`)**: if deterministic causal feedback
`act` satisfies `lqGainBound` for every `mod ∈ Mset` at gain `γ` and the single-step LQ backup
satisfies linearity `\eqref{eqn:linear}` on `K := lqDetCostToGoCone act` whenever finite (and
non-`⊤` on `K.polar`), then `K` contains `lqModelBellmanPair mod γ` for all `mod ∈ Mset`, puts
all closed-loop trajectory pairs in `K.polar`, satisfies `lqBellmanRHS K ≤ sup_{p ∈ K}`
everywhere, and attains `0 = 0` on `K.polar`. -/
theorem lqBellman_fixedPoint_converse {Mset : Set (LQModel n m)} {γ : ℝ}
    {act : ∀ t : ℕ, (Fin (t + 1) → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    (hμ : ∀ mod ∈ Mset, ∀ (w : ℕ → EuclideanSpace ℝ n) (T : ℕ),
      lqGainBound mod (fun k xs ↦ pmfFinPure (act k xs)) w γ T)
    (hLin : ∀ p ∈ lqDetCostToGoCone act,
      (∀ Z x u,
        WithLp.toLp 2 (Z, Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ∈
          (lqDetCostToGoCone act).polar →
        lqBellmanSingleBackup p Z x u ≠ ⊤) ∧
      ((∀ Z x u, lqBellmanSingleBackup p Z x u = ⊥) ∨
        ∃ p' : LQBellmanPair n m,
          (∀ (x : ℕ → EuclideanSpace ℝ n) (t : ℕ), x 0 = 0 →
            lqBellmanSingleBackup p (lqPolicyStateZ act x t) (x t)
              (act t fun k ↦ x k) ≠ ⊥) ∧
          ∀ Z x u,
            lqBellmanSingleBackup p Z x u ≠ ⊥ →
            lqBellmanSingleBackup p Z x u ≠ ⊤ →
            lqBellmanSingleBackup p Z x u =
              (inner ℝ p'.fst Z +
                inner ℝ p'.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) : EReal))) :
    let K : ProperCone ℝ (LQBellmanPair n m) := lqDetCostToGoCone act
    (∀ mod ∈ Mset, lqModelBellmanPair mod γ ∈ K) ∧
      (∀ (x : ℕ → EuclideanSpace ℝ n) (t : ℕ), x 0 = 0 →
        WithLp.toLp 2 (lqPolicyStateZ act x t,
          Matrix.SymmFrobenius.outerSelf (sumPairLp (x t) (act t (fun k ↦ x k)))) ∈ K.polar) ∧
      (∀ Z x u, lqBellmanRHS (K : Set (LQBellmanPair n m)) Z x u ≤
        ⨆ p ∈ (K : Set (LQBellmanPair n m)),
          (inner ℝ p.fst Z +
            inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) : EReal)) ∧
      (∀ Z x u,
        WithLp.toLp 2 (Z, Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ∈ K.polar →
          lqBellmanRHS (K : Set (LQBellmanPair n m)) Z x u = 0 ∧
            (⨆ p ∈ (K : Set (LQBellmanPair n m)),
              (inner ℝ p.fst Z +
                inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) : EReal)) = 0) := by
  intro K
  have hMod : ∀ mod ∈ Mset, lqModelBellmanPair mod γ ∈ K :=
    fun mod hmod ↦ lqModelBellmanPair_mem_lqDetCostToGoCone (hμ mod hmod)
  have hTrajPolar : ∀ (x : ℕ → EuclideanSpace ℝ n) (t : ℕ), x 0 = 0 →
      WithLp.toLp 2 (lqPolicyStateZ act x t,
        Matrix.SymmFrobenius.outerSelf (sumPairLp (x t) (act t (fun k ↦ x k)))) ∈ K.polar := by
    intro x t hx₀
    rw [ProperCone.mem_polar_iff]
    intro p hp
    rw [inner_lqBellmanPair_obs]
    exact (mem_lqDetCostToGoCone_iff.mp hp) x t hx₀
  have hRHS_le : ∀ Z x u, lqBellmanRHS (K : Set (LQBellmanPair n m)) Z x u ≤
      ⨆ p ∈ (K : Set (LQBellmanPair n m)),
        (inner ℝ p.fst Z +
          inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) : EReal) := by
    intro Z x u
    by_cases hpol :
        WithLp.toLp 2 (Z, Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) ∈ K.polar
    · rw [lqBellmanRHS_apply]
      refine iSup₂_le fun p hp ↦ ?_
      obtain ⟨hntop, hbot | ⟨p', hnbot, hlin⟩⟩ := hLin p hp
      · rw [hbot Z x u]; exact bot_le
      · have hp'_mem : p' ∈ K := by
          rw [mem_lqDetCostToGoCone_iff, isLQDetCostToGoDual_iff]
          intro x' t' hx₀'
          have h0 := isLQDetCostToGoDual_singleBackup_nonpos hp hx₀' t'
          have hnt := lt_of_le_of_lt h0 (EReal.coe_lt_top 0)
          have heq := hlin (lqPolicyStateZ act x' t') (x' t') (act t' fun k ↦ x' k)
            (hnbot x' t' hx₀') hnt.ne
          exact EReal.coe_le_coe_iff.mp (heq.symm.le.trans h0)
        by_cases hbot_pt : lqBellmanSingleBackup p Z x u = ⊥
        · rw [hbot_pt]; exact bot_le
        · rw [hlin Z x u hbot_pt (hntop Z x u hpol)]
          exact le_iSup₂_of_le p' hp'_mem le_rfl
    · have htop : (⨆ p ∈ (K : Set (LQBellmanPair n m)),
          (inner ℝ p.fst Z +
            inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) : EReal)) = ⊤ := by
        rw [ProperCone.mem_polar_iff] at hpol; push Not at hpol
        obtain ⟨p₀, hp₀, hpos⟩ := hpol
        rw [inner_lqBellmanPair_obs] at hpos
        rw [EReal.eq_top_iff_forall_lt]; intro r
        let val := inner ℝ p₀.fst Z +
          inner ℝ p₀.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u))
        let c : ℝ := max 0 ((r + 1) / val)
        have hcp : c • p₀ ∈ K := K.smul_mem hp₀ (le_max_left _ _)
        have hlt : r < inner ℝ (c • p₀).fst Z +
            inner ℝ (c • p₀).snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) := by
          rw [← inner_lqBellmanPair_obs, inner_smul_left, RCLike.conj_to_real,
            inner_lqBellmanPair_obs]
          have hc1 : (r + 1) / val ≤ c := le_max_right _ _
          have hmul := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ val from hpos.le)
          rw [div_mul_cancel₀ _ (show val ≠ 0 from hpos.ne')] at hmul
          linarith
        exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt) (le_iSup₂_of_le (c • p₀) hcp le_rfl)
      rw [htop]; exact le_top
  refine ⟨hMod, hTrajPolar, hRHS_le, fun Z x u hpol ↦ ?_⟩
  have hSup_eq : (⨆ p ∈ (K : Set (LQBellmanPair n m)),
      (inner ℝ p.fst Z +
        inner ℝ p.snd (Matrix.SymmFrobenius.outerSelf (sumPairLp x u)) : EReal)) = 0 := by
    apply le_antisymm
    · refine iSup₂_le fun p hp ↦ ?_
      rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff, ← inner_lqBellmanPair_obs]
      exact ProperCone.mem_polar_iff.mp hpol p hp
    · refine le_iSup₂_of_le (0 : LQBellmanPair n m) K.zero_mem ?_
      simp
  have hRHS_zero : lqBellmanRHS (K : Set (LQBellmanPair n m)) Z x u = 0 := by
    apply le_antisymm
    · exact (hRHS_le Z x u).trans_eq hSup_eq
    · have h0_le : (0 : EReal) ≤ lqBellmanSingleBackup (0 : LQBellmanPair n m) Z x u := by
        rw [lqBellmanSingleBackup_apply]
        refine le_iSup_of_le (0 : EuclideanSpace ℝ n) (le_iInf fun ν ↦ ?_)
        simp
      rw [lqBellmanRHS_apply]
      exact h0_le.trans (le_iSup₂_of_le (0 : LQBellmanPair n m) K.zero_mem le_rfl)
  exact ⟨hRHS_zero, hSup_eq⟩

end LQConverse

end Papers.arxiv_2511_22758
