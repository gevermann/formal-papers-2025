module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Mezzini, Fernando Cuartero Gomez,
   Jose Javier Paulet Gonzalez, Hernan Indibil de la Cruz Calvo, Vicente Pascual, Fernando L.
   Pelayo, "Experimental algorithms for the dualization problem", arXiv:2505.09642,
   https://arxiv.org/abs/2505.09642. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Support.Equiv
public import Mathlib.Combinatorics.Hypergraph.Basic
public import PaperLib.Combinatorics.Hypergraph.Component
public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.MutualDuality
public import PaperLib.Combinatorics.Hypergraph.SpernerDuality

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Experimental Algorithms for the Dualization Problem

This module formalizes the foundational definitions from Sections 1 and 2.1 of
*Experimental algorithms for the dualization problem* (`arXiv:2505.09642`) under standard Lean
axioms, bridging directly to canonical upstream carriers in `Mathlib`, `Cslib`, `CslibFrontier`,
and `PaperLib`:

- Boolean vectors `Cslib.BitString n` (`Fin n → Bool`), Boolean functions
  `Cslib.BooleanFunction n`, vector complementation `complVec`, binary/decimal correspondence via
  `Cslib.BitString.equivFin`, and characteristic-subset correspondence via
  `Cslib.BitString.supportEquiv`.
- Positive (monotone) Boolean functions (`Monotone f`), term implicants `termEval`, positive DNF
  evaluation `evalPosDNF`, irredundant positive DNFs (`IsIrredundantPosDNF`), prime implicants
  (`IsPrimeImplicant`), unique PIDNF representation (`IsPIDNF`, `primeImplicants`), mutual duality
  (`AreMutuallyDual`), self-duality (`IsSelfDual`), and the exact bridge to `Finset.transversalDual`
  in `PaperLib.Combinatorics.Hypergraph.SpernerDuality`.
- Hypergraphs without isolated vertices (`vertexSet`, `toActiveHypergraph : Hypergraph V`), the
  bipartite incidence (Levi) graph `Hypergraph.leviGraph` and natural bijection of connected
  components (`componentsEquivLeviConnectedComponent`), vertex removal `removeVertices` (`H - p`),
  edge neighborhoods `edgeNeighborhood` (`N_H(s)`), hitting sets `hittingSets` (`hit_H`), and
  filtered hitting sets `hittingSetsWithInter` (`hit_H(e, s)`).

## Source correspondence (`main.tex`, `arXiv:2505.09642`)

- Section 1 (`main.tex:56-76`): Boolean functions, positive/monotone functions, implicants, prime
  implicants, positive DNF, irredundant positive DNF (PIDNF), dualization problem.
- Section 2 (`main.tex:83`): binary vector complement and decimal value `2^n - x - 1`.
- Section 2.1 (`main.tex:159-175`): hypergraphs with `⋃_{e ∈ H} e = V(H)`, bipartite (Levi)
  representation, connected-component bijection, vertex deletion `H - p`, neighborhood `N_H(s)`,
  and hitting sets `hit_H` (with `|hit_∅| = 1`).
- Section 3.1 (`main.tex:187`): `hit_H(e, s)`.
-/

public section

namespace Papers.arxiv_2505_09642

open Cslib Finset

section BooleanFunctions

variable {V : Type*}

/-- Componentwise Boolean complement `x̄ = (¬x₁, …, ¬xₙ)` of a Boolean vector (`main.tex:75,83`). -/
@[expose] def complVec (x : V → Bool) : V → Bool :=
  fun i ↦ !x i

/-- Evaluation of `complVec` at coordinate `i`. -/
@[simp]
theorem complVec_apply (x : V → Bool) (i : V) : complVec x i = !x i := rfl

/-- `complVec` is an involution. -/
@[simp]
theorem complVec_complVec (x : V → Bool) : complVec (complVec x) = x := by
  funext i
  simp [complVec]

/-- `complVec` is antitone with respect to the coordinatewise order `≤`. -/
theorem antitone_complVec : Antitone (complVec : (V → Bool) → (V → Bool)) := by
  intro x y hxy i
  simp only [complVec_apply]
  have hi := hxy i
  cases hx : x i <;> cases hy : y i <;> simp_all

/-- `complVec` is bijective (being an involution). -/
theorem bijective_complVec : Function.Bijective (complVec : (V → Bool) → (V → Bool)) :=
  Function.Involutive.bijective complVec_complVec

/-- The canonical involution equivalence on `V → Bool` given by `complVec`. -/
def complVecEquiv (V : Type*) : (V → Bool) ≃ (V → Bool) where
  toFun := @complVec V
  invFun := @complVec V
  left_inv := @complVec_complVec V
  right_inv := @complVec_complVec V

/-- Evaluation of `complVecEquiv`. -/
@[simp]
theorem complVecEquiv_apply (x : V → Bool) : complVecEquiv V x = complVec x := by
  unfold complVecEquiv
  rfl

/-- Evaluation of `(complVecEquiv V).symm`. -/
@[simp]
theorem complVecEquiv_symm_apply (x : V → Bool) : (complVecEquiv V).symm x = complVec x := by
  unfold complVecEquiv
  rfl

/-- Support of the complemented Boolean vector is the finset complement of the support. -/
theorem supportEquiv_complVec [Fintype V] [DecidableEq V] (x : V → Bool) :
    BitString.supportEquiv (complVec x) = (BitString.supportEquiv x)ᶜ := by
  ext i
  simp [complVec_apply]

/-- Sum of the decimal values of `x` and `x̄` equals `2^n - 1` (`main.tex:83`). -/
theorem val_equivFin_add_complVec {n : ℕ} (x : BitString n) :
    (BitString.equivFin n x : ℕ) + (BitString.equivFin n (complVec x) : ℕ) = 2 ^ n - 1 := by
  rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum, ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin n,
      (x i).toNat * 2 ^ (i : ℕ) + (complVec x i).toNat * 2 ^ (i : ℕ) = 2 ^ (i : ℕ) := by
    intro i
    simp only [complVec_apply]
    cases x i <;> simp
  simp_rw [hterm]
  have hsum : ∀ m : ℕ, ∑ i : Fin m, 2 ^ (i : ℕ) = 2 ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, Fin.val_last]
      simp only [Fin.val_castSucc, ih]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
  exact hsum n

/-- Decimal value of the complemented binary vector `x̄` equals `2^n - x - 1` (`main.tex:83`). -/
theorem val_equivFin_complVec {n : ℕ} (x : BitString n) :
    (BitString.equivFin n (complVec x) : ℕ) = 2 ^ n - (BitString.equivFin n x : ℕ) - 1 := by
  have h := val_equivFin_add_complVec x
  have hlt : (BitString.equivFin n x : ℕ) < 2 ^ n := (BitString.equivFin n x).isLt
  omega

/-- Elementary positive conjunction (term) `⋀_{i ∈ e} x_i` (`main.tex:65,67`). -/
@[expose] def termEval (e : Finset V) (x : V → Bool) : Bool :=
  decide (∀ i ∈ e, x i = true)

/-- Characterization of `termEval e x = true`. -/
theorem termEval_eq_true_iff (e : Finset V) (x : V → Bool) :
    termEval e x = true ↔ ∀ i ∈ e, x i = true := by
  simp [termEval]

private lemma eq_true_of_true_le {b : Bool} (h : true ≤ b) : b = true := by
  cases b with
  | true => rfl
  | false => exact absurd h (by decide)

/-- Characterization of `termEval e x = true` via `BitString.supportEquiv`. -/
theorem termEval_eq_true_iff_subset [Fintype V] [DecidableEq V] (e : Finset V) (x : V → Bool) :
    termEval e x = true ↔ e ⊆ BitString.supportEquiv x := by
  rw [termEval_eq_true_iff, Finset.subset_iff]
  simp

/-- Every positive term `termEval e` is a monotone (positive) Boolean function. -/
theorem monotone_termEval (e : Finset V) : Monotone (termEval e) := by
  intro x y hxy
  by_cases hx : termEval e x = true
  · have hy : termEval e y = true := by
      rw [termEval_eq_true_iff] at hx ⊢
      intro i hi
      have hle := hxy i
      rw [hx i hi] at hle
      exact eq_true_of_true_le hle
    simp [hx, hy]
  · simp_all

/-- Inclusion reversal for term ordering: `termEval e₂ ≤ termEval e₁ ↔ e₁ ⊆ e₂`. -/
theorem termEval_le_termEval_iff (e₁ e₂ : Finset V) :
    termEval e₂ ≤ termEval e₁ ↔ e₁ ⊆ e₂ := by
  classical
  constructor
  · intro hle i hi
    let x : V → Bool := fun j ↦ decide (j ∈ e₂)
    have hx₂ : termEval e₂ x = true := by
      rw [termEval_eq_true_iff]
      intro j hj
      simp [x, hj]
    have hx₁ : termEval e₁ x = true := by
      have := hle x
      rw [hx₂] at this
      exact eq_true_of_true_le this
    have hxi := (termEval_eq_true_iff e₁ x).mp hx₁ i hi
    simpa [x] using hxi
  · intro hsub x
    by_cases h₂ : termEval e₂ x = true
    · have h₁ : termEval e₁ x = true :=
        (termEval_eq_true_iff e₁ x).mpr fun i hi ↦ (termEval_eq_true_iff e₂ x).mp h₂ i (hsub hi)
      simp [h₂, h₁]
    · simp_all

/-- Evaluation of a positive DNF `φ = ⋁_{e ∈ F} ⋀_{i ∈ e} x_i` (`main.tex:65`). -/
@[expose] def evalPosDNF (F : Finset (Finset V)) (x : V → Bool) : Bool :=
  decide (∃ e ∈ F, ∀ i ∈ e, x i = true)

/-- Characterization of `evalPosDNF F x = true`. -/
theorem evalPosDNF_eq_true_iff (F : Finset (Finset V)) (x : V → Bool) :
    evalPosDNF F x = true ↔ ∃ e ∈ F, ∀ i ∈ e, x i = true := by
  simp [evalPosDNF]

/-- Characterization of `evalPosDNF F x = false`. -/
theorem evalPosDNF_eq_false_iff (F : Finset (Finset V)) (x : V → Bool) :
    evalPosDNF F x = false ↔ ∀ e ∈ F, ∃ i ∈ e, x i = false := by
  rw [Bool.eq_false_iff, ne_eq, evalPosDNF_eq_true_iff]
  push Not
  simp [Bool.not_eq_true]

/-- Characterization of `evalPosDNF F x = true` via `BitString.supportEquiv`. -/
theorem evalPosDNF_eq_true_iff_exists_subset [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (x : V → Bool) :
    evalPosDNF F x = true ↔ ∃ e ∈ F, e ⊆ BitString.supportEquiv x := by
  rw [evalPosDNF_eq_true_iff]
  refine exists_congr fun e ↦ and_congr_right fun _ ↦ ?_
  rw [Finset.subset_iff]
  simp

/-- Characterization of `evalPosDNF F x = false` via `Finset.IsIndepFamily` on the support. -/
theorem evalPosDNF_eq_false_iff_isIndepFamily [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (x : V → Bool) :
    evalPosDNF F x = false ↔ F.IsIndepFamily (BitString.supportEquiv x) := by
  rw [Bool.eq_false_iff, ne_eq, evalPosDNF_eq_true_iff_exists_subset, Finset.isIndepFamily_iff]
  push Not
  rfl

/-- Bridge to `Finset.IsTransversal`: `evalPosDNF F x̄ = false` iff the support of `x` is a
transversal (hitting set) of `F`. -/
theorem evalPosDNF_complVec_eq_false_iff_isTransversal [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (x : V → Bool) :
    evalPosDNF F (complVec x) = false ↔ F.IsTransversal (BitString.supportEquiv x) := by
  rw [evalPosDNF_eq_false_iff_isIndepFamily, supportEquiv_complVec,
    Finset.isTransversal_iff_isIndepFamily_compl]

/-- Bridge to `Finset.IsTransversal` on the zero-set: `evalPosDNF F x = false` iff the zero-set
`supportEquiv (complVec x)` is a transversal of `F`. -/
theorem evalPosDNF_eq_false_iff_isTransversal_compl [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (x : V → Bool) :
    evalPosDNF F x = false ↔ F.IsTransversal (BitString.supportEquiv (complVec x)) := by
  rw [← evalPosDNF_complVec_eq_false_iff_isTransversal, complVec_complVec]

/-- Every positive DNF evaluates to a positive (monotone) Boolean function (`main.tex:63`). -/
theorem monotone_evalPosDNF (F : Finset (Finset V)) : Monotone (evalPosDNF F) := by
  intro x y hxy
  by_cases hx : evalPosDNF F x = true
  · obtain ⟨e, heF, he⟩ := (evalPosDNF_eq_true_iff F x).mp hx
    have hy : evalPosDNF F y = true := by
      rw [evalPosDNF_eq_true_iff]
      refine ⟨e, heF, fun i hi ↦ ?_⟩
      have hle := hxy i
      rw [he i hi] at hle
      exact eq_true_of_true_le hle
    simp [hx, hy]
  · simp_all

/-- Evaluation of the empty positive DNF is identically `false`. -/
@[simp]
theorem evalPosDNF_empty (x : V → Bool) : evalPosDNF (∅ : Finset (Finset V)) x = false := by
  simp [evalPosDNF]

/-- A subset `e : Finset V` is a *prime implicant* of a Boolean function `f` if its positive term
`termEval e` implies `f` (`termEval e ≤ f`) and no strictly larger term `termEval e'` (i.e.
strictly smaller subset `e' ⊂ e`) implies `f` (`main.tex:61,67,73`). -/
def IsPrimeImplicant (f : (V → Bool) → Bool) (e : Finset V) : Prop :=
  termEval e ≤ f ∧ ∀ e' : Finset V, e' ⊂ e → ¬ termEval e' ≤ f

/-- Characterization of `IsPrimeImplicant`. -/
theorem isPrimeImplicant_iff (f : (V → Bool) → Bool) (e : Finset V) :
    IsPrimeImplicant f e ↔ termEval e ≤ f ∧ ∀ e' : Finset V, e' ⊂ e → ¬ termEval e' ≤ f :=
  Iff.rfl

/-- For a monotone Boolean function `f`, `termEval e ≤ f` iff `f` evaluates to `true` on the
characteristic vector of `e`. -/
theorem termEval_le_iff_apply_indicator [DecidableEq V] {f : (V → Bool) → Bool} (hf : Monotone f)
    (e : Finset V) :
    termEval e ≤ f ↔ f (fun i ↦ decide (i ∈ e)) = true := by
  constructor
  · intro hle
    have hte : termEval e (fun i ↦ decide (i ∈ e)) = true := by
      rw [termEval_eq_true_iff]
      intro i hi
      simp [hi]
    have := hle (fun i ↦ decide (i ∈ e))
    rw [hte] at this
    exact eq_true_of_true_le this
  · intro htrue x
    by_cases hx : termEval e x = true
    · have hle : (fun i ↦ decide (i ∈ e)) ≤ x := by
        intro i
        by_cases hi : i ∈ e
        · simp [hi, (termEval_eq_true_iff e x).mp hx i hi]
        · simp [hi]
      have hfx := hf hle
      rw [htrue] at hfx
      rw [eq_true_of_true_le hfx]
      simp [hx]
    · simp_all

/-- A positive DNF `F` is *irredundant* if removing any term `t ∈ F` changes the represented
Boolean function (`main.tex:68-72`). -/
def IsIrredundantPosDNF [DecidableEq V] (F : Finset (Finset V)) : Prop :=
  ∀ t ∈ F, evalPosDNF (F.erase t) ≠ evalPosDNF F

/-- Characterization of `IsIrredundantPosDNF`. -/
theorem isIrredundantPosDNF_iff [DecidableEq V] (F : Finset (Finset V)) :
    IsIrredundantPosDNF F ↔ ∀ t ∈ F, evalPosDNF (F.erase t) ≠ evalPosDNF F :=
  Iff.rfl

/-- A positive DNF `F` is irredundant if and only if `F` is a Sperner antichain under inclusion. -/
theorem isIrredundantPosDNF_iff_isAntichain [DecidableEq V] (F : Finset (Finset V)) :
    IsIrredundantPosDNF F ↔ IsAntichain (· ⊆ ·) (F : Set (Finset V)) := by
  constructor
  · intro hirr e₁ he₁ e₂ he₂ hne hsub
    apply hirr e₂ he₂
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [evalPosDNF_eq_true_iff, Finset.mem_erase]
    constructor
    · rintro ⟨e, ⟨_, heF⟩, hx⟩
      exact ⟨e, heF, hx⟩
    · rintro ⟨e, heF, hx⟩
      by_cases hee₂ : e = e₂
      · subst hee₂
        exact ⟨e₁, ⟨hne, he₁⟩, fun i hi ↦ hx i (hsub hi)⟩
      · exact ⟨e, ⟨hee₂, heF⟩, hx⟩
  · intro hanti t ht heq
    let x : V → Bool := fun i ↦ decide (i ∈ t)
    have htrue : evalPosDNF F x = true := by
      rw [evalPosDNF_eq_true_iff]
      exact ⟨t, ht, fun i hi ↦ by simp [x, hi]⟩
    have hfalse : evalPosDNF (F.erase t) x = true := by
      rw [heq]
      exact htrue
    obtain ⟨e, heErase, hex⟩ := (evalPosDNF_eq_true_iff (F.erase t) x).mp hfalse
    obtain ⟨hne, heF⟩ := Finset.mem_erase.mp heErase
    have hsub : e ⊆ t := fun i hi ↦ by
      have := hex i hi
      simpa [x] using this
    exact hanti heF ht hne hsub

/-- `F` is a *positive irredundant DNF (PIDNF)* representation of a Boolean function `f` if `F`
evaluates to `f` and is irredundant (`main.tex:73`). -/
def IsPIDNF [DecidableEq V] (F : Finset (Finset V)) (f : (V → Bool) → Bool) : Prop :=
  evalPosDNF F = f ∧ IsIrredundantPosDNF F

/-- Characterization of `IsPIDNF`. -/
theorem isPIDNF_iff [DecidableEq V] (F : Finset (Finset V)) (f : (V → Bool) → Bool) :
    IsPIDNF F f ↔ evalPosDNF F = f ∧ IsIrredundantPosDNF F :=
  Iff.rfl

/-- A PIDNF representation `F` of `f` evaluates to `f`. -/
theorem IsPIDNF.eval_eq [DecidableEq V] {F : Finset (Finset V)} {f : (V → Bool) → Bool}
    (h : IsPIDNF F f) : evalPosDNF F = f :=
  h.1

/-- A PIDNF representation `F` of `f` is irredundant. -/
theorem IsPIDNF.isIrredundant [DecidableEq V] {F : Finset (Finset V)} {f : (V → Bool) → Bool}
    (h : IsPIDNF F f) : IsIrredundantPosDNF F :=
  h.2

/-- The finset of all prime implicants of a Boolean function `f : (V → Bool) → Bool` on a finite
variable set `V` (`main.tex:73`). -/
noncomputable def primeImplicants [Fintype V] (f : (V → Bool) → Bool) :
    Finset (Finset V) :=
  @Finset.filter (Finset V) (IsPrimeImplicant f) (Classical.decPred _) Finset.univ

/-- Membership in `primeImplicants f` is equivalent to `IsPrimeImplicant f`. -/
theorem mem_primeImplicants_iff [Fintype V] {f : (V → Bool) → Bool}
    {e : Finset V} :
    e ∈ primeImplicants f ↔ IsPrimeImplicant f e := by
  simp [primeImplicants]

/-- For a monotone Boolean function `f`, `primeImplicants f` is a PIDNF representation of `f`
(`main.tex:63,73`). -/
theorem isPIDNF_primeImplicants [Fintype V] [DecidableEq V] {f : (V → Bool) → Bool}
    (hf : Monotone f) :
    IsPIDNF (primeImplicants f) f := by
  classical
  refine ⟨?_, ?_⟩
  · funext x
    apply Bool.eq_iff_iff.mpr
    rw [evalPosDNF_eq_true_iff]
    constructor
    · rintro ⟨e, he, hx⟩
      have hle : termEval e ≤ f := ((mem_primeImplicants_iff.mp he).1)
      have hte : termEval e x = true := (termEval_eq_true_iff e x).mpr hx
      have := hle x
      rw [hte] at this
      exact eq_true_of_true_le this
    · intro hfx
      let S : Finset (Finset V) :=
        (BitString.supportEquiv x).powerset.filter fun e ↦ termEval e ≤ f
      have hmem : BitString.supportEquiv x ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, ?_⟩
        rw [termEval_le_iff_apply_indicator hf]
        have heq : (fun i ↦ decide (i ∈ BitString.supportEquiv x)) = x := by
          funext i
          simp
        simpa [heq] using hfx
      obtain ⟨e, heS, hemin⟩ := S.exists_min_image Finset.card ⟨_, hmem⟩
      obtain ⟨hesub, hele⟩ := Finset.mem_filter.mp heS
      have hesub' : e ⊆ BitString.supportEquiv x := Finset.mem_powerset.mp hesub
      refine ⟨e, mem_primeImplicants_iff.mpr ⟨hele, fun e' hssub he'le ↦ ?_⟩, ?_⟩
      · have he'S : e' ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (hssub.subset.trans hesub'), he'le⟩
        exact Nat.not_lt_of_ge (hemin e' he'S) (Finset.card_lt_card hssub)
      · intro i hi
        exact (BitString.mem_supportEquiv x i).mp (hesub' hi)
  · rw [isIrredundantPosDNF_iff_isAntichain]
    intro e₁ he₁ e₂ he₂ hne hsub
    have h1 := mem_primeImplicants_iff.mp he₁
    have h2 := mem_primeImplicants_iff.mp he₂
    exact h2.2 e₁ (hsub.ssubset_of_ne hne) h1.1

/-- Uniqueness of PIDNF (`main.tex:73`): a positive DNF `F` is a PIDNF of a monotone function `f`
if and only if `F = primeImplicants f`. -/
theorem isPIDNF_iff_eq_primeImplicants [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    {f : (V → Bool) → Bool} (hf : Monotone f) :
    IsPIDNF F f ↔ F = primeImplicants f := by
  constructor
  · rintro ⟨hF, hirr⟩
    have hanti := (isIrredundantPosDNF_iff_isAntichain F).mp hirr
    ext e
    rw [mem_primeImplicants_iff, isPrimeImplicant_iff]
    constructor
    · intro heF
      refine ⟨?_, fun e' hssub he'le ↦ ?_⟩
      · intro x
        by_cases hte : termEval e x = true
        · have hfx : f x = true := by
            rw [← hF, evalPosDNF_eq_true_iff]
            exact ⟨e, heF, (termEval_eq_true_iff e x).mp hte⟩
          simp [hte, hfx]
        · simp_all
      · have htrue : f (fun i ↦ decide (i ∈ e')) = true :=
          (termEval_le_iff_apply_indicator hf e').mp he'le
        rw [← hF, evalPosDNF_eq_true_iff] at htrue
        obtain ⟨e₀, he₀F, he₀⟩ := htrue
        have hsub : e₀ ⊆ e' := fun i hi ↦ by simpa using he₀ i hi
        have hsube : e₀ ⊆ e := hsub.trans hssub.subset
        have heq : e₀ = e := hanti.eq he₀F heF hsube
        exact hssub.not_subset (heq ▸ hsub)
    · rintro ⟨hele, hmin⟩
      have htrue : f (fun i ↦ decide (i ∈ e)) = true :=
        (termEval_le_iff_apply_indicator hf e).mp hele
      rw [← hF, evalPosDNF_eq_true_iff] at htrue
      obtain ⟨e₀, he₀F, he₀⟩ := htrue
      have hsub : e₀ ⊆ e := fun i hi ↦ by simpa using he₀ i hi
      by_cases heq : e₀ = e
      · exact heq ▸ he₀F
      · exfalso
        apply hmin e₀ (hsub.ssubset_of_ne heq)
        rw [termEval_le_iff_apply_indicator hf, ← hF, evalPosDNF_eq_true_iff]
        exact ⟨e₀, he₀F, fun i hi ↦ by simp [hi]⟩
  · rintro rfl
    exact isPIDNF_primeImplicants hf

/-- The dual Boolean function `fᵈ(x) = ¬f(x̄)` (`main.tex:75`). -/
def dualFn (f : (V → Bool) → Bool) : (V → Bool) → Bool :=
  fun x ↦ !f (complVec x)

/-- Evaluation of `dualFn`. -/
@[simp]
theorem dualFn_apply (f : (V → Bool) → Bool) (x : V → Bool) :
    dualFn f x = !f (complVec x) := by
  unfold dualFn
  rfl

/-- Double dualization is the identity: `(fᵈ)ᵈ = f`. -/
@[simp]
theorem dualFn_dualFn (f : (V → Bool) → Bool) : dualFn (dualFn f) = f := by
  funext x
  simp [dualFn]

/-- The dual of a positive (monotone) Boolean function is positive (monotone). -/
theorem monotone_dualFn {f : (V → Bool) → Bool} (hf : Monotone f) : Monotone (dualFn f) := by
  intro x y hxy
  have h1 : f (complVec y) ≤ f (complVec x) := hf (antitone_complVec hxy)
  simp only [dualFn_apply]
  cases hy : f (complVec y) <;> cases hx : f (complVec x) <;> simp_all

/-- Two Boolean functions `f` and `g` are *mutually dual* if `f(x) = ¬g(x̄)` for all `x`
(`main.tex:75`). -/
def AreMutuallyDual (f g : (V → Bool) → Bool) : Prop :=
  ∀ x, f x = !g (complVec x)

/-- Characterization of `AreMutuallyDual`. -/
theorem areMutuallyDual_iff (f g : (V → Bool) → Bool) :
    AreMutuallyDual f g ↔ ∀ x, f x = !g (complVec x) :=
  Iff.rfl

/-- Pointwise evaluation of `AreMutuallyDual`. -/
theorem AreMutuallyDual.apply {f g : (V → Bool) → Bool} (h : AreMutuallyDual f g) (x : V → Bool) :
    f x = !g (complVec x) :=
  h x

/-- Mutual duality is symmetric. -/
theorem AreMutuallyDual.symm {f g : (V → Bool) → Bool} (h : AreMutuallyDual f g) :
    AreMutuallyDual g f := by
  intro x
  have hx := h (complVec x)
  rw [complVec_complVec] at hx
  rw [hx, Bool.not_not]

/-- `f` and `g` are mutually dual iff `g = dualFn f`. -/
theorem areMutuallyDual_iff_eq_dualFn (f g : (V → Bool) → Bool) :
    AreMutuallyDual f g ↔ g = dualFn f := by
  constructor
  · intro h
    funext x
    exact h.symm x
  · rintro rfl x
    simp [dualFn]

/-- A Boolean function `f` is *self-dual* if `f(x) = ¬f(x̄)` for all `x` (`main.tex:93,99`). -/
def IsSelfDual (f : (V → Bool) → Bool) : Prop :=
  AreMutuallyDual f f

/-- Characterization of `IsSelfDual`. -/
theorem isSelfDual_iff (f : (V → Bool) → Bool) :
    IsSelfDual f ↔ ∀ x, f x = !f (complVec x) :=
  Iff.rfl

/-- Pointwise evaluation of `IsSelfDual`. -/
theorem IsSelfDual.apply {f : (V → Bool) → Bool} (h : IsSelfDual f) (x : V → Bool) :
    f x = !f (complVec x) :=
  h x

/-- A self-dual function is mutually dual to itself. -/
theorem IsSelfDual.areMutuallyDual {f : (V → Bool) → Bool} (h : IsSelfDual f) :
    AreMutuallyDual f f :=
  h

/-- Bridge to `PaperLib.Combinatorics.Hypergraph.SpernerDuality`: the dual of the positive Boolean
function represented by `F` is represented by `F.transversalDual`. -/
theorem dualFn_evalPosDNF [Fintype V] [DecidableEq V] (F : Finset (Finset V)) :
    dualFn (evalPosDNF F) = evalPosDNF F.transversalDual := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [dualFn_apply, Bool.not_eq_true', evalPosDNF_complVec_eq_false_iff_isTransversal,
    evalPosDNF_eq_true_iff_exists_subset]
  constructor
  · intro htr
    obtain ⟨T, hTsub, hTmin⟩ := Finset.exists_isMinimalTransversal_subset_of_isTransversal htr
    exact ⟨T, Finset.mem_transversalDual_iff.mpr hTmin, hTsub⟩
  · rintro ⟨T, hTmem, hTsub⟩
    exact (Finset.mem_transversalDual_iff.mp hTmem).1.mono hTsub

/-- Two PIDNFs `F` and `G` represent mutually dual positive Boolean functions if and only if
`G = F.transversalDual` (`main.tex:75`, linking to `Finset.transversalDual`). -/
theorem areMutuallyDual_evalPosDNF_iff_transversalDual [Fintype V] [DecidableEq V]
    {F G : Finset (Finset V)} (hG : IsIrredundantPosDNF G) :
    AreMutuallyDual (evalPosDNF F) (evalPosDNF G) ↔ G = F.transversalDual := by
  rw [areMutuallyDual_iff_eq_dualFn, dualFn_evalPosDNF]
  constructor
  · intro heq
    have hGDNF : IsPIDNF G (evalPosDNF F.transversalDual) := ⟨heq, hG⟩
    have hTDNF : IsPIDNF F.transversalDual (evalPosDNF F.transversalDual) :=
      ⟨rfl, (isIrredundantPosDNF_iff_isAntichain _).mpr (Finset.isAntichain_transversalDual F)⟩
    have hmono := monotone_evalPosDNF F.transversalDual
    exact ((isPIDNF_iff_eq_primeImplicants hmono).mp hGDNF).trans
      ((isPIDNF_iff_eq_primeImplicants hmono).mp hTDNF).symm
  · rintro rfl
    rfl

/-- A PIDNF `F` represents a self-dual positive Boolean function if and only if
`F = F.transversalDual`. -/
theorem isSelfDual_evalPosDNF_iff_transversalDual [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} (hF : IsIrredundantPosDNF F) :
    IsSelfDual (evalPosDNF F) ↔ F = F.transversalDual :=
  areMutuallyDual_evalPosDNF_iff_transversalDual hF

end BooleanFunctions

section Hypergraphs

variable {V : Type*} [DecidableEq V]

/-- The active vertex set `V(H) = ⋃_{e ∈ H} e` of a finite hypergraph `H` (`main.tex:161`). -/
@[expose] def vertexSet (H : Finset (Finset V)) : Finset V :=
  H.biUnion id

/-- Membership in `vertexSet H`. -/
theorem mem_vertexSet_iff {H : Finset (Finset V)} {v : V} :
    v ∈ vertexSet H ↔ ∃ e ∈ H, v ∈ e := by
  simp [vertexSet]

/-- The active vertex set of the empty hypergraph is empty. -/
@[simp]
theorem vertexSet_empty : vertexSet (∅ : Finset (Finset V)) = ∅ := by
  simp [vertexSet]

/-- Every hyperedge of `H` is a subset of `vertexSet H`. -/
theorem subset_vertexSet_of_mem {H : Finset (Finset V)} {e : Finset V} (he : e ∈ H) :
    e ⊆ vertexSet H :=
  fun _ hv ↦ mem_vertexSet_iff.mpr ⟨e, he, hv⟩

/-- Monotonicity of `vertexSet` under hypergraph inclusion. -/
theorem vertexSet_mono {H₁ H₂ : Finset (Finset V)} (h : H₁ ⊆ H₂) :
    vertexSet H₁ ⊆ vertexSet H₂ :=
  fun _ hv ↦ let ⟨e, he, hve⟩ := mem_vertexSet_iff.mp hv; mem_vertexSet_iff.mpr ⟨e, h he, hve⟩

/-- Union formula for `vertexSet`. -/
theorem vertexSet_union (H₁ H₂ : Finset (Finset V)) :
    vertexSet (H₁ ∪ H₂) = vertexSet H₁ ∪ vertexSet H₂ := by
  simp [vertexSet, Finset.union_biUnion]

/-- Canonical embedding of a finite hypergraph `H : Finset (Finset V)` as a `Hypergraph V` with
vertex set `V(H) = ⋃_{e ∈ H} e` (zero isolated vertices, `main.tex:161`). -/
def toActiveHypergraph (H : Finset (Finset V)) : Hypergraph V where
  vertexSet := (vertexSet H : Set V)
  edgeSet := {s | ∃ e ∈ H, (e : Set V) = s}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro s ⟨e, he, rfl⟩ x hx
    exact subset_vertexSet_of_mem he hx

/-- The vertex set of `toActiveHypergraph H` is `vertexSet H`. -/
@[simp]
theorem toActiveHypergraph_vertexSet (H : Finset (Finset V)) :
    (toActiveHypergraph H).vertexSet = (vertexSet H : Set V) := by
  unfold toActiveHypergraph
  rfl

/-- Membership in the edge set of `toActiveHypergraph H`. -/
theorem mem_toActiveHypergraph_edgeSet_iff {H : Finset (Finset V)} {s : Set V} :
    s ∈ (toActiveHypergraph H).edgeSet ↔ ∃ e ∈ H, (e : Set V) = s := by
  unfold toActiveHypergraph
  rfl

/-- Coerced finset membership in the edge set of `toActiveHypergraph H`. -/
@[simp]
theorem coe_mem_toActiveHypergraph_edgeSet_iff {H : Finset (Finset V)} {e : Finset V} :
    (e : Set V) ∈ (toActiveHypergraph H).edgeSet ↔ e ∈ H := by
  simp [mem_toActiveHypergraph_edgeSet_iff]

/-- `toActiveHypergraph H` has no isolated vertices (`⋃₀ E(H) = V(H)`, `main.tex:161`). -/
theorem sUnion_toActiveHypergraph_edgeSet (H : Finset (Finset V)) :
    ⋃₀ (toActiveHypergraph H).edgeSet = (toActiveHypergraph H).vertexSet := by
  ext v
  simp only [Set.mem_sUnion, mem_toActiveHypergraph_edgeSet_iff, toActiveHypergraph_vertexSet,
    Finset.mem_coe, mem_vertexSet_iff]
  constructor
  · rintro ⟨s, ⟨e, he, rfl⟩, hvs⟩
    exact ⟨e, he, hvs⟩
  · rintro ⟨e, he, hve⟩
    exact ⟨(e : Set V), ⟨e, he, rfl⟩, hve⟩

/-- Two vertices `u, v ∈ V(H)` are reachable in `toActiveHypergraph H` iff their vertex nodes are
reachable in its bipartite incidence (Levi) graph `(toActiveHypergraph H).leviGraph`
(`main.tex:161-162`). -/
theorem vertReachable_toActiveHypergraph_iff_leviGraph_reachable (H : Finset (Finset V))
    (u v : (toActiveHypergraph H).vertexSet) :
    (toActiveHypergraph H).VertReachable (u : V) (v : V) ↔
      (toActiveHypergraph H).leviGraph.Reachable (Sum.inl u) (Sum.inl v) := by
  let G := toActiveHypergraph H
  constructor
  · intro hreach
    obtain ⟨_, _, hrt⟩ := (Hypergraph.vertReachable_def G u v).mp hreach
    have hstep : ∀ a b : V, Relation.ReflTransGen G.Adj a b →
        ∀ (ha : a ∈ G.vertexSet) (hb : b ∈ G.vertexSet),
          G.leviGraph.Reachable (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩) := by
      intro a b h
      induction h with
      | refl =>
        intro ha _
        exact SimpleGraph.Reachable.refl _
      | @tail b c _ hbc ih =>
        intro ha hc
        obtain ⟨e, heE, hbe, hce⟩ := hbc
        have hb : b ∈ G.vertexSet := G.mem_vertexSet_of_mem_edgeSet heE hbe
        have h1 : G.leviGraph.Adj (Sum.inl ⟨b, hb⟩) (Sum.inr ⟨e, heE⟩) := hbe
        have h2 : G.leviGraph.Adj (Sum.inr ⟨e, heE⟩) (Sum.inl ⟨c, hc⟩) := hce
        exact (ih ha hb).trans ((SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2))
    exact hstep u v hrt u.2 v.2
  · rintro ⟨w⟩
    have hwalk : ∀ (x y : G.vertexSet ⊕ G.edgeSet) (p : G.leviGraph.Walk x y),
        match x, y with
        | Sum.inl a, Sum.inl b => G.VertReachable a.1 b.1
        | Sum.inl a, Sum.inr e => ∀ b ∈ (e : Set V), G.VertReachable a.1 b
        | Sum.inr e, Sum.inl b => ∀ a ∈ (e : Set V), G.VertReachable a b.1
        | Sum.inr e₁, Sum.inr e₂ => ∀ a ∈ (e₁ : Set V), ∀ b ∈ (e₂ : Set V),
          G.VertReachable a b := by
      intro x y p
      induction p with
      | nil =>
        rename_i u'
        cases u' with
        | inl a => exact Hypergraph.VertReachable.refl a.2
        | inr e => intro a ha b hb; exact Hypergraph.VertReachable.of_mem_edgeSet e.2 ha hb
      | @cons x y z hxy _ ih =>
        cases x with
        | inl a =>
          cases y with
          | inl a' => exact False.elim hxy
          | inr e =>
            have hae : a.1 ∈ (e : Set V) := hxy
            cases z with
            | inl b => exact ih a.1 hae
            | inr e₂ => intro b hb; exact ih a.1 hae b hb
        | inr e =>
          cases y with
          | inr e' => exact False.elim hxy
          | inl a' =>
            have ha'e : a'.1 ∈ (e : Set V) := hxy
            cases z with
            | inl b =>
              intro a ha
              exact (Hypergraph.VertReachable.of_mem_edgeSet e.2 ha ha'e).trans ih
            | inr e₂ =>
              intro a ha b hb
              exact (Hypergraph.VertReachable.of_mem_edgeSet e.2 ha ha'e).trans (ih b hb)
    exact hwalk (Sum.inl u) (Sum.inl v) w

/-- Natural bijection between the connected components of `toActiveHypergraph H` and the connected
components of its bipartite Levi graph when `∅ ∉ H` (`main.tex:162`). -/
noncomputable def componentsEquivLeviConnectedComponent (H : Finset (Finset V))
    (hne : ∅ ∉ H) :
    (toActiveHypergraph H).components ≃ (toActiveHypergraph H).leviGraph.ConnectedComponent := by
  classical
  let G := toActiveHypergraph H
  have hEdgeNonempty : ∀ e : G.edgeSet, (e : Set V).Nonempty := by
    rintro ⟨s, e, heH, rfl⟩
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have heEmpty : e = ∅ := Finset.coe_eq_empty.mp hemp
    exact hne (heEmpty ▸ heH)
  refine Equiv.ofBijective
    (fun C : G.components ↦
      let u := (Hypergraph.nonempty_of_mem_components C.2).some
      have hu : u ∈ G.vertexSet :=
        Hypergraph.subset_vertexSet_of_mem_components C.2
          (Hypergraph.nonempty_of_mem_components C.2).some_mem
      G.leviGraph.connectedComponentMk (Sum.inl ⟨u, hu⟩))
    ⟨?_, ?_⟩
  · intro C₁ C₂ heq
    have hu₁_mem := (Hypergraph.nonempty_of_mem_components C₁.2).some_mem
    have hu₂_mem := (Hypergraph.nonempty_of_mem_components C₂.2).some_mem
    set u₁ := (Hypergraph.nonempty_of_mem_components C₁.2).some
    set u₂ := (Hypergraph.nonempty_of_mem_components C₂.2).some
    have hu₁ : u₁ ∈ G.vertexSet := Hypergraph.subset_vertexSet_of_mem_components C₁.2 hu₁_mem
    have hu₂ : u₂ ∈ G.vertexSet := Hypergraph.subset_vertexSet_of_mem_components C₂.2 hu₂_mem
    have hreach : G.leviGraph.Reachable (Sum.inl ⟨u₁, hu₁⟩) (Sum.inl ⟨u₂, hu₂⟩) :=
      SimpleGraph.ConnectedComponent.exact heq
    have hvreach : G.VertReachable u₁ u₂ :=
      (vertReachable_toActiveHypergraph_iff_leviGraph_reachable H ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩).mpr hreach
    apply Subtype.ext
    rw [← Hypergraph.componentOf_eq_of_mem_components C₁.2 hu₁_mem,
      ← Hypergraph.componentOf_eq_of_mem_components C₂.2 hu₂_mem]
    exact (Hypergraph.componentOf_eq_componentOf_iff hu₁).mpr hvreach
  · intro K
    refine SimpleGraph.ConnectedComponent.ind (fun x ↦ ?_) K
    cases x with
    | inl v =>
      let C : G.components := ⟨G.componentOf v.1, Hypergraph.componentOf_mem_components v.2⟩
      refine ⟨C, ?_⟩
      have hu_mem := (Hypergraph.nonempty_of_mem_components C.2).some_mem
      set u := (Hypergraph.nonempty_of_mem_components C.2).some
      have hu : u ∈ G.vertexSet := Hypergraph.subset_vertexSet_of_mem_components C.2 hu_mem
      have hreach_vu : G.VertReachable v.1 u := (Hypergraph.mem_componentOf_iff).mp hu_mem
      have hreach_uv : G.VertReachable u v.1 := hreach_vu.symm
      exact SimpleGraph.ConnectedComponent.sound
        ((vertReachable_toActiveHypergraph_iff_leviGraph_reachable H ⟨u, hu⟩ v).mp hreach_uv)
    | inr e =>
      obtain ⟨v, hve⟩ := hEdgeNonempty e
      have hv : v ∈ G.vertexSet := G.mem_vertexSet_of_mem_edgeSet e.2 hve
      let C : G.components := ⟨G.componentOf v, Hypergraph.componentOf_mem_components hv⟩
      refine ⟨C, ?_⟩
      have hu_mem := (Hypergraph.nonempty_of_mem_components C.2).some_mem
      set u := (Hypergraph.nonempty_of_mem_components C.2).some
      have hu : u ∈ G.vertexSet := Hypergraph.subset_vertexSet_of_mem_components C.2 hu_mem
      have hreach_uv : G.VertReachable u v :=
        ((Hypergraph.mem_componentOf_iff).mp hu_mem).symm
      have h1 : G.leviGraph.Reachable (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩) :=
        (vertReachable_toActiveHypergraph_iff_leviGraph_reachable H ⟨u, hu⟩ ⟨v, hv⟩).mp hreach_uv
      have h2 : G.leviGraph.Adj (Sum.inl ⟨v, hv⟩) (Sum.inr e) := hve
      exact SimpleGraph.ConnectedComponent.sound (h1.trans (SimpleGraph.Adj.reachable h2))

/-- A finite hypergraph `H` with nonempty hyperedges is connected if and only if its bipartite
Levi graph is connected (`main.tex:162`). -/
theorem isConnected_toActiveHypergraph_iff_leviGraph_connected (H : Finset (Finset V))
    (hne : ∅ ∉ H) :
    (toActiveHypergraph H).IsConnected ↔ (toActiveHypergraph H).leviGraph.Connected := by
  let G := toActiveHypergraph H
  constructor
  · intro hconn
    obtain ⟨⟨v, hv⟩, hall⟩ := (Hypergraph.isConnected_def G).mp hconn
    have hnonempty : Nonempty (G.vertexSet ⊕ G.edgeSet) := ⟨Sum.inl ⟨v, hv⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    have hToV : ∀ z : G.vertexSet ⊕ G.edgeSet, G.leviGraph.Reachable (Sum.inl ⟨v, hv⟩) z := by
      intro z
      cases z with
      | inl w =>
        exact (vertReachable_toActiveHypergraph_iff_leviGraph_reachable H ⟨v, hv⟩ w).mp
          (hall hv w.2)
      | inr e =>
        obtain ⟨e', he'H, he'eq⟩ := e.2
        have he'ne : e'.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hne (h0 ▸ he'H)
        obtain ⟨w, hwe'⟩ := he'ne
        have hw : w ∈ G.vertexSet := subset_vertexSet_of_mem he'H hwe'
        have h1 : G.leviGraph.Reachable (Sum.inl ⟨v, hv⟩) (Sum.inl ⟨w, hw⟩) :=
          (vertReachable_toActiveHypergraph_iff_leviGraph_reachable H ⟨v, hv⟩ ⟨w, hw⟩).mp
            (hall hv hw)
        have h2 : G.leviGraph.Adj (Sum.inl ⟨w, hw⟩) (Sum.inr e) := by
          change w ∈ (e : Set V)
          rw [← he'eq]
          exact hwe'
        exact h1.trans (SimpleGraph.Adj.reachable h2)
    exact (hToV x).symm.trans (hToV y)
  · intro hconn
    rw [Hypergraph.isConnected_def]
    refine ⟨?_, fun u hu v hv ↦ ?_⟩
    · obtain ⟨x⟩ := hconn.nonempty
      cases x with
      | inl v => exact ⟨v.1, v.2⟩
      | inr e =>
        obtain ⟨e', he'H, _⟩ := e.2
        have he'ne : e'.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hne (h0 ▸ he'H)
        obtain ⟨w, hwe'⟩ := he'ne
        exact ⟨w, subset_vertexSet_of_mem he'H hwe'⟩
    · exact (vertReachable_toActiveHypergraph_iff_leviGraph_reachable H ⟨u, hu⟩ ⟨v, hv⟩).mpr
        (hconn (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩))

/-- Vertex removal `H - p = {e \ p | e ∈ H}` (`main.tex:164`). -/
@[expose] def removeVertices (H : Finset (Finset V)) (p : Finset V) : Finset (Finset V) :=
  H.image (· \ p)

/-- Membership in `removeVertices H p`. -/
theorem mem_removeVertices_iff {H : Finset (Finset V)} {p f : Finset V} :
    f ∈ removeVertices H p ↔ ∃ e ∈ H, e \ p = f := by
  simp [removeVertices]

/-- Removing vertices `p` reduces the active vertex set by exactly `p`:
`V(H - p) = V(H) \ p`. -/
theorem vertexSet_removeVertices (H : Finset (Finset V)) (p : Finset V) :
    vertexSet (removeVertices H p) = vertexSet H \ p := by
  ext v
  simp only [mem_vertexSet_iff, mem_removeVertices_iff, Finset.mem_sdiff]
  constructor
  · rintro ⟨f, ⟨e, he, rfl⟩, hvf⟩
    obtain ⟨hve, hvp⟩ := Finset.mem_sdiff.mp hvf
    exact ⟨⟨e, he, hve⟩, hvp⟩
  · rintro ⟨⟨e, he, hve⟩, hvp⟩
    exact ⟨e \ p, ⟨e, he, rfl⟩, Finset.mem_sdiff.mpr ⟨hve, hvp⟩⟩

/-- Cardinality of `H - p` is always at most `|H|`. -/
theorem card_removeVertices_le (H : Finset (Finset V)) (p : Finset V) :
    (removeVertices H p).card ≤ H.card :=
  Finset.card_image_le

/-- Cardinality of `H - p` equals `|H|` whenever `· \ p` is injective on `H`. -/
theorem card_removeVertices_eq_of_injOn {H : Finset (Finset V)} {p : Finset V}
    (hinj : Set.InjOn (· \ p) (H : Set (Finset V))) :
    (removeVertices H p).card = H.card :=
  Finset.card_image_of_injOn hinj

/-- The neighborhood `N_H(s) = {e ∈ H | e ∩ s ≠ ∅}` of a vertex set `s` in `H` (`main.tex:171`). -/
@[expose] def edgeNeighborhood (H : Finset (Finset V)) (s : Finset V) : Finset (Finset V) :=
  H.filter fun e ↦ (e ∩ s).Nonempty

/-- Membership in `edgeNeighborhood H s`. -/
theorem mem_edgeNeighborhood_iff {H : Finset (Finset V)} {s e : Finset V} :
    e ∈ edgeNeighborhood H s ↔ e ∈ H ∧ (e ∩ s).Nonempty := by
  simp [edgeNeighborhood]

/-- `edgeNeighborhood H s` is always a subset of `H`. -/
theorem edgeNeighborhood_subset (H : Finset (Finset V)) (s : Finset V) :
    edgeNeighborhood H s ⊆ H :=
  Finset.filter_subset _ _

/-- `edgeNeighborhood H t = H` if and only if `t` is a transversal of `H` (`main.tex:172`). -/
theorem edgeNeighborhood_eq_self_iff_isTransversal (H : Finset (Finset V)) (t : Finset V) :
    edgeNeighborhood H t = H ↔ H.IsTransversal t := by
  rw [Finset.isTransversal_iff]
  constructor
  · intro heq e he
    have hmem : e ∈ edgeNeighborhood H t := heq.symm ▸ he
    rw [Finset.inter_comm]
    exact (mem_edgeNeighborhood_iff.mp hmem).2
  · intro htr
    ext e
    rw [mem_edgeNeighborhood_iff]
    exact ⟨And.left, fun he ↦ ⟨he, by rw [Finset.inter_comm]; exact htr e he⟩⟩

/-- The set `hit_H = {t ⊆ V(H) | N_H(t) = H}` of all hitting sets of a hypergraph `H`
(`main.tex:173`). -/
@[expose] def hittingSets (H : Finset (Finset V)) : Finset (Finset V) :=
  (vertexSet H).powerset.filter fun t ↦ edgeNeighborhood H t = H

/-- Membership in `hittingSets H` (`main.tex:173`). -/
theorem mem_hittingSets_iff {H : Finset (Finset V)} {t : Finset V} :
    t ∈ hittingSets H ↔ t ⊆ vertexSet H ∧ edgeNeighborhood H t = H := by
  simp [hittingSets]

/-- Bridge to `Finset.IsTransversal`: `t ∈ hittingSets H` iff `t ⊆ V(H)` and `H.IsTransversal t`. -/
theorem mem_hittingSets_iff_isTransversal {H : Finset (Finset V)} {t : Finset V} :
    t ∈ hittingSets H ↔ t ⊆ vertexSet H ∧ H.IsTransversal t := by
  rw [mem_hittingSets_iff, edgeNeighborhood_eq_self_iff_isTransversal]

/-- When `H = ∅`, `hit_∅ = {∅}` (`main.tex:173`). -/
@[simp]
theorem hittingSets_empty : hittingSets (∅ : Finset (Finset V)) = {∅} := by
  ext t
  simp [mem_hittingSets_iff_isTransversal, Finset.isTransversal_iff]

/-- When `H = ∅`, `|hit_∅| = 1` (`main.tex:173`). -/
theorem card_hittingSets_empty : (hittingSets (∅ : Finset (Finset V))).card = 1 := by
  simp

/-- If `∅ ∈ H`, then `H` has no hitting sets (`hit_H = ∅`). -/
theorem hittingSets_eq_empty_of_empty_mem {H : Finset (Finset V)} (hemp : ∅ ∈ H) :
    hittingSets H = ∅ := by
  ext t
  simp only [mem_hittingSets_iff_isTransversal, Finset.isTransversal_iff, Finset.notMem_empty,
    iff_false, not_and]
  intro _ htr
  obtain ⟨x, hx⟩ := htr ∅ hemp
  simp at hx

/-- The filtered family `hit_H(e, s) = {t ∈ hit_H | t ∩ e = s}` (`main.tex:187`). -/
@[expose] def hittingSetsWithInter (H : Finset (Finset V)) (e s : Finset V) : Finset (Finset V) :=
  (hittingSets H).filter fun t ↦ t ∩ e = s

/-- Membership in `hittingSetsWithInter H e s`. -/
theorem mem_hittingSetsWithInter_iff {H : Finset (Finset V)} {e s t : Finset V} :
    t ∈ hittingSetsWithInter H e s ↔ t ∈ hittingSets H ∧ t ∩ e = s := by
  simp [hittingSetsWithInter]

end Hypergraphs

end Papers.arxiv_2505_09642
