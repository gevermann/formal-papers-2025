module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.EquilibriumProps
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prenex DNF Formulas, Minimal Explicit Proofs, and the NFCE PSPACE-Hardness Game `G_Φ`

Formalization of Sections `sec:lower bound PSPACE` (Subsections 1-2) of the paper:

* `PrenexDNF`: alternating prenex DNF formulas
  `∃ x_0 ∀ y_0 … ∃ x_{n-1} ∀ y_{n-1}, ⋁_k ⋀_{l ∈ t_k} l`, with `encPrenexDNF`.
* `PrenexDNF.IsExplicitProof`, `PrenexDNF.IsMinimalExplicitProof`, `prop_minimalproof`
  (`prop:minimalproof`), and `rem_minExpProofSubtree` (`rem:minExpProofSubtree`).
* Construction of the `(n + 2)`-player stochastic game `nfceHardGame Φ` (`G_Φ`) in a 6-layer
  flat topological layout with closed-form node indexing, its validity (`nfceHardGame_valid`),
  and Remark `r:allreachable` (`r_allreachable`).
-/

public section

namespace Papers.arxiv_2507_11509

open Turing.MultiTapeTM Cslib.GameTheory Finset

/-! ### Alternating Prenex DNF Formulas and Minimal Explicit Proofs -/

/-- An alternating prenex DNF formula `∃ x_0 ∀ y_0 … ∃ x_{n-1} ∀ y_{n-1} ⋁_{t ∈ terms} ⋀_{l ∈ t} l`
over variables `{0, …, 2 * n - 1}` where `2 * i` is existential (`x_i`) and `2 * i + 1` is
universal (`y_i`). -/
@[ext]
structure PrenexDNF where
  /-- Number of alternating `(∃, ∀)` quantifier rounds `n`. -/
  numRounds : ℕ
  /-- Disjunctive normal form terms; each term is a conjunction of literals `(var, polarity)`. -/
  terms : List (List (ℕ × Bool))
  deriving DecidableEq

/-- Encoding of `PrenexDNF`: unary number of rounds followed by the list of DNF terms. -/
enc_structure encPrenexDNF : PrenexDNF where
  numRounds : encUnary, terms : (encList (encList (encPair encUnary encBool)))

/-- Well-formedness of a `PrenexDNF` instance: at least one round, at least one term, and every
literal variable is `< 2 * numRounds`. -/
@[expose] def PrenexDNF.WellFormed (Φ : PrenexDNF) : Prop :=
  0 < Φ.numRounds ∧ Φ.terms ≠ [] ∧
  ∀ t ∈ Φ.terms, ∀ l ∈ t, l.1 < 2 * Φ.numRounds

/-- Whether assignment `θ : ℕ → Bool` satisfies a conjunctive term `t`. -/
@[expose] def dnfTermSat (θ : ℕ → Bool) (t : List (ℕ × Bool)) : Prop :=
  ∀ l ∈ t, θ l.1 = l.2

/-- Whether assignment `θ : ℕ → Bool` satisfies a DNF `terms`. -/
@[expose] def dnfSat (θ : ℕ → Bool) (terms : List (List (ℕ × Bool))) : Prop :=
  ∃ t ∈ terms, dnfTermSat θ t

/-- Recursive truth evaluation of `Φ` starting from quantifier round `k` under partial assignment
`θ`. -/
@[expose] def PrenexDNF.evalFrom (Φ : PrenexDNF) (k : ℕ) (θ : ℕ → Bool) : Prop :=
  if h : k < Φ.numRounds then
    ∃ bx : Bool, ∀ by_ : Bool,
      Φ.evalFrom (k + 1) (Function.update (Function.update θ (2 * k) bx) (2 * k + 1) by_)
  else
    dnfSat θ Φ.terms
termination_by Φ.numRounds - k

/-- Truth of the closed prenex DNF formula `Φ`. -/
@[expose] def PrenexDNF.IsTrue (Φ : PrenexDNF) : Prop :=
  Φ.evalFrom 0 (fun _ => false)

/-- Extend a finite assignment `Fin (2 * n) → Bool` to `ℕ → Bool` by `false` outside bounds. -/
@[expose] def extendAssign {n : ℕ} (θ : Fin (2 * n) → Bool) (z : ℕ) : Bool :=
  if h : z < 2 * n then θ ⟨z, h⟩ else false

/-- Two assignments agree on all variables `< m`. -/
@[expose] def assignAgreeBelow {n : ℕ} (m : ℕ) (θ₁ θ₂ : Fin (2 * n) → Bool) : Prop :=
  ∀ z : Fin (2 * n), z.1 < m → θ₁ z = θ₂ z

/-- Decidability of prefix agreement between finite Boolean assignments. -/
instance instDecidableAssignAgreeBelow {n : ℕ} (m : ℕ) (θ₁ θ₂ : Fin (2 * n) → Bool) :
    Decidable (assignAgreeBelow m θ₁ θ₂) := by
  unfold assignAgreeBelow
  infer_instance

/-- An **explicit proof** of `Φ`: a nonempty set `P` of leaves of the assignment tree `Γ`
satisfying the DNF matrix such that every universal node `y_i` in `Γ_P` has both children (`true`
and `false`) in `Γ_P`. -/
@[expose] def PrenexDNF.IsExplicitProof (Φ : PrenexDNF)
    (P : Finset (Fin (2 * Φ.numRounds) → Bool)) : Prop :=
  P.Nonempty ∧
  (∀ θ ∈ P, dnfSat (extendAssign θ) Φ.terms) ∧
  (∀ θ ∈ P, ∀ i : Fin Φ.numRounds,
    ∃ θ' ∈ P, assignAgreeBelow (2 * i.1 + 1) θ' θ ∧
      θ' ⟨2 * i.1 + 1, by omega⟩ = !θ ⟨2 * i.1 + 1, by omega⟩)

/-- A **minimal explicit proof** of `Φ`: an explicit proof in which every existential node `x_i` in
`Γ_P` has a unique child in `Γ_P`. -/
@[expose] def PrenexDNF.IsMinimalExplicitProof (Φ : PrenexDNF)
    (P : Finset (Fin (2 * Φ.numRounds) → Bool)) : Prop :=
  Φ.IsExplicitProof P ∧
  ∀ θ ∈ P, ∀ θ' ∈ P, ∀ i : Fin Φ.numRounds,
    assignAgreeBelow (2 * i.1) θ' θ →
    θ' ⟨2 * i.1, by omega⟩ = θ ⟨2 * i.1, by omega⟩

private theorem evalFrom_congr {Φ : PrenexDNF} (hwf : Φ.WellFormed) {k : ℕ}
    {θ₁ θ₂ : ℕ → Bool} (hagree : ∀ z < 2 * k, θ₁ z = θ₂ z) :
    Φ.evalFrom k θ₁ ↔ Φ.evalFrom k θ₂ := by
  induction hd : Φ.numRounds - k generalizing k θ₁ θ₂ with
  | zero =>
    have hge : ¬ k < Φ.numRounds := by omega
    unfold PrenexDNF.evalFrom
    simp only [hge, ↓reduceDIte]
    refine exists_congr fun t => and_congr_right fun ht =>
      forall₂_congr fun l hl => ?_
    have hlt := hwf.2.2 t ht l hl
    rw [hagree l.1 (by omega)]
  | succ d ih =>
    have hlt : k < Φ.numRounds := by omega
    conv_lhs => unfold PrenexDNF.evalFrom
    conv_rhs => unfold PrenexDNF.evalFrom
    simp only [hlt, ↓reduceDIte]
    refine exists_congr fun bx => forall_congr' fun by_ => ?_
    refine ih ?_ (by omega)
    intro z hz
    simp only [Function.update_apply]
    split_ifs with h1 h2
    · rfl
    · rfl
    · exact hagree z (by omega)

/-- Any explicit proof witnesses that `Φ` is true. -/
theorem PrenexDNF.isTrue_of_isExplicitProof {Φ : PrenexDNF} (hwf : Φ.WellFormed)
    {P : Finset (Fin (2 * Φ.numRounds) → Bool)} (hP : Φ.IsExplicitProof P) :
    Φ.IsTrue := by
  have haux : ∀ d k (θ₀ : Fin (2 * Φ.numRounds) → Bool),
      Φ.numRounds - k = d → θ₀ ∈ P → Φ.evalFrom k (extendAssign θ₀) := by
    intro d
    induction d with
    | zero =>
      intro k θ₀ hd hθ₀
      have hge : ¬ k < Φ.numRounds := by omega
      unfold PrenexDNF.evalFrom
      simp only [hge, ↓reduceDIte]
      exact hP.2.1 θ₀ hθ₀
    | succ d ih =>
      intro k θ₀ hd hθ₀
      have hlt : k < Φ.numRounds := by omega
      rw [PrenexDNF.evalFrom]
      simp only [hlt, ↓reduceDIte]
      refine ⟨θ₀ ⟨2 * k, by omega⟩, fun by_ => ?_⟩
      by_cases hb : by_ = θ₀ ⟨2 * k + 1, by omega⟩
      · have hcongr : ∀ z < 2 * (k + 1),
            (Function.update (Function.update (extendAssign θ₀) (2 * k)
              (θ₀ ⟨2 * k, by omega⟩)) (2 * k + 1) by_) z = extendAssign θ₀ z := by
          intro z hz
          simp only [Function.update_apply, extendAssign]
          by_cases h1 : z = 2 * k + 1
          · subst h1; simp [show 2 * k + 1 < 2 * Φ.numRounds by omega, hb]
          · by_cases h2 : z = 2 * k
            · subst h2; simp [show 2 * k < 2 * Φ.numRounds by omega]
            · simp [h1, h2]
        exact (evalFrom_congr hwf hcongr).mpr (ih (k + 1) θ₀ (by omega) hθ₀)
      · obtain ⟨θ₁, hθ₁, hagree, hflip⟩ := hP.2.2 θ₀ hθ₀ ⟨k, hlt⟩
        have hby_eq : by_ = θ₁ ⟨2 * k + 1, by omega⟩ := by
          rw [hflip]
          cases h1 : by_ <;> cases h2 : θ₀ ⟨2 * k + 1, by omega⟩ <;> simp_all
        have hcongr : ∀ z < 2 * (k + 1),
            (Function.update (Function.update (extendAssign θ₀) (2 * k)
              (θ₀ ⟨2 * k, by omega⟩)) (2 * k + 1) by_) z = extendAssign θ₁ z := by
          intro z hz
          simp only [Function.update_apply, extendAssign]
          by_cases h1 : z = 2 * k + 1
          · subst h1; simp [show 2 * k + 1 < 2 * Φ.numRounds by omega, hby_eq]
          · by_cases h2 : z = 2 * k
            · subst h2
              simp only [h1, ↓reduceIte, show 2 * k < 2 * Φ.numRounds by omega, ↓reduceDIte]
              exact (hagree ⟨2 * k, by omega⟩ (show 2 * k < 2 * k + 1 by omega)).symm
            · simp only [h1, h2, ↓reduceIte, show z < 2 * Φ.numRounds by omega, ↓reduceDIte]
              exact (hagree ⟨z, by omega⟩ (show z < 2 * k + 1 by omega)).symm
        exact (evalFrom_congr hwf hcongr).mpr (ih (k + 1) θ₁ (by omega) hθ₁)
  obtain ⟨θ₀, hθ₀⟩ := hP.1
  unfold PrenexDNF.IsTrue
  exact (evalFrom_congr hwf (fun _ h => by omega)).mpr (haux Φ.numRounds 0 θ₀ (by omega) hθ₀)

/-- Build a minimal explicit proof from a winning Skolem strategy for `Φ.IsTrue`. -/
theorem PrenexDNF.exists_isMinimalExplicitProof_of_isTrue {Φ : PrenexDNF} (hwf : Φ.WellFormed)
    (htrue : Φ.IsTrue) : ∃ P, Φ.IsMinimalExplicitProof P := by
  classical
  have hbuild : ∀ d k (θ : ℕ → Bool), Φ.numRounds - k = d → Φ.evalFrom k θ →
      ∃ P : Finset (Fin (2 * Φ.numRounds) → Bool),
        P.Nonempty ∧
        (∀ α ∈ P, ∀ z : Fin (2 * Φ.numRounds), z.1 < 2 * k → α z = θ z.1) ∧
        (∀ α ∈ P, dnfSat (extendAssign α) Φ.terms) ∧
        (∀ α ∈ P, ∀ i : Fin Φ.numRounds, k ≤ i.1 →
          ∃ α' ∈ P, assignAgreeBelow (2 * i.1 + 1) α' α ∧
            α' ⟨2 * i.1 + 1, by omega⟩ = !α ⟨2 * i.1 + 1, by omega⟩) ∧
        (∀ α ∈ P, ∀ α' ∈ P, ∀ i : Fin Φ.numRounds, k ≤ i.1 →
          assignAgreeBelow (2 * i.1) α' α →
          α' ⟨2 * i.1, by omega⟩ = α ⟨2 * i.1, by omega⟩) := by
    intro d
    induction d with
    | zero =>
      intro k θ hd hev
      have hge : ¬ k < Φ.numRounds := by omega
      unfold PrenexDNF.evalFrom at hev
      simp only [hge, ↓reduceDIte] at hev
      let α : Fin (2 * Φ.numRounds) → Bool := fun z => θ z.1
      refine ⟨{α}, Finset.singleton_nonempty α, ?_, ?_, ?_, ?_⟩
      · intro a ha z _
        rw [Finset.mem_singleton.mp ha]
      · intro a ha
        rw [Finset.mem_singleton.mp ha]
        obtain ⟨t, ht, hsat⟩ := hev
        refine ⟨t, ht, fun l hl => ?_⟩
        have hlt := hwf.2.2 t ht l hl
        simp only [extendAssign, hlt, ↓reduceDIte, α]
        exact hsat l hl
      · intro _ _ i hi; omega
      · intro _ _ _ _ i hi; omega
    | succ d ih =>
      intro k θ hd hev
      have hlt : k < Φ.numRounds := by omega
      rw [PrenexDNF.evalFrom] at hev
      simp only [hlt, ↓reduceDIte] at hev
      obtain ⟨bx, hbx⟩ := hev
      obtain ⟨P₀, hne₀, hpre₀, hsat₀, huniv₀, hex₀⟩ :=
        ih (k + 1) (Function.update (Function.update θ (2 * k) bx) (2 * k + 1) false)
          (by omega) (hbx false)
      obtain ⟨P₁, hne₁, hpre₁, hsat₁, huniv₁, hex₁⟩ :=
        ih (k + 1) (Function.update (Function.update θ (2 * k) bx) (2 * k + 1) true)
          (by omega) (hbx true)
      have hmem_bit₀ : ∀ α ∈ P₀, α ⟨2 * k, by omega⟩ = bx ∧ α ⟨2 * k + 1, by omega⟩ = false := by
        intro α hα
        have h1 := hpre₀ α hα ⟨2 * k, by omega⟩ (show 2 * k < 2 * (k + 1) by omega)
        have h2 := hpre₀ α hα ⟨2 * k + 1, by omega⟩ (show 2 * k + 1 < 2 * (k + 1) by omega)
        simp only [Function.update_apply, show (2 * k : ℕ) ≠ 2 * k + 1 by omega,
          ↓reduceIte] at h1 h2
        exact ⟨h1, h2⟩
      have hmem_bit₁ : ∀ α ∈ P₁, α ⟨2 * k, by omega⟩ = bx ∧ α ⟨2 * k + 1, by omega⟩ = true := by
        intro α hα
        have h1 := hpre₁ α hα ⟨2 * k, by omega⟩ (show 2 * k < 2 * (k + 1) by omega)
        have h2 := hpre₁ α hα ⟨2 * k + 1, by omega⟩ (show 2 * k + 1 < 2 * (k + 1) by omega)
        simp only [Function.update_apply, show (2 * k : ℕ) ≠ 2 * k + 1 by omega,
          ↓reduceIte] at h1 h2
        exact ⟨h1, h2⟩
      refine ⟨P₀ ∪ P₁, hne₀.mono Finset.subset_union_left, ?_, ?_, ?_, ?_⟩
      · intro α hα z hz
        rcases Finset.mem_union.mp hα with h0 | h1
        · have h := hpre₀ α h0 z (by omega)
          simp only [Function.update_apply, show z.1 ≠ 2 * k + 1 by omega,
            show z.1 ≠ 2 * k by omega, ↓reduceIte] at h
          exact h
        · have h := hpre₁ α h1 z (by omega)
          simp only [Function.update_apply, show z.1 ≠ 2 * k + 1 by omega,
            show z.1 ≠ 2 * k by omega, ↓reduceIte] at h
          exact h
      · intro α hα
        rcases Finset.mem_union.mp hα with h0 | h1
        · exact hsat₀ α h0
        · exact hsat₁ α h1
      · intro α hα i hi
        by_cases hik : i.1 = k
        · rcases Finset.mem_union.mp hα with h0 | h1
          · obtain ⟨α', hα'⟩ := hne₁
            refine ⟨α', Finset.mem_union_right _ hα', ?_, ?_⟩
            · intro z hz
              have hz' : z.1 < 2 * k + 1 := by omega
              have h1' := hpre₁ α' hα' z (by omega)
              have h0' := hpre₀ α h0 z (by omega)
              simp only [Function.update_apply, show z.1 ≠ 2 * k + 1 by omega,
                ↓reduceIte] at h1' h0'
              rw [h1', h0']
            · have hIdx : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * Φ.numRounds)) =
                  ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hIdx, (hmem_bit₁ α' hα').2, (hmem_bit₀ α h0).2]; rfl
          · obtain ⟨α', hα'⟩ := hne₀
            refine ⟨α', Finset.mem_union_left _ hα', ?_, ?_⟩
            · intro z hz
              have hz' : z.1 < 2 * k + 1 := by omega
              have h0' := hpre₀ α' hα' z (by omega)
              have h1' := hpre₁ α h1 z (by omega)
              simp only [Function.update_apply, show z.1 ≠ 2 * k + 1 by omega,
                ↓reduceIte] at h0' h1'
              rw [h0', h1']
            · have hIdx : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * Φ.numRounds)) =
                  ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hIdx, (hmem_bit₀ α' hα').2, (hmem_bit₁ α h1).2]; rfl
        · rcases Finset.mem_union.mp hα with h0 | h1
          · obtain ⟨α', hα', hag, hfl⟩ := huniv₀ α h0 i (by omega)
            exact ⟨α', Finset.mem_union_left _ hα', hag, hfl⟩
          · obtain ⟨α', hα', hag, hfl⟩ := huniv₁ α h1 i (by omega)
            exact ⟨α', Finset.mem_union_right _ hα', hag, hfl⟩
      · intro α hα α' hα' i hi hag
        by_cases hik : i.1 = k
        · have hIdx : (⟨2 * i.1, by omega⟩ : Fin (2 * Φ.numRounds)) = ⟨2 * k, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hIdx]
          have h1 : α ⟨2 * k, by omega⟩ = bx :=
            (Finset.mem_union.mp hα).elim (fun h => (hmem_bit₀ α h).1) (fun h => (hmem_bit₁ α h).1)
          have h2 : α' ⟨2 * k, by omega⟩ = bx :=
            (Finset.mem_union.mp hα').elim
              (fun h => (hmem_bit₀ α' h).1) (fun h => (hmem_bit₁ α' h).1)
          rw [h1, h2]
        · have hagree_y : α' ⟨2 * k + 1, by omega⟩ = α ⟨2 * k + 1, by omega⟩ :=
            hag ⟨2 * k + 1, by omega⟩ (show 2 * k + 1 < 2 * i.1 by omega)
          rcases Finset.mem_union.mp hα with h0 | h1 <;>
            rcases Finset.mem_union.mp hα' with h0' | h1'
          · exact hex₀ α h0 α' h0' i (by omega) hag
          · exfalso
            rw [(hmem_bit₁ α' h1').2, (hmem_bit₀ α h0).2] at hagree_y
            cases hagree_y
          · exfalso
            rw [(hmem_bit₀ α' h0').2, (hmem_bit₁ α h1).2] at hagree_y
            cases hagree_y
          · exact hex₁ α h1 α' h1' i (by omega) hag
  obtain ⟨P, hne, _, hsat, huniv, hex⟩ := hbuild Φ.numRounds 0 (fun _ => false) (by omega) htrue
  exact ⟨P, ⟨hne, hsat, fun α hα i => huniv α hα i (Nat.zero_le _)⟩,
    fun α hα α' hα' i hag => hex α hα α' hα' i (Nat.zero_le _) hag⟩

/-- **Lemma (`prop:minimalproof`)**: A well-formed prenex DNF formula `Φ` is true if and only if it
admits a minimal explicit proof `P`. -/
theorem prop_minimalproof {Φ : PrenexDNF} (hwf : Φ.WellFormed) :
    Φ.IsTrue ↔ ∃ P, Φ.IsMinimalExplicitProof P :=
  ⟨Φ.exists_isMinimalExplicitProof_of_isTrue hwf,
   fun ⟨_, hP⟩ => Φ.isTrue_of_isExplicitProof hwf hP.1⟩

/-- **Remark (`rem:minExpProofSubtree`)**: In any minimal explicit proof `P` of `Φ`, for every
universal variable `y_i` and every `θ₀ ∈ P`, the subtrees `Γ_{v → false}` and `Γ_{v → true}` each
contain exactly `2 ^ (Φ.numRounds - 1 - i.1)` leaves of `P` (and `P.card = 2 ^ Φ.numRounds`). -/
theorem rem_minExpProofSubtree {Φ : PrenexDNF}
    {P : Finset (Fin (2 * Φ.numRounds) → Bool)} (hP : Φ.IsMinimalExplicitProof P) :
    P.card = 2 ^ Φ.numRounds ∧
    ∀ (i : Fin Φ.numRounds) (θ₀ : Fin (2 * Φ.numRounds) → Bool), θ₀ ∈ P → ∀ b : Bool,
      (P.filter fun θ => assignAgreeBelow (2 * i.1 + 1) θ θ₀ ∧
        θ ⟨2 * i.1 + 1, by omega⟩ = b).card = 2 ^ (Φ.numRounds - 1 - i.1) := by
  classical
  have hcount : ∀ d k (hk : k ≤ Φ.numRounds) (θ₀ : Fin (2 * Φ.numRounds) → Bool),
      Φ.numRounds - k = d → θ₀ ∈ P →
      (P.filter fun θ => assignAgreeBelow (2 * k) θ θ₀).card = 2 ^ d := by
    intro d
    induction d with
    | zero =>
      intro k hk θ₀ hd hθ₀
      have hkeq : k = Φ.numRounds := by omega
      subst hkeq
      have hfilt : P.filter (fun θ => assignAgreeBelow (2 * Φ.numRounds) θ θ₀) = {θ₀} := by
        ext θ
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hag⟩
          funext z
          exact hag z z.2
        · rintro rfl
          exact ⟨hθ₀, fun _ _ => rfl⟩
      rw [hfilt, Finset.card_singleton, pow_zero]
    | succ d ih =>
      intro k hk θ₀ hd hθ₀
      have hlt : k < Φ.numRounds := by omega
      obtain ⟨θ₁, hθ₁, hag₁, hflip₁⟩ := hP.1.2.2 θ₀ hθ₀ ⟨k, hlt⟩
      let S₀ := P.filter fun θ => assignAgreeBelow (2 * (k + 1)) θ θ₀
      let S₁ := P.filter fun θ => assignAgreeBelow (2 * (k + 1)) θ θ₁
      have hcard₀ : S₀.card = 2 ^ d := ih (k + 1) (by omega) θ₀ (by omega) hθ₀
      have hcard₁ : S₁.card = 2 ^ d := ih (k + 1) (by omega) θ₁ (by omega) hθ₁
      have hdisj : Disjoint S₀ S₁ := by
        rw [Finset.disjoint_left]
        intro θ h0 h1
        have ha0 := (Finset.mem_filter.mp h0).2 ⟨2 * k + 1, by omega⟩
          (show 2 * k + 1 < 2 * (k + 1) by omega)
        have ha1 := (Finset.mem_filter.mp h1).2 ⟨2 * k + 1, by omega⟩
          (show 2 * k + 1 < 2 * (k + 1) by omega)
        rw [ha0, hflip₁] at ha1
        cases h : θ₀ ⟨2 * k + 1, by omega⟩ <;> rw [h] at ha1 <;> cases ha1
      have hunion : P.filter (fun θ => assignAgreeBelow (2 * k) θ θ₀) = S₀ ∪ S₁ := by
        ext θ
        simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hθ, hag⟩
          have hx_eq : θ ⟨2 * k, by omega⟩ = θ₀ ⟨2 * k, by omega⟩ :=
            hP.2 θ₀ hθ₀ θ hθ ⟨k, hlt⟩ hag
          by_cases hy : θ ⟨2 * k + 1, by omega⟩ = θ₀ ⟨2 * k + 1, by omega⟩
          · left
            refine ⟨hθ, fun z hz => ?_⟩
            by_cases h1 : z.1 < 2 * k
            · exact hag z h1
            · by_cases h2 : z.1 = 2 * k
              · have hzEq : z = ⟨2 * k, by omega⟩ := Fin.ext h2
                rw [hzEq]; exact hx_eq
              · have hzEq : z = ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hzEq]; exact hy
          · right
            refine ⟨hθ, fun z hz => ?_⟩
            by_cases h1 : z.1 < 2 * k
            · rw [hag z h1, (hag₁ z (show z.1 < 2 * k + 1 by omega)).symm]
            · by_cases h2 : z.1 = 2 * k
              · have hzEq : z = ⟨2 * k, by omega⟩ := Fin.ext h2
                rw [hzEq, hx_eq, (hag₁ ⟨2 * k, by omega⟩ (show 2 * k < 2 * k + 1 by omega)).symm]
              · have hzEq : z = ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hzEq, hflip₁]
                cases hA : θ ⟨2 * k + 1, by omega⟩ <;>
                  cases hB : θ₀ ⟨2 * k + 1, by omega⟩ <;> simp_all
        · rintro (⟨hθ, hag⟩ | ⟨hθ, hag⟩)
          · exact ⟨hθ, fun z hz => hag z (by omega)⟩
          · exact ⟨hθ, fun z hz =>
              (hag z (by omega)).trans (hag₁ z (show z.1 < 2 * k + 1 by omega))⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcard₀, hcard₁, pow_succ]
      ring
  obtain ⟨θ_any, hθ_any⟩ := hP.1.1
  constructor
  · have hfilt : P.filter (fun θ => assignAgreeBelow 0 θ θ_any) = P := by
      ext θ; simp [assignAgreeBelow]
    rw [← hfilt]
    exact hcount Φ.numRounds 0 (Nat.zero_le _) θ_any (by omega) hθ_any
  · intro i θ₀ hθ₀ b
    by_cases hb : b = θ₀ ⟨2 * i.1 + 1, by omega⟩
    · have hfilt : P.filter (fun θ => assignAgreeBelow (2 * i.1 + 1) θ θ₀ ∧
            θ ⟨2 * i.1 + 1, by omega⟩ = b) =
          P.filter (fun θ => assignAgreeBelow (2 * (i.1 + 1)) θ θ₀) := by
        ext θ
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hθ, hag, hy⟩
          refine ⟨hθ, fun z hz => ?_⟩
          by_cases h1 : z.1 < 2 * i.1 + 1
          · exact hag z h1
          · have hzEq : z = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hzEq, hy, hb]
        · rintro ⟨hθ, hag⟩
          exact ⟨hθ, fun z hz => hag z (by omega),
            (hag ⟨2 * i.1 + 1, by omega⟩ (show 2 * i.1 + 1 < 2 * (i.1 + 1) by omega)).trans hb.symm⟩
      rw [hfilt]
      exact hcount (Φ.numRounds - 1 - i.1) (i.1 + 1) (by omega) θ₀ (by omega) hθ₀
    · obtain ⟨θ₁, hθ₁, hag₁, hflip₁⟩ := hP.1.2.2 θ₀ hθ₀ i
      have hb1 : b = θ₁ ⟨2 * i.1 + 1, by omega⟩ := by
        rw [hflip₁]
        cases h1 : b <;> cases h2 : θ₀ ⟨2 * i.1 + 1, by omega⟩ <;> simp_all
      have hfilt : P.filter (fun θ => assignAgreeBelow (2 * i.1 + 1) θ θ₀ ∧
            θ ⟨2 * i.1 + 1, by omega⟩ = b) =
          P.filter (fun θ => assignAgreeBelow (2 * (i.1 + 1)) θ θ₁) := by
        ext θ
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hθ, hag, hy⟩
          refine ⟨hθ, fun z hz => ?_⟩
          by_cases h1 : z.1 < 2 * i.1 + 1
          · exact (hag z h1).trans (hag₁ z h1).symm
          · have hzEq : z = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hzEq, hy, hb1]
        · rintro ⟨hθ, hag⟩
          exact ⟨hθ, fun z hz => (hag z (by omega)).trans (hag₁ z hz),
            (hag ⟨2 * i.1 + 1, by omega⟩
              (show 2 * i.1 + 1 < 2 * (i.1 + 1) by omega)).trans hb1.symm⟩
      rw [hfilt]
      exact hcount (Φ.numRounds - 1 - i.1) (i.1 + 1) (by omega) θ₁ (by omega) hθ₁

/-! ### Flat 6-Layer Construction of the `(n + 2)`-Player Game `G_Φ` -/

/-- Payoff vector of length `n + 2` placing `v` at player `p` (and `0` elsewhere). -/
@[expose] def nfcePaySingle (n p : ℕ) (v : ℚ) : List ℚ :=
  (List.range (n + 2)).map fun q => if q = p then v else 0

/-- Payoff vector of length `n + 2` for the `✓` action at `y_j`-uncertainty: player `1` gets `2`,
player `j + 2` gets `1`, all others get `0`. -/
@[expose] def nfcePayCheck (n j : ℕ) : List ℚ :=
  (List.range (n + 2)).map fun q => if q = 1 then 2 else if q = j + 2 then 1 else 0

/-- All-zero payoff vector of length `n + 2`. -/
@[expose] def nfcePayZero (n : ℕ) : List ℚ :=
  List.replicate (n + 2) 0

/-- Closed-form node index of assignment node `A_z` (`z < 2 * n`). -/
@[expose] def nfceANode (z : ℕ) : ℕ := 1 + z

/-- Closed-form node index of literal chance node `C_{z, b}` (`z < 2 * n`, `b : Bool`). -/
@[expose] def nfceCNode (n z : ℕ) (b : Bool) : ℕ := 2 * n + 1 + 2 * z + b.toNat

/-- Closed-form node index of formula node `F_{z, b}` (`z < 2 * n`, `b : Bool`). -/
@[expose] def nfceFNode (n z : ℕ) (b : Bool) : ℕ := 6 * n + 1 + 2 * z + b.toNat

/-- Base index of universal decision nodes `U_{j, z, b}`. -/
@[expose] def nfceUBase (n : ℕ) : ℕ := 10 * n + 1

/-- Closed-form node index of universal decision node `U_{j, z, b}` (`j < n`, `z ≤ 2 * j + 1`). -/
@[expose] def nfceUNode (n j z : ℕ) (b : Bool) : ℕ :=
  nfceUBase n + 2 * j * (j + 1) + 2 * z + b.toNat

/-- Base index of formula leaves (`F_{z, b}` children). -/
@[expose] def nfceFLeafBase (n : ℕ) : ℕ := 10 * n + 1 + 2 * n * (n + 1)

/-- Closed-form node index of formula leaf `(z, b, k)` (`k < m`). -/
@[expose] def nfceFLeaf (n m z : ℕ) (b : Bool) (k : ℕ) : ℕ :=
  nfceFLeafBase n + (2 * z + b.toNat) * m + k

/-- Base index of universal leaves (`U_{j, z, b}` children). -/
@[expose] def nfceULeafBase (n m : ℕ) : ℕ := nfceFLeafBase n + 4 * n * m

/-- Closed-form node index of knowledge leaf `(j, z, b, c)` (`j < n`, `z < 2 * j + 1`, `c < 2`). -/
@[expose] def nfceKLeaf (n m j z : ℕ) (b : Bool) (c : ℕ) : ℕ :=
  nfceULeafBase n m + (4 * j * j + 6 * j) + (2 * z + b.toNat) * 2 + c

/-- Closed-form node index of uncertainty leaf `(j, b, c)` (`j < n`, `c < 3`). -/
@[expose] def nfceUncLeaf (n m j : ℕ) (b : Bool) (c : ℕ) : ℕ :=
  nfceULeafBase n m + (4 * j * j + 6 * j) + (4 * j + 2) * 2 + b.toNat * 3 + c

/-- Total number of nodes in `nfceHardGame Φ`. -/
@[expose] def nfceTotalNodes (n m : ℕ) : ℕ :=
  nfceULeafBase n m + (4 * n * n + 6 * n)

/-- Whether literal `(z, b)` falsifies DNF term `t` (i.e., `(z, !b) ∈ t`). -/
@[expose] def litFalsifiesTerm (z : ℕ) (b : Bool) (t : List (ℕ × Bool)) : Bool :=
  t.any fun l => decide (l.1 = z) && decide (l.2 = !b)

/-- Layer 0: root chance node `C`. -/
@[expose] def nfceRootNode (n : ℕ) : NodeSpec :=
  let p : ℚ := 1 / ((2 * n : ℕ) : ℚ)
  .chance ((List.range (2 * n)).map fun z => (p, nfceANode z))

/-- Layer 1: assignment player decision nodes `A_z` (`z < 2 * n`). -/
@[expose] def nfceLayer1 (n : ℕ) : List NodeSpec :=
  (List.range (2 * n)).map fun z =>
    .decision 0 z [nfceCNode n z false, nfceCNode n z true]

/-- Layer 2: literal chance nodes `C_{z, b}` (`z < 2 * n`, `b ∈ {false, true}`). -/
@[expose] def nfceLayer2 (n : ℕ) : List NodeSpec :=
  (List.range (4 * n)).map fun idx =>
    let z := idx / 2
    let b := decide (idx % 2 = 1)
    let i := z / 2
    let deg := n - i + 1
    let p : ℚ := 1 / (deg : ℚ)
    .chance ((p, nfceFNode n z b) ::
      (List.range (n - i)).map fun d => (p, nfceUNode n (i + d) z b))

/-- Layer 3a: formula player decision nodes `F_{z, b}` (single infoSet `0` of player `1`). -/
@[expose] def nfceLayer3a (n m : ℕ) : List NodeSpec :=
  (List.range (4 * n)).map fun idx =>
    let z := idx / 2
    let b := decide (idx % 2 = 1)
    .decision 1 0 ((List.range m).map fun k => nfceFLeaf n m z b k)

/-- Universal decision nodes `U_{j, z, b}` for a single `j < n`. -/
@[expose] def nfceLayer3bRound (n m j : ℕ) : List NodeSpec :=
  (List.range (4 * j + 4)).map fun off =>
    let z := off / 2
    let b := decide (off % 2 = 1)
    if z = 2 * j + 1 then
      .decision (j + 2) z
        [nfceUncLeaf n m j b 0, nfceUncLeaf n m j b 1, nfceUncLeaf n m j b 2]
    else
      .decision (j + 2) z
        [nfceKLeaf n m j z b 0, nfceKLeaf n m j z b 1]

/-- Layer 3b: all universal decision nodes `U_{j, z, b}`. -/
@[expose] def nfceLayer3b (n m : ℕ) : List NodeSpec :=
  (List.range n).flatMap (nfceLayer3bRound n m)

/-- Layer 4a: formula player leaves `(z, b, k)`. -/
@[expose] def nfceLayer4a (Φ : PrenexDNF) : List NodeSpec :=
  let n := Φ.numRounds
  let m := Φ.terms.length
  (List.range (4 * n)).flatMap fun idx =>
    let z := idx / 2
    let b := decide (idx % 2 = 1)
    (List.range m).map fun k =>
      let t := Φ.terms.getD k []
      .leaf (if litFalsifiesTerm z b t then nfcePayZero n else nfcePaySingle n 1 3)

/-- Universal leaves for a single `j < n`: knowledge leaves (`z < 2 * j + 1`) followed by
uncertainty leaves (`z = 2 * j + 1`). -/
@[expose] def nfceLayer4bRound (n j : ℕ) : List NodeSpec :=
  let know := (List.range (4 * j + 2)).flatMap fun off =>
    let b := decide (off % 2 = 1)
    [ .leaf (if b = false then nfcePaySingle n 1 3 else nfcePayZero n),
      .leaf (if b = true then nfcePaySingle n 1 3 else nfcePayZero n) ]
  let unc :=
    [ .leaf (nfcePaySingle n (j + 2) 2),
      .leaf (nfcePayZero n),
      .leaf (nfcePayCheck n j),
      .leaf (nfcePayZero n),
      .leaf (nfcePaySingle n (j + 2) 2),
      .leaf (nfcePayCheck n j) ]
  know ++ unc

/-- Layer 4b: all universal leaves. -/
@[expose] def nfceLayer4b (n : ℕ) : List NodeSpec :=
  (List.range n).flatMap (nfceLayer4bRound n)

/-- The `(n + 2)`-player stochastic game `G_Φ` from `sec_lower_bound_PSPACE.tex`. -/
@[expose] def nfceHardGame (Φ : PrenexDNF) : EFG :=
  let n := Φ.numRounds
  let m := Φ.terms.length
  ⟨n + 2,
    nfceRootNode n ::
      (nfceLayer1 n ++ nfceLayer2 n ++ nfceLayer3a n m ++ nfceLayer3b n m ++
       nfceLayer4a Φ ++ nfceLayer4b n)⟩

/-- The `Threshold` instance pairing `G_Φ` with social welfare `[1, …, 1]` and threshold `3`. -/
@[expose] def nfceHardInstance (Φ : PrenexDNF) : EFGInstance :=
  ⟨nfceHardGame Φ, List.replicate (Φ.numRounds + 2) 1, 3⟩

/-! ### Layer Lengths and Indexing Lemmas -/

theorem length_nfceLayer1 (n : ℕ) : (nfceLayer1 n).length = 2 * n := by
  simp [nfceLayer1]

theorem length_nfceLayer2 (n : ℕ) : (nfceLayer2 n).length = 4 * n := by
  simp [nfceLayer2]

theorem length_nfceLayer3a (n m : ℕ) : (nfceLayer3a n m).length = 4 * n := by
  simp [nfceLayer3a]

theorem length_nfceLayer3bRound (n m j : ℕ) : (nfceLayer3bRound n m j).length = 4 * j + 4 := by
  simp [nfceLayer3bRound]

theorem length_nfceLayer3b (n m : ℕ) : (nfceLayer3b n m).length = 2 * n * (n + 1) := by
  unfold nfceLayer3b
  have hgo : ∀ k, ((List.range k).flatMap (nfceLayer3bRound n m)).length = 2 * k * (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
        length_nfceLayer3bRound]
      ring
  exact hgo n

theorem length_nfceLayer4a (Φ : PrenexDNF) :
    (nfceLayer4a Φ).length = 4 * Φ.numRounds * Φ.terms.length := by
  unfold nfceLayer4a
  have hgo : ∀ (l : List ℕ),
      (l.flatMap fun idx =>
        let z := idx / 2
        let b := decide (idx % 2 = 1)
        (List.range Φ.terms.length).map fun k =>
          let t := Φ.terms.getD k []
          NodeSpec.leaf (if litFalsifiesTerm z b t then nfcePayZero Φ.numRounds
            else nfcePaySingle Φ.numRounds 1 3)).length = l.length * Φ.terms.length := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
        List.length_cons, ih]
      ring
  rw [hgo, List.length_range]

theorem length_nfceLayer4bRound (n j : ℕ) : (nfceLayer4bRound n j).length = 8 * j + 10 := by
  unfold nfceLayer4bRound
  have hknow : ∀ (l : List ℕ),
      (l.flatMap fun off =>
        let b := decide (off % 2 = 1)
        [ NodeSpec.leaf (if b = false then nfcePaySingle n 1 3 else nfcePayZero n),
          NodeSpec.leaf (if b = true then nfcePaySingle n 1 3 else nfcePayZero n) ]).length =
        2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      rw [ih]; ring
  simp only [List.length_append, hknow, List.length_range, List.length_cons, List.length_nil]
  ring

theorem length_nfceLayer4b (n : ℕ) : (nfceLayer4b n).length = 4 * n * n + 6 * n := by
  unfold nfceLayer4b
  have hgo : ∀ k, ((List.range k).flatMap (nfceLayer4bRound n)).length = 4 * k * k + 6 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
        length_nfceLayer4bRound]
      ring
  exact hgo n

theorem nfceHardGame_nodes_length (Φ : PrenexDNF) :
    (nfceHardGame Φ).nodes.length = nfceTotalNodes Φ.numRounds Φ.terms.length := by
  unfold nfceHardGame nfceTotalNodes nfceULeafBase nfceFLeafBase
  simp only [List.length_cons, List.length_append, length_nfceLayer1, length_nfceLayer2,
    length_nfceLayer3a, length_nfceLayer3b, length_nfceLayer4a, length_nfceLayer4b]
  ring

private theorem getElem?_append_split {α : Type*} (l₁ l₂ : List α) (i : ℕ) :
    (l₁ ++ l₂)[i]? = if i < l₁.length then l₁[i]? else l₂[i - l₁.length]? := by
  split_ifs with h
  · exact List.getElem?_append_left h
  · exact List.getElem?_append_right (Nat.le_of_not_lt h)

private theorem getElem?_flatMap_prefixSum {α : Type*} (f : ℕ → List α) (len : ℕ → ℕ)
    (hlen : ∀ j, (f j).length = len j) (pref : ℕ → ℕ)
    (hpref0 : pref 0 = 0) (hprefS : ∀ j, pref (j + 1) = pref j + len j)
    (n j off : ℕ) (hj : j < n) (hoff : off < len j) :
    ((List.range n).flatMap f)[pref j + off]? = (f j)[off]? := by
  have hlen_range : ∀ k, ((List.range k).flatMap f).length = pref k := by
    intro k
    induction k with
    | zero => simp [hpref0]
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        ih, hlen, hprefS]
  induction n with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, getElem?_append_split,
      hlen_range k]
    by_cases hjk : j < k
    · have hlt : pref j + off < pref k := by
        have hmono : ∀ a b, a ≤ b → pref a ≤ pref b := by
          intro a b hab
          induction hab with
          | refl => exact le_rfl
          | step _ ih' => rw [hprefS]; omega
        have hle := hmono (j + 1) k (by omega)
        rw [hprefS] at hle
        omega
      simp only [hlt, ↓reduceIte]
      exact ih hjk
    · have hjeq : j = k := by omega
      subst hjeq
      have hge : ¬ pref j + off < pref j := by omega
      simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]

/-- Exact node specification at the root `0`. -/
theorem nfceHardGame_getElem?_zero (Φ : PrenexDNF) :
    (nfceHardGame Φ).nodes[0]? = some (nfceRootNode Φ.numRounds) := rfl

/-- Exact node specification at assignment node `A_z` (`z < 2 * n`). -/
theorem nfceHardGame_getElem?_A (Φ : PrenexDNF) {z : ℕ} (hz : z < 2 * Φ.numRounds) :
    (nfceHardGame Φ).nodes[nfceANode z]? =
      some (.decision 0 z [nfceCNode Φ.numRounds z false, nfceCNode Φ.numRounds z true]) := by
  unfold nfceHardGame nfceANode
  rw [show 1 + z = z + 1 by omega, List.getElem?_cons_succ]
  simp only [List.append_assoc]
  rw [List.getElem?_append_left (by rw [length_nfceLayer1]; exact hz)]
  unfold nfceLayer1
  rw [List.getElem?_map, List.getElem?_range hz]
  rfl

/-- Exact node specification at literal chance node `C_{z, b}` (`z < 2 * n`, `b : Bool`). -/
theorem nfceHardGame_getElem?_C (Φ : PrenexDNF) {z : ℕ} (hz : z < 2 * Φ.numRounds) (b : Bool) :
    (nfceHardGame Φ).nodes[nfceCNode Φ.numRounds z b]? =
      let n := Φ.numRounds
      let i := z / 2
      let p : ℚ := 1 / ((n - i + 1 : ℕ) : ℚ)
      some (.chance ((p, nfceFNode n z b) ::
        (List.range (n - i)).map fun d => (p, nfceUNode n (i + d) z b))) := by
  unfold nfceHardGame nfceCNode
  set n := Φ.numRounds
  have hpos : 2 * n + 1 + 2 * z + b.toNat = (2 * n + (2 * z + b.toNat)) + 1 := by omega
  rw [hpos, List.getElem?_cons_succ]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [length_nfceLayer1]; omega),
    length_nfceLayer1, Nat.add_sub_cancel_left]
  have hlt : 2 * z + b.toNat < 4 * n := by cases b <;> simp <;> omega
  rw [List.getElem?_append_left (by rw [length_nfceLayer2]; exact hlt)]
  unfold nfceLayer2
  rw [List.getElem?_map, List.getElem?_range hlt]
  have hdiv : (2 * z + b.toNat) / 2 = z := by cases b <;> dsimp [Bool.toNat] <;> omega
  have hmod : decide ((2 * z + b.toNat) % 2 = 1) = b := by cases b <;> simp
  simp only [Option.map_some, hdiv, hmod]

/-- Exact node specification at formula node `F_{z, b}` (`z < 2 * n`, `b : Bool`). -/
theorem nfceHardGame_getElem?_F (Φ : PrenexDNF) {z : ℕ} (hz : z < 2 * Φ.numRounds) (b : Bool) :
    (nfceHardGame Φ).nodes[nfceFNode Φ.numRounds z b]? =
      some (.decision 1 0 ((List.range Φ.terms.length).map fun k =>
        nfceFLeaf Φ.numRounds Φ.terms.length z b k)) := by
  unfold nfceHardGame nfceFNode
  set n := Φ.numRounds
  have hpos : 6 * n + 1 + 2 * z + b.toNat = (2 * n + 4 * n + (2 * z + b.toNat)) + 1 := by omega
  rw [hpos, List.getElem?_cons_succ]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [length_nfceLayer1]; omega), length_nfceLayer1,
    show 2 * n + 4 * n + (2 * z + b.toNat) - 2 * n = 4 * n + (2 * z + b.toNat) by omega,
    List.getElem?_append_right (by rw [length_nfceLayer2]; omega), length_nfceLayer2,
    Nat.add_sub_cancel_left]
  have hlt : 2 * z + b.toNat < 4 * n := by cases b <;> simp <;> omega
  rw [List.getElem?_append_left (by rw [length_nfceLayer3a]; exact hlt)]
  unfold nfceLayer3a
  rw [List.getElem?_map, List.getElem?_range hlt]
  have hdiv : (2 * z + b.toNat) / 2 = z := by cases b <;> dsimp [Bool.toNat] <;> omega
  have hmod : decide ((2 * z + b.toNat) % 2 = 1) = b := by cases b <;> simp
  simp only [Option.map_some, hdiv, hmod]

/-- Exact node specification at universal decision node `U_{j, z, b}` (`j < n`, `z ≤ 2 * j + 1`). -/
theorem nfceHardGame_getElem?_U (Φ : PrenexDNF) {j z : ℕ} (hj : j < Φ.numRounds)
    (hz : z ≤ 2 * j + 1) (b : Bool) :
    (nfceHardGame Φ).nodes[nfceUNode Φ.numRounds j z b]? =
      let n := Φ.numRounds
      let m := Φ.terms.length
      some (if z = 2 * j + 1 then
          .decision (j + 2) z
            [nfceUncLeaf n m j b 0, nfceUncLeaf n m j b 1, nfceUncLeaf n m j b 2]
        else
          .decision (j + 2) z
            [nfceKLeaf n m j z b 0, nfceKLeaf n m j z b 1]) := by
  unfold nfceHardGame nfceUNode nfceUBase
  set n := Φ.numRounds
  set m := Φ.terms.length
  set off := 2 * j * (j + 1) + (2 * z + b.toNat)
  have hpos : 10 * n + 1 + 2 * j * (j + 1) + 2 * z + b.toNat = (10 * n + off) + 1 := by omega
  rw [hpos, List.getElem?_cons_succ]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [length_nfceLayer1]; omega), length_nfceLayer1,
    show 10 * n + off - 2 * n = 8 * n + off by omega,
    List.getElem?_append_right (by rw [length_nfceLayer2]; omega), length_nfceLayer2,
    show 8 * n + off - 4 * n = 4 * n + off by omega,
    List.getElem?_append_right (by rw [length_nfceLayer3a]; omega), length_nfceLayer3a,
    Nat.add_sub_cancel_left]
  have hoff_lt : 2 * z + b.toNat < 4 * j + 4 := by cases b <;> simp <;> omega
  have htotal_lt : off < 2 * n * (n + 1) := by
    have hle : 2 * (j + 1) * (j + 2) ≤ 2 * n * (n + 1) := by nlinarith
    have heq : 2 * j * (j + 1) + (4 * j + 4) = 2 * (j + 1) * (j + 2) := by ring
    omega
  rw [List.getElem?_append_left (by rw [length_nfceLayer3b]; exact htotal_lt)]
  unfold nfceLayer3b
  rw [getElem?_flatMap_prefixSum (nfceLayer3bRound n m) (fun k => 4 * k + 4)
    (length_nfceLayer3bRound n m) (fun k => 2 * k * (k + 1)) (by ring) (fun k => by ring)
    n j (2 * z + b.toNat) hj hoff_lt]
  unfold nfceLayer3bRound
  rw [List.getElem?_map, List.getElem?_range hoff_lt]
  have hdiv : (2 * z + b.toNat) / 2 = z := by cases b <;> dsimp [Bool.toNat] <;> omega
  have hmod : decide ((2 * z + b.toNat) % 2 = 1) = b := by cases b <;> simp
  simp only [Option.map_some, hdiv, hmod]

/-- Exact node specification at formula leaf `(z, b, k)`. -/
theorem nfceHardGame_getElem?_FLeaf (Φ : PrenexDNF) {z k : ℕ} (hz : z < 2 * Φ.numRounds)
    (b : Bool) (hk : k < Φ.terms.length) :
    (nfceHardGame Φ).nodes[nfceFLeaf Φ.numRounds Φ.terms.length z b k]? =
      some (.leaf (if litFalsifiesTerm z b Φ.terms[k] then nfcePayZero Φ.numRounds
        else nfcePaySingle Φ.numRounds 1 3)) := by
  unfold nfceHardGame nfceFLeaf nfceFLeafBase
  set n := Φ.numRounds
  set m := Φ.terms.length
  set off := (2 * z + b.toNat) * m + k
  have hpos : 10 * n + 1 + 2 * n * (n + 1) + (2 * z + b.toNat) * m + k =
      (10 * n + 2 * n * (n + 1) + off) + 1 := by omega
  rw [hpos, List.getElem?_cons_succ]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [length_nfceLayer1]; omega), length_nfceLayer1,
    show 10 * n + 2 * n * (n + 1) + off - 2 * n = 8 * n + 2 * n * (n + 1) + off by omega,
    List.getElem?_append_right (by rw [length_nfceLayer2]; omega), length_nfceLayer2,
    show 8 * n + 2 * n * (n + 1) + off - 4 * n = 4 * n + 2 * n * (n + 1) + off by omega,
    List.getElem?_append_right (by rw [length_nfceLayer3a]; omega), length_nfceLayer3a,
    show 4 * n + 2 * n * (n + 1) + off - 4 * n = 2 * n * (n + 1) + off by omega,
    List.getElem?_append_right (by rw [length_nfceLayer3b]; omega), length_nfceLayer3b,
    Nat.add_sub_cancel_left]
  have hidx_lt : 2 * z + b.toNat < 4 * n := by cases b <;> simp <;> omega
  have hoff_lt : off < 4 * n * m := by
    have hle : (2 * z + b.toNat + 1) * m ≤ 4 * n * m := Nat.mul_le_mul_right m (by omega)
    have hmul : (2 * z + b.toNat + 1) * m = (2 * z + b.toNat) * m + m := by ring
    omega
  rw [List.getElem?_append_left (by rw [length_nfceLayer4a]; exact hoff_lt)]
  unfold nfceLayer4a
  have hstep := getElem?_flatMap_prefixSum
    (fun idx =>
      let z' := idx / 2
      let b' := decide (idx % 2 = 1)
      (List.range m).map fun k' =>
        let t := Φ.terms.getD k' []
        NodeSpec.leaf (if litFalsifiesTerm z' b' t then nfcePayZero n else nfcePaySingle n 1 3))
    (fun _ => m) (fun _ => by simp) (fun i => i * m) (by ring) (fun i => by ring)
    (4 * n) (2 * z + b.toNat) k hidx_lt hk
  rw [show off = (2 * z + b.toNat) * m + k from rfl, hstep, List.getElem?_map,
    List.getElem?_range hk]
  have hdiv : (2 * z + b.toNat) / 2 = z := by cases b <;> dsimp [Bool.toNat] <;> omega
  have hmod : decide ((2 * z + b.toNat) % 2 = 1) = b := by cases b <;> simp
  have hgetD : Φ.terms.getD k [] = Φ.terms[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  simp only [Option.map_some, hdiv, hmod, hgetD]

/-- Exact node specification at knowledge leaf `(j, z, b, c)` (`j < n`, `z < 2 * j + 1`,
`c < 2`). -/
theorem nfceHardGame_getElem?_KLeaf (Φ : PrenexDNF) {j z c : ℕ} (hj : j < Φ.numRounds)
    (hz : z < 2 * j + 1) (b : Bool) (hc : c < 2) :
    (nfceHardGame Φ).nodes[nfceKLeaf Φ.numRounds Φ.terms.length j z b c]? =
      some (.leaf (if b = decide (c = 1) then nfcePaySingle Φ.numRounds 1 3
        else nfcePayZero Φ.numRounds)) := by
  unfold nfceHardGame nfceKLeaf nfceULeafBase nfceFLeafBase
  set n := Φ.numRounds
  set m := Φ.terms.length
  set off := (4 * j * j + 6 * j) + ((2 * z + b.toNat) * 2 + c)
  have hpos : 10 * n + 1 + 2 * n * (n + 1) + 4 * n * m + (4 * j * j + 6 * j) +
      (2 * z + b.toNat) * 2 + c = (10 * n + 2 * n * (n + 1) + 4 * n * m + off) + 1 := by omega
  rw [hpos, List.getElem?_cons_succ]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [length_nfceLayer1]; omega), length_nfceLayer1,
    show 10 * n + 2 * n * (n + 1) + 4 * n * m + off - 2 * n =
      8 * n + 2 * n * (n + 1) + 4 * n * m + off by omega,
    List.getElem?_append_right (by rw [length_nfceLayer2]; omega), length_nfceLayer2,
    show 8 * n + 2 * n * (n + 1) + 4 * n * m + off - 4 * n =
      4 * n + 2 * n * (n + 1) + 4 * n * m + off by omega,
    List.getElem?_append_right (by rw [length_nfceLayer3a]; omega), length_nfceLayer3a,
    show 4 * n + 2 * n * (n + 1) + 4 * n * m + off - 4 * n =
      2 * n * (n + 1) + 4 * n * m + off by omega,
    List.getElem?_append_right (by rw [length_nfceLayer3b]; omega), length_nfceLayer3b,
    show 2 * n * (n + 1) + 4 * n * m + off - 2 * n * (n + 1) = 4 * n * m + off by omega,
    List.getElem?_append_right (by rw [length_nfceLayer4a]; exact Nat.le_add_right _ _),
    length_nfceLayer4a, show 4 * n * m + off - 4 * n * m = off by omega]
  have hsub_lt : (2 * z + b.toNat) * 2 + c < 8 * j + 10 := by cases b <;> simp <;> omega
  unfold nfceLayer4b
  rw [show off = (4 * j * j + 6 * j) + ((2 * z + b.toNat) * 2 + c) from rfl,
    getElem?_flatMap_prefixSum (nfceLayer4bRound n) (fun k => 8 * k + 10)
      (length_nfceLayer4bRound n) (fun k => 4 * k * k + 6 * k) (by ring) (fun k => by ring)
      n j ((2 * z + b.toNat) * 2 + c) hj hsub_lt]
  unfold nfceLayer4bRound
  have hknow_len : ((List.range (4 * j + 2)).flatMap fun o =>
      let b' := decide (o % 2 = 1)
      [ NodeSpec.leaf (if b' = false then nfcePaySingle n 1 3 else nfcePayZero n),
        NodeSpec.leaf (if b' = true then nfcePaySingle n 1 3 else nfcePayZero n) ]).length =
      (4 * j + 2) * 2 := by
    have hgo : ∀ l : List ℕ, (l.flatMap fun o =>
        let b' := decide (o % 2 = 1)
        [ NodeSpec.leaf (if b' = false then nfcePaySingle n 1 3 else nfcePayZero n),
          NodeSpec.leaf (if b' = true then nfcePaySingle n 1 3 else nfcePayZero n) ]).length =
        l.length * 2 := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
        rw [ih]; ring
    rw [hgo, List.length_range]
  have hk_lt : (2 * z + b.toNat) * 2 + c < (4 * j + 2) * 2 := by cases b <;> simp <;> omega
  rw [List.getElem?_append_left (by rw [hknow_len]; exact hk_lt)]
  have hidx_lt : 2 * z + b.toNat < 4 * j + 2 := by cases b <;> simp <;> omega
  rw [getElem?_flatMap_prefixSum
    (fun o =>
      let b' := decide (o % 2 = 1)
      [ NodeSpec.leaf (if b' = false then nfcePaySingle n 1 3 else nfcePayZero n),
        NodeSpec.leaf (if b' = true then nfcePaySingle n 1 3 else nfcePayZero n) ])
    (fun _ => 2) (fun _ => rfl) (fun i => i * 2) (by ring) (fun i => by ring)
    (4 * j + 2) (2 * z + b.toNat) c hidx_lt hc]
  interval_cases c <;> cases b <;> simp

/-- Exact node specification at uncertainty leaf `(j, b, c)` (`j < n`, `c < 3`). -/
theorem nfceHardGame_getElem?_UncLeaf (Φ : PrenexDNF) {j c : ℕ} (hj : j < Φ.numRounds)
    (b : Bool) (hc : c < 3) :
    (nfceHardGame Φ).nodes[nfceUncLeaf Φ.numRounds Φ.terms.length j b c]? =
      some (.leaf (match c with
        | 0 => if b = false then nfcePaySingle Φ.numRounds (j + 2) 2 else nfcePayZero Φ.numRounds
        | 1 => if b = true then nfcePaySingle Φ.numRounds (j + 2) 2 else nfcePayZero Φ.numRounds
        | _ => nfcePayCheck Φ.numRounds j)) := by
  unfold nfceHardGame nfceUncLeaf nfceULeafBase nfceFLeafBase
  set n := Φ.numRounds
  set m := Φ.terms.length
  set off := (4 * j * j + 6 * j) + ((4 * j + 2) * 2 + (b.toNat * 3 + c))
  have hpos : 10 * n + 1 + 2 * n * (n + 1) + 4 * n * m + (4 * j * j + 6 * j) +
      (4 * j + 2) * 2 + b.toNat * 3 + c = (10 * n + 2 * n * (n + 1) + 4 * n * m + off) + 1 := by
    omega
  rw [hpos, List.getElem?_cons_succ]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [length_nfceLayer1]; omega), length_nfceLayer1,
    show 10 * n + 2 * n * (n + 1) + 4 * n * m + off - 2 * n =
      8 * n + 2 * n * (n + 1) + 4 * n * m + off by omega,
    List.getElem?_append_right (by rw [length_nfceLayer2]; omega), length_nfceLayer2,
    show 8 * n + 2 * n * (n + 1) + 4 * n * m + off - 4 * n =
      4 * n + 2 * n * (n + 1) + 4 * n * m + off by omega,
    List.getElem?_append_right (by rw [length_nfceLayer3a]; omega), length_nfceLayer3a,
    show 4 * n + 2 * n * (n + 1) + 4 * n * m + off - 4 * n =
      2 * n * (n + 1) + 4 * n * m + off by omega,
    List.getElem?_append_right (by rw [length_nfceLayer3b]; omega), length_nfceLayer3b,
    show 2 * n * (n + 1) + 4 * n * m + off - 2 * n * (n + 1) = 4 * n * m + off by omega,
    List.getElem?_append_right (by rw [length_nfceLayer4a]; exact Nat.le_add_right _ _),
    length_nfceLayer4a, show 4 * n * m + off - 4 * n * m = off by omega]
  have hsub_lt : (4 * j + 2) * 2 + (b.toNat * 3 + c) < 8 * j + 10 := by cases b <;> simp <;> omega
  unfold nfceLayer4b
  rw [show off = (4 * j * j + 6 * j) + ((4 * j + 2) * 2 + (b.toNat * 3 + c)) from rfl,
    getElem?_flatMap_prefixSum (nfceLayer4bRound n) (fun k => 8 * k + 10)
      (length_nfceLayer4bRound n) (fun k => 4 * k * k + 6 * k) (by ring) (fun k => by ring)
      n j ((4 * j + 2) * 2 + (b.toNat * 3 + c)) hj hsub_lt]
  unfold nfceLayer4bRound
  have hknow_len : ((List.range (4 * j + 2)).flatMap fun o =>
      let b' := decide (o % 2 = 1)
      [ NodeSpec.leaf (if b' = false then nfcePaySingle n 1 3 else nfcePayZero n),
        NodeSpec.leaf (if b' = true then nfcePaySingle n 1 3 else nfcePayZero n) ]).length =
      (4 * j + 2) * 2 := by
    have hgo : ∀ l : List ℕ, (l.flatMap fun o =>
        let b' := decide (o % 2 = 1)
        [ NodeSpec.leaf (if b' = false then nfcePaySingle n 1 3 else nfcePayZero n),
          NodeSpec.leaf (if b' = true then nfcePaySingle n 1 3 else nfcePayZero n) ]).length =
        l.length * 2 := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
        rw [ih]; ring
    rw [hgo, List.length_range]
  rw [List.getElem?_append_right (by rw [hknow_len]; omega), hknow_len, Nat.add_sub_cancel_left]
  cases b <;> interval_cases c <;> rfl

/-- Exhaustive layer classification of every node `v < (nfceHardGame Φ).nodes.length`. -/
theorem nfceHardGame_node_cases (Φ : PrenexDNF) (v : Fin (nfceHardGame Φ).nodes.length) :
    v.1 = 0 ∨
    (∃ z < 2 * Φ.numRounds, v.1 = nfceANode z) ∨
    (∃ z < 2 * Φ.numRounds, ∃ b : Bool, v.1 = nfceCNode Φ.numRounds z b) ∨
    (∃ z < 2 * Φ.numRounds, ∃ b : Bool, v.1 = nfceFNode Φ.numRounds z b) ∨
    (∃ j < Φ.numRounds, ∃ z ≤ 2 * j + 1, ∃ b : Bool, v.1 = nfceUNode Φ.numRounds j z b) ∨
    (∃ z < 2 * Φ.numRounds, ∃ b : Bool, ∃ k < Φ.terms.length,
      v.1 = nfceFLeaf Φ.numRounds Φ.terms.length z b k) ∨
    (∃ j < Φ.numRounds, ∃ z < 2 * j + 1, ∃ b : Bool, ∃ c < 2,
      v.1 = nfceKLeaf Φ.numRounds Φ.terms.length j z b c) ∨
    (∃ j < Φ.numRounds, ∃ b : Bool, ∃ c < 3,
      v.1 = nfceUncLeaf Φ.numRounds Φ.terms.length j b c) := by
  set n := Φ.numRounds
  set m := Φ.terms.length
  have hvlt : v.1 < nfceTotalNodes n m := nfceHardGame_nodes_length Φ ▸ v.2
  by_cases h0 : v.1 = 0
  · exact Or.inl h0
  by_cases h1 : v.1 < 2 * n + 1
  · right; left; exact ⟨v.1 - 1, by omega, by unfold nfceANode; omega⟩
  by_cases h2 : v.1 < 6 * n + 1
  · right; right; left
    set off := v.1 - (2 * n + 1)
    refine ⟨off / 2, by omega, decide (off % 2 = 1), ?_⟩
    unfold nfceCNode
    cases hmod : decide (off % 2 = 1) <;> simp_all <;> omega
  by_cases h3 : v.1 < 10 * n + 1
  · right; right; right; left
    set off := v.1 - (6 * n + 1)
    refine ⟨off / 2, by omega, decide (off % 2 = 1), ?_⟩
    unfold nfceFNode
    cases hmod : decide (off % 2 = 1) <;> simp_all <;> omega
  by_cases h4 : v.1 < nfceFLeafBase n
  · right; right; right; right; left
    set off := v.1 - nfceUBase n
    have hoff_lt : off < 2 * n * (n + 1) := by
      dsimp only [off, nfceFLeafBase, nfceUBase] at *; omega
    have hex : ∀ k, off < 2 * k * (k + 1) →
        ∃ j < k, 2 * j * (j + 1) ≤ off ∧ off < 2 * (j + 1) * (j + 2) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        by_cases hle : 2 * k * (k + 1) ≤ off
        · exact ⟨k, by omega, hle, hk⟩
        · obtain ⟨j, hj, h1', h2'⟩ := ih (by omega)
          exact ⟨j, by omega, h1', h2'⟩
    obtain ⟨j, hj, hlo, hhi⟩ := hex n hoff_lt
    set rem := off - 2 * j * (j + 1)
    have hrem : rem < 4 * j + 4 := by
      have : 2 * (j + 1) * (j + 2) = 2 * j * (j + 1) + (4 * j + 4) := by ring
      omega
    refine ⟨j, hj, rem / 2, by omega, decide (rem % 2 = 1), ?_⟩
    unfold nfceUNode
    have hrem_eq : 2 * (rem / 2) + (decide (rem % 2 = 1)).toNat = rem := by
      cases hmod : decide (rem % 2 = 1) <;> simp_all <;> omega
    have hv_ge : nfceUBase n ≤ v.1 := by dsimp only [nfceUBase]; omega
    have hoff_eq : nfceUBase n + off = v.1 := by omega
    have hrem_add : 2 * j * (j + 1) + rem = off := by omega
    omega
  by_cases h5 : v.1 < nfceULeafBase n m
  · right; right; right; right; right; left
    set off := v.1 - nfceFLeafBase n
    have hoff_lt : off < 4 * n * m := by unfold nfceULeafBase at *; omega
    have hm_pos : 0 < m := by
      by_contra h0'; push Not at h0'; simp [Nat.le_zero.mp h0'] at hoff_lt
    set idx := off / m
    set k := off % m
    have hidx_lt : idx < 4 * n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    refine ⟨idx / 2, by omega, decide (idx % 2 = 1), k, Nat.mod_lt _ hm_pos, ?_⟩
    unfold nfceFLeaf
    have hdivmod : idx * m + k = off := by rw [mul_comm]; exact Nat.div_add_mod off m
    have hdiv2 : 2 * (idx / 2) + (decide (idx % 2 = 1)).toNat = idx := by
      cases hmod : decide (idx % 2 = 1) <;> simp_all <;> omega
    rw [Nat.add_assoc, hdiv2, hdivmod]; omega
  · set off := v.1 - nfceULeafBase n m
    have hoff_lt : off < 4 * n * n + 6 * n := by unfold nfceTotalNodes at *; omega
    have hex : ∀ k, off < 4 * k * k + 6 * k →
        ∃ j < k, 4 * j * j + 6 * j ≤ off ∧ off < 4 * (j + 1) * (j + 1) + 6 * (j + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        by_cases hle : 4 * k * k + 6 * k ≤ off
        · exact ⟨k, by omega, hle, hk⟩
        · obtain ⟨j, hj, h1', h2'⟩ := ih (by omega)
          exact ⟨j, by omega, h1', h2'⟩
    obtain ⟨j, hj, hlo, hhi⟩ := hex n hoff_lt
    set rem := off - (4 * j * j + 6 * j)
    have hrem : rem < 8 * j + 10 := by
      have : 4 * (j + 1) * (j + 1) + 6 * (j + 1) = (4 * j * j + 6 * j) + (8 * j + 10) := by ring
      omega
    by_cases hknow : rem < (4 * j + 2) * 2
    · right; right; right; right; right; right; left
      set idx := rem / 2
      set c := rem % 2
      refine ⟨j, hj, idx / 2, by omega, decide (idx % 2 = 1), c, by omega, ?_⟩
      unfold nfceKLeaf
      have hdiv2 : 2 * (idx / 2) + (decide (idx % 2 = 1)).toNat = idx := by
        cases hmod : decide (idx % 2 = 1) <;> simp_all <;> omega
      rw [hdiv2]; omega
    · right; right; right; right; right; right; right
      set urem := rem - (4 * j + 2) * 2
      have hurem : urem < 6 := by omega
      refine ⟨j, hj, decide (3 ≤ urem), urem % 3, by omega, ?_⟩
      unfold nfceUncLeaf
      cases hge : decide (3 ≤ urem) <;> simp_all <;> omega

/-! ### Semantic Characterization Lemmas -/

/-- Characterization of `PrenexDNF.WellFormed`. -/
theorem PrenexDNF.wellFormed_iff (Φ : PrenexDNF) :
    Φ.WellFormed ↔
      0 < Φ.numRounds ∧ Φ.terms ≠ [] ∧
      ∀ t ∈ Φ.terms, ∀ l ∈ t, l.1 < 2 * Φ.numRounds := Iff.rfl

/-- Characterization of `dnfTermSat`. -/
theorem dnfTermSat_iff (θ : ℕ → Bool) (t : List (ℕ × Bool)) :
    dnfTermSat θ t ↔ ∀ l ∈ t, θ l.1 = l.2 := Iff.rfl

/-- Characterization of `dnfSat`. -/
theorem dnfSat_iff (θ : ℕ → Bool) (terms : List (List (ℕ × Bool))) :
    dnfSat θ terms ↔ ∃ t ∈ terms, dnfTermSat θ t := Iff.rfl

/-- Characterization of `PrenexDNF.evalFrom`. -/
theorem PrenexDNF.evalFrom_iff (Φ : PrenexDNF) (k : ℕ) (θ : ℕ → Bool) :
    Φ.evalFrom k θ ↔
      if k < Φ.numRounds then
        ∃ bx : Bool, ∀ by_ : Bool,
          Φ.evalFrom (k + 1) (Function.update (Function.update θ (2 * k) bx) (2 * k + 1) by_)
      else
        dnfSat θ Φ.terms := by
  conv_lhs => unfold PrenexDNF.evalFrom
  rfl

/-- Characterization of `PrenexDNF.IsTrue`. -/
theorem PrenexDNF.isTrue_iff (Φ : PrenexDNF) :
    Φ.IsTrue ↔ Φ.evalFrom 0 (fun _ => false) := Iff.rfl

/-- Characterization of `extendAssign`. -/
theorem extendAssign_apply {n : ℕ} (θ : Fin (2 * n) → Bool) (z : ℕ) :
    extendAssign θ z = if h : z < 2 * n then θ ⟨z, h⟩ else false := rfl

/-- Characterization of `nfcePaySingle`. -/
theorem nfcePaySingle_eq (n p : ℕ) (v : ℚ) :
    nfcePaySingle n p v = (List.range (n + 2)).map fun q => if q = p then v else 0 := rfl

/-- Characterization of `nfcePayCheck`. -/
theorem nfcePayCheck_eq (n j : ℕ) :
    nfcePayCheck n j =
      (List.range (n + 2)).map fun q => if q = 1 then 2 else if q = j + 2 then 1 else 0 := rfl

/-- Characterization of `nfcePayZero`. -/
theorem nfcePayZero_eq (n : ℕ) : nfcePayZero n = List.replicate (n + 2) 0 := rfl

/-- Characterization of `nfceANode`. -/
theorem nfceANode_eq (z : ℕ) : nfceANode z = 1 + z := rfl

/-- Characterization of `nfceCNode`. -/
theorem nfceCNode_eq (n z : ℕ) (b : Bool) : nfceCNode n z b = 2 * n + 1 + 2 * z + b.toNat := rfl

/-- Characterization of `nfceFNode`. -/
theorem nfceFNode_eq (n z : ℕ) (b : Bool) : nfceFNode n z b = 6 * n + 1 + 2 * z + b.toNat := rfl

/-- Characterization of `nfceUBase`. -/
theorem nfceUBase_eq (n : ℕ) : nfceUBase n = 10 * n + 1 := rfl

/-- Characterization of `nfceUNode`. -/
theorem nfceUNode_eq (n j z : ℕ) (b : Bool) :
    nfceUNode n j z b = nfceUBase n + 2 * j * (j + 1) + 2 * z + b.toNat := rfl

/-- Characterization of `nfceFLeafBase`. -/
theorem nfceFLeafBase_eq (n : ℕ) : nfceFLeafBase n = 10 * n + 1 + 2 * n * (n + 1) := rfl

/-- Characterization of `nfceFLeaf`. -/
theorem nfceFLeaf_eq (n m z : ℕ) (b : Bool) (k : ℕ) :
    nfceFLeaf n m z b k = nfceFLeafBase n + (2 * z + b.toNat) * m + k := rfl

/-- Characterization of `nfceULeafBase`. -/
theorem nfceULeafBase_eq (n m : ℕ) : nfceULeafBase n m = nfceFLeafBase n + 4 * n * m := rfl

/-- Characterization of `nfceKLeaf`. -/
theorem nfceKLeaf_eq (n m j z : ℕ) (b : Bool) (c : ℕ) :
    nfceKLeaf n m j z b c =
      nfceULeafBase n m + (4 * j * j + 6 * j) + (2 * z + b.toNat) * 2 + c := rfl

/-- Characterization of `nfceUncLeaf`. -/
theorem nfceUncLeaf_eq (n m j : ℕ) (b : Bool) (c : ℕ) :
    nfceUncLeaf n m j b c =
      nfceULeafBase n m + (4 * j * j + 6 * j) + (4 * j + 2) * 2 + b.toNat * 3 + c := rfl

/-- Characterization of `nfceTotalNodes`. -/
theorem nfceTotalNodes_eq (n m : ℕ) :
    nfceTotalNodes n m = nfceULeafBase n m + (4 * n * n + 6 * n) := rfl

/-- Characterization of `litFalsifiesTerm`. -/
theorem litFalsifiesTerm_eq (z : ℕ) (b : Bool) (t : List (ℕ × Bool)) :
    litFalsifiesTerm z b t = t.any fun l => decide (l.1 = z) && decide (l.2 = !b) := rfl

/-- Characterization of `nfceRootNode`. -/
theorem nfceRootNode_eq (n : ℕ) :
    nfceRootNode n =
      .chance ((List.range (2 * n)).map fun z => (1 / ((2 * n : ℕ) : ℚ), nfceANode z)) := rfl

/-- Characterization of `nfceLayer1`. -/
theorem nfceLayer1_eq (n : ℕ) :
    nfceLayer1 n = (List.range (2 * n)).map fun z =>
      .decision 0 z [nfceCNode n z false, nfceCNode n z true] := rfl

/-- Characterization of `nfceLayer3bRound`. -/
theorem nfceLayer3bRound_eq (n m j : ℕ) :
    nfceLayer3bRound n m j = (List.range (4 * j + 4)).map fun off =>
      let z := off / 2
      let b := decide (off % 2 = 1)
      if z = 2 * j + 1 then
        .decision (j + 2) z [nfceUncLeaf n m j b 0, nfceUncLeaf n m j b 1, nfceUncLeaf n m j b 2]
      else
        .decision (j + 2) z [nfceKLeaf n m j z b 0, nfceKLeaf n m j z b 1] := rfl

/-- Player count of `nfceHardGame Φ`. -/
theorem nfceHardGame_numPlayers (Φ : PrenexDNF) :
    (nfceHardGame Φ).numPlayers = Φ.numRounds + 2 := rfl

/-- Node list of `nfceHardGame Φ`. -/
theorem nfceHardGame_nodes (Φ : PrenexDNF) :
    (nfceHardGame Φ).nodes =
      nfceRootNode Φ.numRounds ::
        (nfceLayer1 Φ.numRounds ++ nfceLayer2 Φ.numRounds ++
         nfceLayer3a Φ.numRounds Φ.terms.length ++ nfceLayer3b Φ.numRounds Φ.terms.length ++
         nfceLayer4a Φ ++ nfceLayer4b Φ.numRounds) := rfl

/-- Full structure characterization of `nfceHardGame`. -/
theorem nfceHardGame_eq (Φ : PrenexDNF) :
    nfceHardGame Φ =
      ⟨Φ.numRounds + 2,
        nfceRootNode Φ.numRounds ::
          (nfceLayer1 Φ.numRounds ++ nfceLayer2 Φ.numRounds ++
           nfceLayer3a Φ.numRounds Φ.terms.length ++ nfceLayer3b Φ.numRounds Φ.terms.length ++
           nfceLayer4a Φ ++ nfceLayer4b Φ.numRounds)⟩ := rfl

/-- Characterization of `nfceHardInstance`. -/
theorem nfceHardInstance_eq (Φ : PrenexDNF) :
    nfceHardInstance Φ = ⟨nfceHardGame Φ, List.replicate (Φ.numRounds + 2) 1, 3⟩ := rfl

end Papers.arxiv_2507_11509
