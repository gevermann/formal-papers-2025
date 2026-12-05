module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kawałek and Armin Weiß, "Violating
   Constant Degree Hypothesis Requires Breaking Symmetry", lipics-stacs-2025-58, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.58. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Papers.lipics_stacs_2025_58.Hypergraph

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Depth-3 `MOD_q ∘ MOD_p ∘ AND_d` Circuits and `Σ_q ∘ MOD_p ∘ AND_d` Expressions

This file formalizes 3-layer `MOD_q ∘ MOD_p ∘ AND_d` circuits, syntactic wire-permutation
symmetry, `Σ_q ∘ MOD_p ∘ AND_d` expressions, the symmetric closure `s(G; r)` (Definition 5),
Remark 6, Fact 7, circuit-to-expression unfolding (Section 3), and the polynomial degree bound
when `p = q`.
-/

public section

namespace Papers.lipics_stacs_2025_58

open Finset

section CircuitDef

/-- A 3-layer `MOD_q ∘ MOD_p ∘ AND_d` circuit on `n` Boolean inputs, with explicit gate layers
and non-negative wire multiplicities. -/
structure ModModAndCircuit (p q d n : ℕ) where
  /-- Number of level-1 `AND` gates. -/
  numAnd : ℕ
  /-- Number of level-2 `MOD_p` gates. -/
  numModP : ℕ
  /-- Number of wires from input `i` to level-1 `AND` gate `g`. -/
  andWires : Fin numAnd → Fin n → ℕ
  /-- Every `AND` gate has fan-in at most `d`. -/
  and_deg_le : ∀ g : Fin numAnd, (∑ i : Fin n, andWires g i) ≤ d
  /-- Number of wires from level-1 `AND` gate `g` to level-2 `MOD_p` gate `j`. -/
  modPWires : Fin numModP → Fin numAnd → ℕ
  /-- Accepting residue set of level-2 `MOD_p` gate `j`. -/
  modPAcc : Fin numModP → Finset (ZMod p)
  /-- Number of wires from level-2 `MOD_p` gate `j` to the output `MOD_q` gate. -/
  outWires : Fin numModP → ℕ
  /-- Accepting residue set of the output `MOD_q` gate. -/
  outAcc : Finset (ZMod q)

namespace ModModAndCircuit

variable {p q d n : ℕ}

/-- Size of a `MOD_q ∘ MOD_p ∘ AND_d` circuit: number of non-input gates. -/
@[expose] def size (C : ModModAndCircuit p q d n) : ℕ :=
  C.numAnd + C.numModP + 1

theorem size_eq (C : ModModAndCircuit p q d n) :
    C.size = C.numAnd + C.numModP + 1 := rfl

theorem one_le_size (C : ModModAndCircuit p q d n) : 1 ≤ C.size := by
  unfold size; omega

theorem pos_size (C : ModModAndCircuit p q d n) : 0 < C.size := C.one_le_size

theorem numAnd_le_size (C : ModModAndCircuit p q d n) : C.numAnd ≤ C.size := by
  unfold size; omega

theorem numModP_lt_size (C : ModModAndCircuit p q d n) : C.numModP < C.size := by
  unfold size
  omega

/-- Output of level-1 `AND` gate `g` on Boolean input `x`. -/
@[expose] def evalAnd (C : ModModAndCircuit p q d n) (g : Fin C.numAnd) (x : Fin n → Bool) :
    Bool :=
  decide (∀ i : Fin n, 0 < C.andWires g i → x i = true)

theorem evalAnd_eq (C : ModModAndCircuit p q d n) (g : Fin C.numAnd) (x : Fin n → Bool) :
    C.evalAnd g x = decide (∀ i : Fin n, 0 < C.andWires g i → x i = true) := rfl

/-- Modular sum feeding into level-2 `MOD_p` gate `j`. -/
@[expose] def sumModP (C : ModModAndCircuit p q d n) (j : Fin C.numModP) (x : Fin n → Bool) :
    ZMod p :=
  ∑ g : Fin C.numAnd, (C.modPWires j g : ZMod p) * if C.evalAnd g x then 1 else 0

theorem sumModP_eq (C : ModModAndCircuit p q d n) (j : Fin C.numModP) (x : Fin n → Bool) :
    C.sumModP j x =
      ∑ g : Fin C.numAnd, (C.modPWires j g : ZMod p) * if C.evalAnd g x then 1 else 0 := rfl

/-- Output of level-2 `MOD_p` gate `j` on Boolean input `x`. -/
@[expose] def evalModP (C : ModModAndCircuit p q d n) (j : Fin C.numModP) (x : Fin n → Bool) :
    Bool :=
  decide (C.sumModP j x ∈ C.modPAcc j)

theorem evalModP_eq (C : ModModAndCircuit p q d n) (j : Fin C.numModP) (x : Fin n → Bool) :
    C.evalModP j x = decide (C.sumModP j x ∈ C.modPAcc j) := rfl

/-- Modular sum feeding into the output `MOD_q` gate. -/
@[expose] def sumOut (C : ModModAndCircuit p q d n) (x : Fin n → Bool) : ZMod q :=
  ∑ j : Fin C.numModP, (C.outWires j : ZMod q) * if C.evalModP j x then 1 else 0

theorem sumOut_eq (C : ModModAndCircuit p q d n) (x : Fin n → Bool) :
    C.sumOut x =
      ∑ j : Fin C.numModP, (C.outWires j : ZMod q) * if C.evalModP j x then 1 else 0 := rfl

/-- Output bit of the circuit `C` on Boolean input `x`. -/
@[expose] def eval (C : ModModAndCircuit p q d n) (x : Fin n → Bool) : Bool :=
  decide (C.sumOut x ∈ C.outAcc)

theorem eval_eq (C : ModModAndCircuit p q d n) (x : Fin n → Bool) :
    C.eval x = decide (C.sumOut x ∈ C.outAcc) := rfl

/-- Syntactic symmetry: every input permutation `π ∈ Sym(n)` extends to permutations on level-1
and level-2 gates preserving all wire multiplicities and accepting sets. -/
@[expose] def IsSymmetric (C : ModModAndCircuit p q d n) : Prop :=
  ∀ π : Equiv.Perm (Fin n),
    ∃ (π₁ : Equiv.Perm (Fin C.numAnd)) (π₂ : Equiv.Perm (Fin C.numModP)),
      (∀ g i, C.andWires (π₁ g) (π i) = C.andWires g i) ∧
      (∀ j g, C.modPWires (π₂ j) (π₁ g) = C.modPWires j g) ∧
      (∀ j, C.modPAcc (π₂ j) = C.modPAcc j) ∧
      (∀ j, C.outWires (π₂ j) = C.outWires j)

theorem IsSymmetric.eval_comp {C : ModModAndCircuit p q d n} (hC : C.IsSymmetric)
    (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    C.eval (x ∘ π) = C.eval x := by
  obtain ⟨π₁, π₂, h1, h2, h3, h4⟩ := hC π
  have hand : ∀ g : Fin C.numAnd, C.evalAnd g (x ∘ π) = C.evalAnd (π₁ g) x := by
    intro g
    simp only [evalAnd, Function.comp_apply]
    congr 1
    apply propext
    constructor
    · intro h i hi
      have h' := h (π⁻¹ i) (by
        have heq := h1 g (π⁻¹ i)
        have hinv : π (π⁻¹ i) = i := by simp
        rw [hinv] at heq
        rw [← heq]
        exact hi)
      simpa using h'
    · intro h i hi
      exact h (π i) (by rw [h1 g i]; exact hi)
  have hmodP : ∀ j : Fin C.numModP, C.evalModP j (x ∘ π) = C.evalModP (π₂ j) x := by
    intro j
    simp only [evalModP]
    have hsum : C.sumModP j (x ∘ π) = C.sumModP (π₂ j) x := by
      simp only [sumModP]
      refine Fintype.sum_equiv π₁ _ _ fun g ↦ ?_
      rw [h2 j g, hand g]
    congr 1
    exact propext (by rw [hsum, h3 j])
  have hout : C.sumOut (x ∘ π) = C.sumOut x := by
    simp only [sumOut]
    refine Fintype.sum_equiv π₂ _ _ fun j ↦ ?_
    rw [h4 j, hmodP j]
  simp only [eval, hout]

end ModModAndCircuit

end CircuitDef

section Expressions

/-- Indicator function `b(y; r)` taking value `1 ∈ 𝔽_q` if `y = r`, and `0` otherwise. -/
@[expose] def bVal {p q : ℕ} (y r : ZMod p) : ZMod q :=
  if y = r then 1 else 0

theorem bVal_eq {p q : ℕ} (y r : ZMod p) :
    (bVal y r : ZMod q) = if y = r then 1 else 0 := rfl

/-- Indicator function `b(y; R)` taking value `1 ∈ 𝔽_q` if `y ∈ R`, and `0` otherwise. -/
@[expose] def bSetVal {p q : ℕ} (y : ZMod p) (R : Finset (ZMod p)) : ZMod q :=
  if y ∈ R then 1 else 0

theorem bSetVal_eq_sum_bVal {p q : ℕ} (y : ZMod p) (R : Finset (ZMod p)) :
    (bSetVal y R : ZMod q) = ∑ r ∈ R, bVal y r := by
  by_cases hy : y ∈ R
  · simp [bSetVal, bVal, hy]
  · simp [bSetVal, bVal, hy]

/-- A `Σ_q ∘ MOD_p ∘ AND_d` expression on vertex set `V`: a finitely supported formal linear
combination over `𝔽_q` of elementary expressions `b(G; r)`. -/
abbrev Expr (p q : ℕ) (V : Type*) := (LabeledHypergraph p V × ZMod p) →₀ ZMod q

namespace Expr

variable {p q : ℕ} {V : Type*}

/-- Evaluation of a `Σ_q ∘ MOD_p ∘ AND_d` expression on Boolean input `x : V → Bool`. -/
@[expose] def eval [Fintype V] [DecidableEq V] (f : Expr p q V) (x : V → Bool) : ZMod q :=
  f.sum fun gr α ↦ α * bVal (gr.1.eval x) gr.2

theorem eval_zero [Fintype V] [DecidableEq V] (x : V → Bool) :
    (0 : Expr p q V).eval x = 0 := by
  simp [eval]

theorem eval_add [Fintype V] [DecidableEq V] (f g : Expr p q V) (x : V → Bool) :
    (f + g).eval x = f.eval x + g.eval x := by
  classical
  simp only [eval]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)

theorem eval_sub [Fintype V] [DecidableEq V] (f g : Expr p q V) (x : V → Bool) :
    (f - g).eval x = f.eval x - g.eval x := by
  classical
  have h : f - g + g = f := sub_add_cancel f g
  have he := congrArg (fun h0 : Expr p q V ↦ h0.eval x) h
  rw [eval_add] at he
  exact eq_sub_of_add_eq he

theorem eval_smul [Fintype V] [DecidableEq V] (c : ZMod q) (f : Expr p q V) (x : V → Bool) :
    (c • f).eval x = c * f.eval x := by
  classical
  simp only [eval]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  simp only [Finsupp.mul_sum, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply,
    mul_assoc]

theorem eval_single [Fintype V] [DecidableEq V] (G : LabeledHypergraph p V) (r : ZMod p)
    (c : ZMod q) (x : V → Bool) :
    Expr.eval (Finsupp.single (G, r) c : Expr p q V) x = c * bVal (G.eval x) r := by
  classical
  simp [Expr.eval]

theorem eval_finset_sum [Fintype V] [DecidableEq V] {ι : Type*} (s : Finset ι)
    (g : ι → Expr p q V) (x : V → Bool) :
    (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, eval_add, Finset.sum_insert ha, ih]

/-- Permutation equivalence on `(LabeledHypergraph p V × ZMod p)` used by `MulAction`. -/
@[expose] def permEquiv (π : Equiv.Perm V) :
    (LabeledHypergraph p V × ZMod p) ≃ (LabeledHypergraph p V × ZMod p) where
  toFun gr := (π • gr.1, gr.2)
  invFun gr := (π⁻¹ • gr.1, gr.2)
  left_inv gr := by ext <;> simp
  right_inv gr := by ext <;> simp

/-- Permutation action of `Equiv.Perm V` on `Σ_q ∘ MOD_p ∘ AND_d` expressions. -/
instance : MulAction (Equiv.Perm V) (Expr p q V) where
  smul π f := f.equivMapDomain (permEquiv π)
  one_smul f := by
    ext gr
    change (f.equivMapDomain (permEquiv (1 : Equiv.Perm V))) gr = f gr
    rw [Finsupp.equivMapDomain_apply]
    simp [permEquiv]
  mul_smul π₁ π₂ f := by
    ext gr
    change (f.equivMapDomain (permEquiv (π₁ * π₂))) gr =
      ((f.equivMapDomain (permEquiv π₂)).equivMapDomain (permEquiv π₁)) gr
    simp [Finsupp.equivMapDomain_apply, permEquiv, mul_smul]

theorem perm_smul_apply (π : Equiv.Perm V) (f : Expr p q V) (G : LabeledHypergraph p V)
    (r : ZMod p) : (π • f) (G, r) = f (π⁻¹ • G, r) := by
  change (f.equivMapDomain (permEquiv π)) (G, r) = f (π⁻¹ • G, r)
  rw [Finsupp.equivMapDomain_apply]
  rfl

theorem perm_smul_single (π : Equiv.Perm V) (G : LabeledHypergraph p V) (r : ZMod p)
    (c : ZMod q) :
    π • (Finsupp.single (G, r) c : Expr p q V) = Finsupp.single (π • G, r) c := by
  classical
  ext ⟨H, u⟩
  rw [perm_smul_apply, Finsupp.single_apply, Finsupp.single_apply]
  congr 1
  apply propext
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, rfl⟩
    exact ⟨by simp [h1], rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by simp, rfl⟩

theorem perm_smul_add (π : Equiv.Perm V) (f g : Expr p q V) :
    π • (f + g) = π • f + π • g := by
  ext ⟨G, r⟩; simp [perm_smul_apply]

theorem perm_smul_sub (π : Equiv.Perm V) (f g : Expr p q V) :
    π • (f - g) = π • f - π • g := by
  ext ⟨G, r⟩; simp [perm_smul_apply]

theorem perm_smul_smul (π : Equiv.Perm V) (c : ZMod q) (f : Expr p q V) :
    π • (c • f) = c • (π • f) := by
  ext ⟨G, r⟩; simp [perm_smul_apply]

theorem perm_smul_finset_sum {ι : Type*} (π : Equiv.Perm V) (s : Finset ι)
    (g : ι → Expr p q V) :
    π • ∑ i ∈ s, g i = ∑ i ∈ s, π • g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext ⟨G, r⟩; simp [perm_smul_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, perm_smul_add, Finset.sum_insert ha, ih]

theorem perm_smul_eval [Fintype V] [DecidableEq V] (π : Equiv.Perm V) (f : Expr p q V)
    (x : V → Bool) : (π • f).eval x = f.eval (x ∘ π) := by
  classical
  change Expr.eval (f.equivMapDomain (permEquiv π)) x = f.eval (x ∘ π)
  simp only [eval, Finsupp.sum_equivMapDomain]
  refine Finset.sum_congr rfl fun gr _ ↦ ?_
  simp only [permEquiv, Equiv.coe_fn_mk, LabeledHypergraph.perm_smul_eval]

/-- Symmetry of a `Σ_q ∘ MOD_p ∘ AND_d` expression under `Sym(V)`. -/
@[expose] def IsSymmetric (f : Expr p q V) : Prop :=
  ∀ π : Equiv.Perm V, π • f = f

theorem isSymmetric_iff (f : Expr p q V) :
    f.IsSymmetric ↔ ∀ π : Equiv.Perm V, ∀ G r, f (π • G, r) = f (G, r) := by
  constructor
  · intro hf π G r
    have h := congrArg (fun g : Expr p q V ↦ g (G, r)) (hf π⁻¹)
    rwa [perm_smul_apply, inv_inv] at h
  · intro hf π
    ext ⟨G, r⟩
    rw [perm_smul_apply, hf π⁻¹ G r]

theorem IsSymmetric.add {f g : Expr p q V} (hf : f.IsSymmetric) (hg : g.IsSymmetric) :
    (f + g).IsSymmetric := fun π ↦ by
  rw [perm_smul_add, hf π, hg π]

theorem IsSymmetric.sub {f g : Expr p q V} (hf : f.IsSymmetric) (hg : g.IsSymmetric) :
    (f - g).IsSymmetric := fun π ↦ by
  rw [perm_smul_sub, hf π, hg π]

theorem IsSymmetric.smul {f : Expr p q V} (c : ZMod q) (hf : f.IsSymmetric) :
    (c • f).IsSymmetric := fun π ↦ by
  rw [perm_smul_smul, hf π]

theorem IsSymmetric.eval_comp [Fintype V] [DecidableEq V] {f : Expr p q V}
    (hf : f.IsSymmetric) (π : Equiv.Perm V) (x : V → Bool) :
    f.eval (x ∘ π) = f.eval x := by
  rw [← perm_smul_eval, hf π]

/-- **Definition 5**: The symmetric closure `s(G; r)` of a hypergraph `G` and residue `r`. -/
@[expose] noncomputable def symClosure [Fintype V] (G : LabeledHypergraph p V) (r : ZMod p) :
    Expr p q V := by
  classical
  exact ∑ H ∈ Finset.univ.image (fun π : Equiv.Perm V ↦ π • G), Finsupp.single (H, r) 1

theorem symClosure_apply [Fintype V] (G H : LabeledHypergraph p V) (r u : ZMod p) :
    (symClosure G r : Expr p q V) (H, u) =
      @ite (ZMod q) ((∃ π : Equiv.Perm V, π • G = H) ∧ u = r)
        (Classical.propDecidable _) 1 0 := by
  classical
  dsimp only [symClosure]
  simp only [Finset.sum_apply']
  by_cases hu : u = r
  · subst hu
    by_cases hex : ∃ π : Equiv.Perm V, π • G = H
    · have hmem : H ∈ Finset.univ.image (fun π : Equiv.Perm V ↦ π • G) :=
        Finset.mem_image.2 (by obtain ⟨π, rfl⟩ := hex; exact ⟨π, Finset.mem_univ π, rfl⟩)
      rw [ite_eq_left ⟨hex, rfl⟩, Finset.sum_eq_single H]
      · simp
      · intro K _ hKH
        simp [Prod.mk.injEq, hKH]
      · intro habs; exact absurd hmem habs
    · have hnotin : H ∉ Finset.univ.image (fun π : Equiv.Perm V ↦ π • G) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact hex
      rw [ite_eq_right (fun h ↦ absurd h.1 hex), Finset.sum_eq_zero]
      intro K hK
      have hne : K ≠ H := fun heq ↦ hnotin (heq ▸ hK)
      simp [Prod.mk.injEq, hne]
  · rw [ite_eq_right (fun h ↦ absurd h.2 hu), Finset.sum_eq_zero]
    intro K _
    simp [Prod.mk.injEq, Ne.symm hu]

/-- **Definition 5 equivalence**: `symClosure G r` equals the sum over any left transversal of
`Aut(G)` in `Sym(V)`. -/
theorem symClosure_eq_sum_transversal [Fintype V] (G : LabeledHypergraph p V) (r : ZMod p)
    (R : Finset (Equiv.Perm V))
    (hcov : ∀ π : Equiv.Perm V, ∃ π₀ ∈ R, π₀⁻¹ * π ∈ G.autGroup)
    (hinj : ∀ π₁ ∈ R, ∀ π₂ ∈ R, π₁⁻¹ * π₂ ∈ G.autGroup → π₁ = π₂) :
    (symClosure G r : Expr p q V) = ∑ π ∈ R, Finsupp.single (π • G, r) 1 := by
  classical
  rw [symClosure]
  have him : Finset.univ.image (fun π : Equiv.Perm V ↦ π • G) =
      R.image (fun π : Equiv.Perm V ↦ π • G) := by
    ext H
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨π, rfl⟩
      obtain ⟨π₀, hπ₀, hmem⟩ := hcov π
      refine ⟨π₀, hπ₀, ?_⟩
      rw [LabeledHypergraph.mem_autGroup_iff] at hmem
      calc
        π₀ • G = π₀ • ((π₀⁻¹ * π) • G) := by rw [hmem]
        _ = (π₀ * (π₀⁻¹ * π)) • G := (mul_smul _ _ _).symm
        _ = π • G := by simp [← mul_assoc]
    · rintro ⟨π₀, _, rfl⟩
      exact ⟨π₀, rfl⟩
  rw [him, Finset.sum_image]
  intro π₁ h₁ π₂ h₂ heq
  dsimp only at heq
  apply hinj π₁ h₁ π₂ h₂
  rw [LabeledHypergraph.mem_autGroup_iff, mul_smul, ← heq, inv_smul_smul]

/-- **Remark 6**: `s(G; r)` is symmetric, and is the smallest symmetric expression containing
`b(G; r)`. -/
theorem remark_6 [Fintype V] (G : LabeledHypergraph p V) (r : ZMod p) :
    (symClosure G r : Expr p q V).IsSymmetric ∧
      (∀ (f : Expr p q V), f.IsSymmetric → f (G, r) ≠ 0 →
        ∀ H u, (symClosure G r : Expr p q V) (H, u) ≠ 0 → f (H, u) ≠ 0) := by
  constructor
  · rw [isSymmetric_iff]
    intro π H u
    rw [symClosure_apply, symClosure_apply]
    congr 1
    apply propext
    constructor
    · rintro ⟨⟨σ, hσ⟩, rfl⟩
      refine ⟨⟨π⁻¹ * σ, ?_⟩, rfl⟩
      rw [mul_smul, hσ, inv_smul_smul]
    · rintro ⟨⟨σ, rfl⟩, rfl⟩
      exact ⟨⟨π * σ, by rw [mul_smul]⟩, rfl⟩
  · intro f hf hfGr H u hsym
    rw [symClosure_apply] at hsym
    split_ifs at hsym with hcond
    · obtain ⟨⟨π, rfl⟩, rfl⟩ := hcond
      rw [(isSymmetric_iff f).1 hf π G u]
      exact hfGr
    · exact absurd rfl hsym

theorem symClosure_isBounded [Fintype V] {d : ℕ} {G : LabeledHypergraph p V} (hG : G.IsBounded d)
    (r : ZMod p) (H : LabeledHypergraph p V) (u : ZMod p)
    (hmem : (symClosure G r : Expr p q V) (H, u) ≠ 0) : H.IsBounded d := by
  rw [symClosure_apply] at hmem
  split_ifs at hmem with hcond
  · obtain ⟨⟨π, rfl⟩, _⟩ := hcond
    exact LabeledHypergraph.perm_smul_isBounded π hG
  · exact absurd rfl hmem

/-- **Fact 7**: Every symmetric `Σ_q ∘ MOD_p ∘ AND_d` expression `f` decomposes as a linear
combination `∑_{(G, r) ∈ S} β_{G, r} • s(G; r)` with `S ⊆ f.support`. -/
theorem fact_7 [Fintype V] (f : Expr p q V) (hf : f.IsSymmetric) :
    ∃ (S : Finset (LabeledHypergraph p V × ZMod p))
      (β : (LabeledHypergraph p V × ZMod p) → ZMod q),
      S ⊆ f.support ∧ f = ∑ gr ∈ S, β gr • (symClosure gr.1 gr.2 : Expr p q V) := by
  classical
  have hrec : ∀ k : ℕ, ∀ f : Expr p q V, f.IsSymmetric → f.support.card = k →
      ∃ (S : Finset (LabeledHypergraph p V × ZMod p))
        (β : (LabeledHypergraph p V × ZMod p) → ZMod q),
        S ⊆ f.support ∧ f = ∑ gr ∈ S, β gr • (symClosure gr.1 gr.2 : Expr p q V) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro f hf hcard
      by_cases hemp : f.support = ∅
      · refine ⟨∅, 0, Finset.empty_subset _, ?_⟩
        rw [Finset.sum_empty]
        exact Finsupp.support_eq_empty.1 hemp
      · obtain ⟨⟨G, r⟩, hGr⟩ := Finset.nonempty_iff_ne_empty.2 hemp
        let c := f (G, r)
        have hc0 : c ≠ 0 := Finsupp.mem_support_iff.1 hGr
        let f' : Expr p q V := f - c • (symClosure G r : Expr p q V)
        have hf' : f'.IsSymmetric := hf.sub ((remark_6 G r).1.smul c)
        have hsub : f'.support ⊂ f.support := by
          rw [Finset.ssubset_iff_subset_ne]
          constructor
          · intro ⟨H, u⟩ hHu
            rw [Finsupp.mem_support_iff] at hHu ⊢
            intro h0
            apply hHu
            change f (H, u) - c * (symClosure G r : Expr p q V) (H, u) = 0
            have hsym0 : (symClosure G r : Expr p q V) (H, u) = 0 := by
              by_contra hne
              exact ((remark_6 G r).2 f hf hc0 H u hne) h0
            rw [h0, hsym0, mul_zero, sub_zero]
          · intro heq
            have hmem : (G, r) ∈ f'.support := heq ▸ hGr
            rw [Finsupp.mem_support_iff] at hmem
            apply hmem
            change f (G, r) - c * (symClosure G r : Expr p q V) (G, r) = 0
            have h1 : (symClosure G r : Expr p q V) (G, r) = 1 := by
              rw [symClosure_apply,
                ite_eq_left (⟨⟨1, one_smul _ _⟩, rfl⟩ : (∃ π : Equiv.Perm V, π • G = G) ∧ r = r)]
            rw [h1, mul_one, sub_self]
        have hlt : f'.support.card < k := hcard ▸ Finset.card_lt_card hsub
        obtain ⟨S', β', hS'sub, hf'eq⟩ := ih _ hlt f' hf' rfl
        have hnotmem : (G, r) ∉ S' := by
          intro hmem
          have h1 := hS'sub hmem
          rw [Finsupp.mem_support_iff] at h1
          apply h1
          change f (G, r) - c * (symClosure G r : Expr p q V) (G, r) = 0
          have h1s : (symClosure G r : Expr p q V) (G, r) = 1 := by
            rw [symClosure_apply,
              ite_eq_left (⟨⟨1, one_smul _ _⟩, rfl⟩ : (∃ π : Equiv.Perm V, π • G = G) ∧ r = r)]
          rw [h1s, mul_one, sub_self]
        refine ⟨insert (G, r) S', fun x ↦ if x = (G, r) then c else β' x, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hxS'
          · exact hGr
          · exact hsub.1 (hS'sub hxS')
        · rw [Finset.sum_insert hnotmem]
          simp only [↓reduceIte]
          have hsum_eq : ∑ gr ∈ S', (if gr = (G, r) then c else β' gr) •
              (symClosure gr.1 gr.2 : Expr p q V) =
              ∑ gr ∈ S', β' gr • (symClosure gr.1 gr.2 : Expr p q V) := by
            refine Finset.sum_congr rfl fun gr hgr ↦ ?_
            have hne : gr ≠ (G, r) := fun heq ↦ hnotmem (heq ▸ hgr)
            rw [ite_eq_right hne]
          rw [hsum_eq, ← hf'eq]
          simp [f']
  exact hrec _ f hf rfl

end Expr

end Expressions

section CircuitToExpr

variable {p q d n : ℕ}

/-- Subset of inputs read by `AND` gate `g`. -/
@[expose] def ModModAndCircuit.andSupport (C : ModModAndCircuit p q d n)
    (g : Fin C.numAnd) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ 0 < C.andWires g i

theorem ModModAndCircuit.mem_andSupport_iff (C : ModModAndCircuit p q d n)
    (g : Fin C.numAnd) (i : Fin n) :
    i ∈ C.andSupport g ↔ 0 < C.andWires g i := by
  simp [ModModAndCircuit.andSupport]

theorem ModModAndCircuit.andSupport_card_le (C : ModModAndCircuit p q d n)
    (g : Fin C.numAnd) : (C.andSupport g).card ≤ d := by
  have h1 : (C.andSupport g).card ≤ ∑ i ∈ C.andSupport g, C.andWires g i := by
    calc
      (C.andSupport g).card = ∑ _i ∈ C.andSupport g, 1 := by simp
      _ ≤ ∑ i ∈ C.andSupport g, C.andWires g i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact (Finset.mem_filter.1 hi).2
  have h2 : ∑ i ∈ C.andSupport g, C.andWires g i ≤ ∑ i : Fin n, C.andWires g i :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
  exact (h1.trans h2).trans (C.and_deg_le g)

theorem ModModAndCircuit.evalAnd_eq_forall_mem (C : ModModAndCircuit p q d n)
    (g : Fin C.numAnd) (x : Fin n → Bool) :
    C.evalAnd g x = decide (∀ i ∈ C.andSupport g, x i = true) := by
  simp only [ModModAndCircuit.evalAnd, ModModAndCircuit.andSupport, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- Hypergraph representing the non-constant monomials of level-2 `MOD_p` gate `j`. -/
@[expose] def ModModAndCircuit.gateHypergraph (C : ModModAndCircuit p q d n)
    (j : Fin C.numModP) : LabeledHypergraph p (Fin n) :=
  ∑ g ∈ Finset.univ.filter fun g : Fin C.numAnd ↦ (C.andSupport g).Nonempty,
    LabeledHypergraph.single (C.andSupport g) (C.modPWires j g : ZMod p)

/-- Constant term contributed by `0`-input `AND` gates to level-2 `MOD_p` gate `j`. -/
@[expose] def ModModAndCircuit.gateConst (C : ModModAndCircuit p q d n)
    (j : Fin C.numModP) : ZMod p :=
  ∑ g ∈ Finset.univ.filter fun g : Fin C.numAnd ↦ ¬ (C.andSupport g).Nonempty,
    (C.modPWires j g : ZMod p)

theorem ModModAndCircuit.gateHypergraph_isBounded (C : ModModAndCircuit p q d n)
    (j : Fin C.numModP) : (C.gateHypergraph j).IsBounded d := by
  intro e he
  classical
  unfold ModModAndCircuit.gateHypergraph
  induction (Finset.univ.filter fun g : Fin C.numAnd ↦ (C.andSupport g).Nonempty)
      using Finset.induction_on with
  | empty => simp
  | @insert g s hg ih =>
    rw [Finset.sum_insert hg, LabeledHypergraph.add_lam]
    have h1 := LabeledHypergraph.isBounded_single (C.andSupport g) (C.andSupport_card_le g)
      (C.modPWires j g : ZMod p) e he
    rw [h1, ih, zero_add]

theorem ModModAndCircuit.sumModP_eq_gateHypergraph_eval (C : ModModAndCircuit p q d n)
    (j : Fin C.numModP) (x : Fin n → Bool) :
    C.sumModP j x = (C.gateHypergraph j).eval x + C.gateConst j := by
  unfold ModModAndCircuit.sumModP ModModAndCircuit.gateHypergraph ModModAndCircuit.gateConst
  let P := fun g : Fin C.numAnd ↦ (C.andSupport g).Nonempty
  have hsplit : (∑ g : Fin C.numAnd, (C.modPWires j g : ZMod p) *
      if C.evalAnd g x then 1 else 0) =
      (∑ g ∈ Finset.univ.filter P, (C.modPWires j g : ZMod p) *
        if C.evalAnd g x then 1 else 0) +
      (∑ g ∈ Finset.univ.filter (fun g ↦ ¬ P g), (C.modPWires j g : ZMod p) *
        if C.evalAnd g x then 1 else 0) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ P _).symm
  rw [hsplit]
  congr 1
  · have heval : ∀ (s : Finset (Fin C.numAnd)),
        (∀ g ∈ s, (C.andSupport g).Nonempty) →
        (∑ g ∈ s, LabeledHypergraph.single (C.andSupport g) (C.modPWires j g : ZMod p)).eval x =
          ∑ g ∈ s, (C.modPWires j g : ZMod p) * if C.evalAnd g x then 1 else 0 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp [LabeledHypergraph.eval_zero]
      | @insert g s hg ih =>
        rw [Finset.sum_insert hg, LabeledHypergraph.eval_add, Finset.sum_insert hg,
          ih (fun a ha ↦ hs a (Finset.mem_insert_of_mem ha))]
        congr 1
        rw [LabeledHypergraph.eval_single _ (hs g (Finset.mem_insert_self g s)),
          C.evalAnd_eq_forall_mem]
        by_cases hall : ∀ i ∈ C.andSupport g, x i = true
        · simp
        · simp
    exact (heval _ fun g hg ↦ (Finset.mem_filter.1 hg).2).symm
  · refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hnot : ¬ (C.andSupport g).Nonempty := (Finset.mem_filter.1 hg).2
    rw [Finset.not_nonempty_iff_eq_empty] at hnot
    have hev : C.evalAnd g x = true := by
      rw [C.evalAnd_eq_forall_mem, hnot]
      simp
    simp [hev]

/-- Shifted accepting residue set for gate `j` absorbing the constant term `gateConst j`. -/
@[expose] def ModModAndCircuit.shiftedAcc (C : ModModAndCircuit p q d n)
    (j : Fin C.numModP) : Finset (ZMod p) :=
  (C.modPAcc j).image fun r ↦ r - C.gateConst j

/-- Expression `Σ_q ∘ MOD_p ∘ AND_d` unfolding `C.sumOut`. -/
@[expose] noncomputable def ModModAndCircuit.toExpr (C : ModModAndCircuit p q d n) :
    Expr p q (Fin n) :=
  ∑ j : Fin C.numModP,
    (C.outWires j : ZMod q) • ∑ r ∈ C.shiftedAcc j, Finsupp.single (C.gateHypergraph j, r) 1

theorem ModModAndCircuit.evalModP_iff_mem_shiftedAcc (C : ModModAndCircuit p q d n)
    (j : Fin C.numModP) (x : Fin n → Bool) :
    C.evalModP j x = true ↔ (C.gateHypergraph j).eval x ∈ C.shiftedAcc j := by
  simp only [ModModAndCircuit.evalModP, decide_eq_true_eq, C.sumModP_eq_gateHypergraph_eval,
    ModModAndCircuit.shiftedAcc, Finset.mem_image]
  constructor
  · intro h
    refine ⟨(C.gateHypergraph j).eval x + C.gateConst j, h, by ring⟩
  · rintro ⟨r, hr, hsub⟩
    have : (C.gateHypergraph j).eval x + C.gateConst j = r := by
      rw [← hsub]; ring
    rwa [this]

theorem ModModAndCircuit.toExpr_eval (C : ModModAndCircuit p q d n) (x : Fin n → Bool) :
    C.toExpr.eval x = C.sumOut x := by
  classical
  simp only [ModModAndCircuit.toExpr, Expr.eval_finset_sum, Expr.eval_smul, ModModAndCircuit.sumOut]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb : (∑ r ∈ C.shiftedAcc j,
      Expr.eval (Finsupp.single (C.gateHypergraph j, r) (1 : ZMod q) : Expr p q (Fin n)) x) =
      if C.evalModP j x then 1 else 0 := by
    simp only [Expr.eval_single, one_mul, ← bSetVal_eq_sum_bVal, bSetVal,
      C.evalModP_iff_mem_shiftedAcc]
  rw [hb]

theorem ModModAndCircuit.toExpr_support_subset (C : ModModAndCircuit p q d n) :
    ∀ gr ∈ C.toExpr.support,
      ∃ j : Fin C.numModP, gr.1 = C.gateHypergraph j := by
  classical
  intro gr hgr
  rw [Finsupp.mem_support_iff] at hgr
  by_contra hnot
  push Not at hnot
  apply hgr
  simp only [ModModAndCircuit.toExpr, Finset.sum_apply', Finsupp.smul_apply,
    smul_eq_mul, Finsupp.single_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hzero : (∑ r ∈ C.shiftedAcc j, if (C.gateHypergraph j, r) = gr then (1 : ZMod q) else 0) =
      0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [ite_eq_right]
    intro heq
    exact hnot j (congrArg Prod.fst heq).symm
  rw [hzero, mul_zero]

theorem LabeledHypergraph.perm_smul_single {p : ℕ} {V : Type*} [DecidableEq V]
    (π : Equiv.Perm V) (e : Finset V) (c : ZMod p) :
    π • (LabeledHypergraph.single e c : LabeledHypergraph p V) =
      LabeledHypergraph.single (e.map π.toEmbedding) c := by
  ext f
  rw [LabeledHypergraph.perm_smul_lam, LabeledHypergraph.single_lam, LabeledHypergraph.single_lam]
  congr 1
  apply propext
  have heq : f.map π.symm.toEmbedding = e ↔ f = e.map π.toEmbedding := by
    constructor
    · intro h
      rw [← h, Finset.map_map]
      ext w; simp
    · intro h
      rw [h, Finset.map_map]
      ext w; simp
  constructor
  · rintro ⟨⟨v, hv⟩, h⟩
    obtain ⟨w, hw, _⟩ := Finset.mem_map.1 hv
    exact ⟨⟨w, hw⟩, heq.1 h⟩
  · rintro ⟨⟨v, hv⟩, h⟩
    exact ⟨⟨π.symm v, Finset.mem_map_of_mem _ hv⟩, heq.2 h⟩

theorem LabeledHypergraph.perm_smul_finset_sum {p : ℕ} {V ι : Type*} (π : Equiv.Perm V)
    (s : Finset ι) (g : ι → LabeledHypergraph p V) :
    π • ∑ i ∈ s, g i = ∑ i ∈ s, π • g i := by
  classical
  induction s using Finset.induction_on with
  | empty => ext e; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, LabeledHypergraph.perm_smul_add, Finset.sum_insert ha, ih]

theorem LabeledHypergraph.finset_sum_lam {p : ℕ} {V ι : Type*} (s : Finset ι)
    (g : ι → LabeledHypergraph p V) (e : Finset V) :
    (∑ i ∈ s, g i).lam e = ∑ i ∈ s, (g i).lam e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, LabeledHypergraph.add_lam, Finset.sum_insert ha, ih]

theorem LabeledHypergraph.eval_neg {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : LabeledHypergraph p V) (x : V → Bool) :
    (-G).eval x = -G.eval x := by
  have h : (-G + G).eval x = 0 := by simp [LabeledHypergraph.eval_zero]
  rw [LabeledHypergraph.eval_add] at h
  exact eq_neg_of_add_eq_zero_left h

theorem LabeledHypergraph.eval_finset_sum {p : ℕ} {V ι : Type*} [Fintype V] [DecidableEq V]
    (s : Finset ι) (g : ι → LabeledHypergraph p V) (x : V → Bool) :
    (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LabeledHypergraph.eval_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, LabeledHypergraph.eval_add, Finset.sum_insert ha, ih]

theorem ModModAndCircuit.toExpr_isSymmetric {C : ModModAndCircuit p q d n}
    (hC : C.IsSymmetric) : C.toExpr.IsSymmetric := by
  classical
  intro π
  obtain ⟨π₁, π₂, h1, h2, h3, h4⟩ := hC π⁻¹
  have hsupp : ∀ g : Fin C.numAnd,
      C.andSupport (π₁ g) = (C.andSupport g).map (π⁻¹).toEmbedding := by
    intro g
    ext i
    simp only [ModModAndCircuit.andSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hi
      refine ⟨π i, ?_, by simp⟩
      have heq := h1 g (π i)
      have hinv : π⁻¹ (π i) = i := by simp
      rw [hinv] at heq
      rwa [← heq]
    · rintro ⟨w, hw, rfl⟩
      rwa [h1 g w]
  have hne_iff : ∀ g : Fin C.numAnd,
      (C.andSupport (π₁ g)).Nonempty ↔ (C.andSupport g).Nonempty := fun g ↦ by
    rw [hsupp g, Finset.map_nonempty]
  have hconst : ∀ j : Fin C.numModP, C.gateConst (π₂ j) = C.gateConst j := by
    intro j
    simp only [ModModAndCircuit.gateConst, Finset.sum_filter]
    refine (Fintype.sum_equiv π₁ _ _ fun g ↦ ?_).symm
    simp only [hne_iff g, h2 j g]
  have hgraph : ∀ j : Fin C.numModP, C.gateHypergraph (π₂ j) = π⁻¹ • C.gateHypergraph j := by
    intro j
    simp only [ModModAndCircuit.gateHypergraph, Finset.sum_filter,
      LabeledHypergraph.perm_smul_finset_sum]
    refine (Fintype.sum_equiv π₁ _ _ fun g ↦ ?_).symm
    by_cases hg : (C.andSupport g).Nonempty
    · have hg' : (C.andSupport (π₁ g)).Nonempty := (hne_iff g).2 hg
      rw [ite_eq_left hg, ite_eq_left hg', LabeledHypergraph.perm_smul_single, hsupp g, h2 j g]
    · have hg' : ¬ (C.andSupport (π₁ g)).Nonempty := fun h ↦ hg ((hne_iff g).1 h)
      rw [ite_eq_right hg, ite_eq_right hg']
      ext e
      simp
  have hshifted : ∀ j : Fin C.numModP, C.shiftedAcc (π₂ j) = C.shiftedAcc j := by
    intro j
    simp only [ModModAndCircuit.shiftedAcc, h3 j, hconst j]
  simp only [ModModAndCircuit.toExpr, Expr.perm_smul_finset_sum, Expr.perm_smul_smul,
    Expr.perm_smul_single]
  refine (Fintype.sum_equiv π₂ _ _ fun j ↦ ?_).symm
  rw [h4 j, hshifted j]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hgraph' : π • C.gateHypergraph (π₂ j) = C.gateHypergraph j := by
    rw [hgraph j, smul_inv_smul]
  rw [hgraph']

theorem ModModAndCircuit.toExpr_support_isBounded (C : ModModAndCircuit p q d n)
    {G : LabeledHypergraph p (Fin n)} {r : ZMod p} (hmem : (G, r) ∈ C.toExpr.support) :
    G.IsBounded d := by
  obtain ⟨j, rfl⟩ := C.toExpr_support_subset (G, r) hmem
  exact C.gateHypergraph_isBounded j

theorem ModModAndCircuit.toExpr_orbit_card_le_numModP {C : ModModAndCircuit p q d n}
    (hC : C.IsSymmetric) {G : LabeledHypergraph p (Fin n)} {r : ZMod p}
    (hmem : (G, r) ∈ C.toExpr.support) :
    G.autGroup.index ≤ C.numModP := by
  classical
  have hsym := C.toExpr_isSymmetric hC
  have horb_sub : (MulAction.orbit (Equiv.Perm (Fin n)) G) ⊆
      ((Finset.univ.image C.gateHypergraph : Finset (LabeledHypergraph p (Fin n))) :
        Set (LabeledHypergraph p (Fin n))) := by
    intro H hH
    rcases hH with ⟨π, rfl⟩
    have hmem' : (π • G, r) ∈ C.toExpr.support := by
      rw [Finsupp.mem_support_iff] at hmem ⊢
      rwa [(Expr.isSymmetric_iff _).1 hsym π G r]
    obtain ⟨j, hj⟩ := C.toExpr_support_subset (π • G, r) hmem'
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj.symm⟩)
  have hidx_eq : G.autGroup.index = Nat.card (MulAction.orbit (Equiv.Perm (Fin n)) G) := by
    change (MulAction.stabilizer (Equiv.Perm (Fin n)) G).index = _
    rw [Subgroup.index_eq_card,
      Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (Equiv.Perm (Fin n)) G)]
  have hcard_orb : Nat.card (MulAction.orbit (Equiv.Perm (Fin n)) G) ≤
      (Finset.univ.image C.gateHypergraph).card := by
    let f : MulAction.orbit (Equiv.Perm (Fin n)) G →
        ↥(Finset.univ.image C.gateHypergraph : Finset (LabeledHypergraph p (Fin n))) :=
      fun x ↦ ⟨x.1, horb_sub x.2⟩
    have hfinj : Function.Injective f := by
      intro x y h
      exact Subtype.ext (congrArg
        (fun z : ↥(Finset.univ.image C.gateHypergraph) ↦ (z : LabeledHypergraph p (Fin n))) h)
    have hle := Nat.card_le_card_of_injective f hfinj
    rw [Nat.card_eq_fintype_card (α := ↥(Finset.univ.image C.gateHypergraph)),
      Fintype.card_coe (Finset.univ.image C.gateHypergraph)] at hle
    exact hle
  rw [hidx_eq]
  exact hcard_orb.trans (Finset.card_image_le.trans (by simp))

end CircuitToExpr

section PrimeEqualDegreeBound

variable {p : ℕ} {V : Type*}

/-- Hypergraph part of multiplying `(H₁ + c₁)` and `(H₂ + c₂)` as multilinear functions over
`{0, 1} ^ V`. -/
@[expose] noncomputable def polyMulHypergraph [Fintype V] [DecidableEq V]
    (H₁ H₂ : LabeledHypergraph p V) (c₁ c₂ : ZMod p) : LabeledHypergraph p V :=
  c₂ • H₁ + c₁ • H₂ +
    ∑ e₁ ∈ Finset.univ.filter (fun e ↦ H₁.lam e ≠ 0),
      ∑ e₂ ∈ Finset.univ.filter (fun e ↦ H₂.lam e ≠ 0),
        LabeledHypergraph.single (e₁ ∪ e₂) (H₁.lam e₁ * H₂.lam e₂)

private theorem polyMulHypergraph_eq_univ_sum [Fintype V] [DecidableEq V]
    (H₁ H₂ : LabeledHypergraph p V) (c₁ c₂ : ZMod p) :
    polyMulHypergraph H₁ H₂ c₁ c₂ =
      c₂ • H₁ + c₁ • H₂ +
        ∑ e₁ : Finset V, ∑ e₂ : Finset V,
          LabeledHypergraph.single (e₁ ∪ e₂) (H₁.lam e₁ * H₂.lam e₂) := by
  classical
  unfold polyMulHypergraph
  congr 1
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
  by_cases h1 : H₁.lam e₁ = 0
  · rw [ite_eq_right (by simp [h1]), h1]
    exact (Finset.sum_eq_zero fun e₂ _ ↦ by
      ext f; simp [LabeledHypergraph.single_lam]).symm
  · rw [ite_eq_left h1]
    refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
    by_cases h2 : H₂.lam e₂ = 0
    · rw [ite_eq_right (by simp [h2]), h2]
      ext f; simp [LabeledHypergraph.single_lam]
    · rw [ite_eq_left h2]

theorem polyMulHypergraph_isBounded [Fintype V] [DecidableEq V] {d₁ d₂ : ℕ}
    {H₁ H₂ : LabeledHypergraph p V} (h₁ : H₁.IsBounded d₁) (h₂ : H₂.IsBounded d₂)
    (c₁ c₂ : ZMod p) :
    (polyMulHypergraph H₁ H₂ c₁ c₂).IsBounded (d₁ + d₂) := by
  rw [polyMulHypergraph_eq_univ_sum]
  refine LabeledHypergraph.IsBounded.add
    (LabeledHypergraph.IsBounded.add (h₁.smul c₂ |>.mono (by omega))
      (h₂.smul c₁ |>.mono (by omega))) ?_
  intro e he
  simp only [LabeledHypergraph.finset_sum_lam]
  refine Finset.sum_eq_zero fun e₁ _ ↦ Finset.sum_eq_zero fun e₂ _ ↦ ?_
  by_cases hcard₁ : d₁ < e₁.card
  · simp [h₁ e₁ hcard₁]
  · by_cases hcard₂ : d₂ < e₂.card
    · simp [h₂ e₂ hcard₂]
    · have hun : (e₁ ∪ e₂).card ≤ d₁ + d₂ :=
        (Finset.card_union_le e₁ e₂).trans (by omega)
      exact LabeledHypergraph.isBounded_single (e₁ ∪ e₂) hun _ e he

theorem polyMulHypergraph_eval [Fintype V] [DecidableEq V]
    (H₁ H₂ : LabeledHypergraph p V) (c₁ c₂ : ZMod p) (x : V → Bool) :
    (polyMulHypergraph H₁ H₂ c₁ c₂).eval x + c₁ * c₂ =
      (H₁.eval x + c₁) * (H₂.eval x + c₂) := by
  rw [polyMulHypergraph_eq_univ_sum, LabeledHypergraph.eval_add,
    LabeledHypergraph.eval_add, LabeledHypergraph.eval_smul, LabeledHypergraph.eval_smul]
  have hsum_prod :
      (∑ e₁ : Finset V, ∑ e₂ : Finset V,
        LabeledHypergraph.single (e₁ ∪ e₂) (H₁.lam e₁ * H₂.lam e₂)).eval x =
        H₁.eval x * H₂.eval x := by
    rw [LabeledHypergraph.eval_finset_sum]
    simp_rw [LabeledHypergraph.eval_finset_sum]
    conv_rhs =>
      rw [LabeledHypergraph.eval_eq_sum, LabeledHypergraph.eval_eq_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
    by_cases he₁ : e₁ = ∅
    · subst he₁
      simp [H₁.lam_empty, LabeledHypergraph.eval_eq_sum, LabeledHypergraph.single_lam]
    by_cases he₂ : e₂ = ∅
    · subst he₂
      simp [H₂.lam_empty, LabeledHypergraph.eval_eq_sum, LabeledHypergraph.single_lam]
    have hne : (e₁ ∪ e₂).Nonempty := Finset.Nonempty.inl (Finset.nonempty_iff_ne_empty.2 he₁)
    rw [LabeledHypergraph.eval_single (e₁ ∪ e₂) hne]
    by_cases h1 : ∀ v ∈ e₁, x v = true
    · by_cases h2 : ∀ v ∈ e₂, x v = true
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left]
        intro v hv
        rcases Finset.mem_union.1 hv with hv1 | hv2
        · exact h1 v hv1
        · exact h2 v hv2
      · have hnot : ¬ ∀ v ∈ e₁ ∪ e₂, x v = true := fun h ↦
          h2 fun v hv ↦ h v (Finset.mem_union_right e₁ hv)
        rw [ite_eq_right hnot, ite_eq_left h1, ite_eq_right h2, mul_zero]
    · have hnot : ¬ ∀ v ∈ e₁ ∪ e₂, x v = true := fun h ↦
        h1 fun v hv ↦ h v (Finset.mem_union_left e₂ hv)
      rw [ite_eq_right hnot, ite_eq_right h1, zero_mul]
  rw [hsum_prod]
  ring

theorem perm_smul_polyMulHypergraph [Fintype V] [DecidableEq V] (π : Equiv.Perm V)
    (H₁ H₂ : LabeledHypergraph p V) (c₁ c₂ : ZMod p) :
    π • polyMulHypergraph H₁ H₂ c₁ c₂ = polyMulHypergraph (π • H₁) (π • H₂) c₁ c₂ := by
  rw [polyMulHypergraph_eq_univ_sum, polyMulHypergraph_eq_univ_sum,
    LabeledHypergraph.perm_smul_add, LabeledHypergraph.perm_smul_add,
    LabeledHypergraph.perm_smul_smul, LabeledHypergraph.perm_smul_smul,
    LabeledHypergraph.perm_smul_finset_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.finsetCongr π) _ _ fun e₁ ↦ ?_
  rw [LabeledHypergraph.perm_smul_finset_sum]
  refine Fintype.sum_equiv (Equiv.finsetCongr π) _ _ fun e₂ ↦ ?_
  rw [LabeledHypergraph.perm_smul_single, Equiv.finsetCongr_apply, Equiv.finsetCongr_apply,
    Finset.map_union, LabeledHypergraph.perm_smul_lam_map, LabeledHypergraph.perm_smul_lam_map]

/-- Iterated polynomial power `(H + c) ^ k` represented as
`(polyPow H c k).1 + (polyPow H c k).2`. -/
@[expose] noncomputable def polyPow [Fintype V] [DecidableEq V]
    (H : LabeledHypergraph p V) (c : ZMod p) : ℕ → LabeledHypergraph p V × ZMod p
  | 0 => (0, 1)
  | k + 1 =>
    let q := polyPow H c k
    (polyMulHypergraph q.1 H q.2 c, q.2 * c)

theorem polyPow_eval [Fintype V] [DecidableEq V]
    (H : LabeledHypergraph p V) (c : ZMod p) (k : ℕ) (x : V → Bool) :
    (polyPow H c k).1.eval x + (polyPow H c k).2 = (H.eval x + c) ^ k := by
  induction k with
  | zero => simp [polyPow, LabeledHypergraph.eval_zero]
  | succ k ih =>
    simp only [polyPow, pow_succ]
    rw [polyMulHypergraph_eval, ih]

theorem polyPow_isBounded [Fintype V] [DecidableEq V] {d : ℕ}
    {H : LabeledHypergraph p V} (hH : H.IsBounded d) (c : ZMod p) (k : ℕ) :
    (polyPow H c k).1.IsBounded (k * d) := by
  induction k with
  | zero => simp [polyPow, LabeledHypergraph.isBounded_zero]
  | succ k ih =>
    simp only [polyPow, Nat.add_one_mul]
    exact polyMulHypergraph_isBounded ih hH _ c

theorem perm_smul_polyPow [Fintype V] [DecidableEq V] (π : Equiv.Perm V)
    (H : LabeledHypergraph p V) (c : ZMod p) (k : ℕ) :
    π • (polyPow H c k).1 = (polyPow (π • H) c k).1 ∧
      (polyPow H c k).2 = (polyPow (π • H) c k).2 := by
  induction k with
  | zero =>
    simp only [polyPow, and_true]
    ext e; simp
  | succ k ih =>
    simp only [polyPow]
    refine ⟨?_, congrArg (· * c) ih.2⟩
    rw [perm_smul_polyMulHypergraph, ih.1, ih.2]

/-- When `p = q` is prime, the outer sum of any symmetric `MOD_p ∘ MOD_p ∘ AND_d` circuit is
represented as `H.eval x + c` for a genuine `((p - 1) * d)`-bounded pseudo-clique `H`. -/
theorem sumOut_eq_eval_pseudoClique_of_prime {p d n : ℕ} [Fact p.Prime]
    (C : ModModAndCircuit p p d n) (hC : C.IsSymmetric) :
    ∃ (H : LabeledHypergraph p (Fin n)) (c : ZMod p),
      H.IsPseudoClique ∧ H.IsBounded ((p - 1) * d) ∧
        ∀ x : Fin n → Bool, C.sumOut x = H.eval x + c := by
  classical
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
  let term : Fin C.numModP → ZMod p → LabeledHypergraph p (Fin n) × ZMod p := fun j r ↦
    let powr := polyPow (C.gateHypergraph j) (-r) (p - 1)
    (-powr.1, 1 - powr.2)
  let Htot : LabeledHypergraph p (Fin n) :=
    ∑ j : Fin C.numModP, (C.outWires j : ZMod p) • ∑ r ∈ C.shiftedAcc j, (term j r).1
  let ctot : ZMod p :=
    ∑ j : Fin C.numModP, (C.outWires j : ZMod p) * ∑ r ∈ C.shiftedAcc j, (term j r).2
  refine ⟨Htot, ctot, ?_, ?_, ?_⟩
  · rw [LabeledHypergraph.isPseudoClique_iff_autGroup, eq_top_iff]
    intro π _
    rw [LabeledHypergraph.mem_autGroup_iff]
    obtain ⟨π₁, π₂, h1', h2', h3', h4'⟩ := hC π⁻¹
    have hsupp' : ∀ g : Fin C.numAnd,
        C.andSupport (π₁ g) = (C.andSupport g).map (π⁻¹).toEmbedding := by
      intro g
      ext i
      simp only [ModModAndCircuit.andSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hi
        refine ⟨π i, ?_, by simp⟩
        have heq := h1' g (π i)
        have hinv : π⁻¹ (π i) = i := by simp
        rw [hinv] at heq
        rwa [← heq]
      · rintro ⟨w, hw, rfl⟩
        rwa [h1' g w]
    have hne_iff : ∀ g : Fin C.numAnd,
        (C.andSupport (π₁ g)).Nonempty ↔ (C.andSupport g).Nonempty := fun g ↦ by
      rw [hsupp' g, Finset.map_nonempty]
    have hconst : ∀ j : Fin C.numModP, C.gateConst (π₂ j) = C.gateConst j := by
      intro j
      simp only [ModModAndCircuit.gateConst, Finset.sum_filter]
      refine (Fintype.sum_equiv π₁ _ _ fun g ↦ ?_).symm
      simp only [hne_iff g, h2' j g]
    have hgraph : ∀ j : Fin C.numModP, C.gateHypergraph (π₂ j) = π⁻¹ • C.gateHypergraph j := by
      intro j
      simp only [ModModAndCircuit.gateHypergraph, Finset.sum_filter,
        LabeledHypergraph.perm_smul_finset_sum]
      refine (Fintype.sum_equiv π₁ _ _ fun g ↦ ?_).symm
      by_cases hg : (C.andSupport g).Nonempty
      · have hg' : (C.andSupport (π₁ g)).Nonempty := (hne_iff g).2 hg
        rw [ite_eq_left hg, ite_eq_left hg', LabeledHypergraph.perm_smul_single, hsupp' g, h2' j g]
      · have hg' : ¬ (C.andSupport (π₁ g)).Nonempty := fun h ↦ hg ((hne_iff g).1 h)
        rw [ite_eq_right hg, ite_eq_right hg']
        ext e; simp
    have hshifted : ∀ j : Fin C.numModP, C.shiftedAcc (π₂ j) = C.shiftedAcc j := by
      intro j
      simp only [ModModAndCircuit.shiftedAcc, h3' j, hconst j]
    dsimp only [Htot]
    rw [LabeledHypergraph.perm_smul_finset_sum]
    refine (Fintype.sum_equiv π₂ _ _ fun j ↦ ?_).symm
    rw [LabeledHypergraph.perm_smul_smul, h4' j, hshifted j,
      LabeledHypergraph.perm_smul_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [term]
    have hpow := (perm_smul_polyPow π (C.gateHypergraph (π₂ j)) (-r) (p - 1)).1
    have hgr' : π • C.gateHypergraph (π₂ j) = C.gateHypergraph j := by
      rw [hgraph j, smul_inv_smul]
    rw [hgr'] at hpow
    rw [← hpow]
    ext e; simp
  · have hsum_bd : ∀ {ι : Type} (s : Finset ι) (g : ι → LabeledHypergraph p (Fin n)),
        (∀ i ∈ s, (g i).IsBounded ((p - 1) * d)) →
        (∑ i ∈ s, g i).IsBounded ((p - 1) * d) := by
      intro ι s g hg
      induction s using Finset.induction_on with
      | empty => simp [LabeledHypergraph.isBounded_zero]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    refine hsum_bd Finset.univ (fun j ↦ (C.outWires j : ZMod p) •
      ∑ r ∈ C.shiftedAcc j, (term j r).1) fun j _ ↦ ?_
    refine LabeledHypergraph.IsBounded.smul _
      (hsum_bd (C.shiftedAcc j) (fun r ↦ (term j r).1) fun r _ ↦ ?_)
    intro e he
    simp only [term, LabeledHypergraph.neg_lam]
    rw [polyPow_isBounded (C.gateHypergraph_isBounded j) (-r) (p - 1) e he, neg_zero]
  · intro x
    dsimp only [Htot, ctot]
    rw [LabeledHypergraph.eval_finset_sum, ← Finset.sum_add_distrib]
    simp only [ModModAndCircuit.sumOut]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LabeledHypergraph.eval_smul, LabeledHypergraph.eval_finset_sum, ← mul_add,
      ← Finset.sum_add_distrib]
    congr 1
    have hb : (∑ r ∈ C.shiftedAcc j, ((term j r).1.eval x + (term j r).2)) =
        if C.evalModP j x then 1 else 0 := by
      have hterm_eq : ∀ r : ZMod p,
          (term j r).1.eval x + (term j r).2 = bVal ((C.gateHypergraph j).eval x) r := by
        intro r
        dsimp only [term, bVal]
        rw [LabeledHypergraph.eval_neg]
        have hev := polyPow_eval (C.gateHypergraph j) (-r) (p - 1) x
        have hsub : -(polyPow (C.gateHypergraph j) (-r) (p - 1)).1.eval x +
            (1 - (polyPow (C.gateHypergraph j) (-r) (p - 1)).2) =
            1 - ((C.gateHypergraph j).eval x - r) ^ (p - 1) := by
          rw [← sub_eq_add_neg] at hev
          linear_combination -hev
        rw [hsub]
        by_cases hy : (C.gateHypergraph j).eval x = r
        · rw [ite_eq_left hy, hy, sub_self, zero_pow hp1, sub_zero]
        · have hne : (C.gateHypergraph j).eval x - r ≠ 0 := sub_ne_zero.2 hy
          rw [ite_eq_right hy, ZMod.pow_card_sub_one_eq_one hne, sub_self]
      simp_rw [hterm_eq]
      simp only [← bSetVal_eq_sum_bVal, bSetVal, C.evalModP_iff_mem_shiftedAcc]
    rw [hb]

end PrimeEqualDegreeBound

end Papers.lipics_stacs_2025_58

