module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaqiao Li, "Undecidability of Polynomial
   Inequalities in Subset Densities and Additive Energies", arXiv:2505.07378 (v1),
   https://arxiv.org/abs/2505.07378, DOI: https://doi.org/10.1016/j.tcs.2026.115911. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-!
# Core Definitions for Linear-Form, Quantum, and Signed Systems (`arXiv:2505.07378v1`)

Foundational types and algebraic operations (`LinearForm`, `LinearFormSystem`,
`QuantumLinearForm`, `SignedLinearFormSystem`) for Yaqiao Li, *Undecidability of Polynomial
Inequalities in Subset Densities and Additive Energies*.
-/

@[expose] public section

namespace Papers.arxiv_2505_07378

open scoped BigOperators Finset

/-- A formal integer linear form on `k` group variables `g_1, ..., g_k`. -/
abbrev LinearForm (k : ℕ) : Type := Fin k → ℤ

namespace LinearForm

section Eval

variable {k : ℕ} {G : Type*} [AddCommGroup G]

/-- Evaluates `f : LinearForm k` on `g : Fin k → G` via `∑ i : Fin k, f i • g i`. -/
def eval (f : LinearForm k) (g : Fin k → G) : G := ∑ i : Fin k, f i • g i

/-- Definitional unfolding of `LinearForm.eval`. -/
theorem eval_def (f : LinearForm k) (g : Fin k → G) : f.eval g = ∑ i : Fin k, f i • g i := rfl

@[simp, grind =]
theorem eval_zero (g : Fin k → G) : (0 : LinearForm k).eval g = 0 := by simp [eval]

/-- Linearity of `LinearForm.eval` under addition of forms. -/
theorem eval_add (f₁ f₂ : LinearForm k) (g : Fin k → G) :
    (f₁ + f₂).eval g = f₁.eval g + f₂.eval g := by simp [eval, add_zsmul, Finset.sum_add_distrib]

/-- Linearity of `LinearForm.eval` under negation of forms. -/
theorem eval_neg (f : LinearForm k) (g : Fin k → G) : (-f).eval g = -f.eval g := by
  simp [eval, Finset.sum_neg_distrib]

/-- Linearity of `LinearForm.eval` under subtraction of forms. -/
theorem eval_sub (f₁ f₂ : LinearForm k) (g : Fin k → G) :
    (f₁ - f₂).eval g = f₁.eval g - f₂.eval g := by
  rw [sub_eq_add_neg, eval_add, eval_neg, ← sub_eq_add_neg]

/-- Linearity of `LinearForm.eval` under `ℤ`-scalar multiplication. -/
theorem eval_zsmul (c : ℤ) (f : LinearForm k) (g : Fin k → G) :
    (c • f).eval g = c • f.eval g := by simp [eval, mul_zsmul, Finset.smul_sum]

/-- Linearity of `LinearForm.eval` over finite sums of forms. -/
theorem eval_sum {ι : Type*} (s : Finset ι) (F : ι → LinearForm k) (g : Fin k → G) :
    (∑ a ∈ s, F a).eval g = ∑ a ∈ s, (F a).eval g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, eval_add, ih, Finset.sum_insert has]

@[simp, grind =]
theorem eval_single (j : Fin k) (c : ℤ) (g : Fin k → G) : eval (Pi.single j c) g = c • g j := by
  rw [eval, Fintype.sum_eq_single j (fun i hij ↦ by simp [Pi.single_eq_of_ne hij])]; simp

end Eval

/-- Evaluation of a linear form commutes with any additive equivalence `e : G₁ ≃+ G₂`. -/
theorem eval_map_addEquiv {k : ℕ} {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (e : G₁ ≃+ G₂) (f : LinearForm k) (g : Fin k → G₁) :
    f.eval (e ∘ g) = e (f.eval g) := by simp [eval, map_sum, map_zsmul]

/-- Substitutes `Φ : Fin k → LinearForm m` for the `k` variables of `f : LinearForm k`. -/
def compForms {k m : ℕ} (Φ : Fin k → LinearForm m) (f : LinearForm k) : LinearForm m :=
  ∑ i : Fin k, f i • Φ i

/-- Definitional unfolding of `LinearForm.compForms`. -/
theorem compForms_def {k m : ℕ} (Φ : Fin k → LinearForm m) (f : LinearForm k) :
    f.compForms Φ = ∑ i : Fin k, f i • Φ i := rfl

@[simp, grind =]
theorem eval_compForms {k m : ℕ} {G : Type*} [AddCommGroup G] (Φ : Fin k → LinearForm m)
    (f : LinearForm k) (h : Fin m → G) :
    (f.compForms Φ).eval h = f.eval fun i ↦ (Φ i).eval h := by
  rw [compForms, eval_sum]; exact Finset.sum_congr rfl fun i _ ↦ eval_zsmul (f i) (Φ i) h

/-- Pulls back `f : LinearForm k` along a variable map `σ : Fin k → Fin m`. -/
def reindex {k m : ℕ} (σ : Fin k → Fin m) (f : LinearForm k) : LinearForm m :=
  f.compForms fun i ↦ Pi.single (σ i) 1

/-- Definitional unfolding of `LinearForm.reindex`. -/
theorem reindex_def {k m : ℕ} (σ : Fin k → Fin m) (f : LinearForm k) :
    f.reindex σ = f.compForms fun i ↦ Pi.single (σ i) 1 := rfl

@[simp, grind =]
theorem eval_reindex {k m : ℕ} {G : Type*} [AddCommGroup G] (σ : Fin k → Fin m)
    (f : LinearForm k) (h : Fin m → G) :
    (f.reindex σ).eval h = f.eval (h ∘ σ) := by simp [reindex]; rfl

end LinearForm

/-- A finite system `L` of integer linear forms on `k` variables. -/
abbrev LinearFormSystem (k : ℕ) : Type := Finset (LinearForm k)

namespace LinearFormSystem

section HoldsIn

variable {k : ℕ} {G : Type*} [AddCommGroup G]

/-- `LinearFormSystem.HoldsIn L A g` asserts `f.eval g ∈ A` for every `f ∈ L`. -/
def HoldsIn (L : LinearFormSystem k) (A : Finset G) (g : Fin k → G) : Prop :=
  ∀ f ∈ L, f.eval g ∈ A

/-- Decidability of `LinearFormSystem.HoldsIn` when `[DecidableEq G]`. -/
instance instDecidableHoldsIn [DecidableEq G] (L : LinearFormSystem k) (A : Finset G)
    (g : Fin k → G) : Decidable (HoldsIn L A g) :=
  inferInstanceAs (Decidable (∀ f ∈ L, f.eval g ∈ A))

/-- Definitional unfolding of `LinearFormSystem.HoldsIn`. -/
theorem holdsIn_def (L : LinearFormSystem k) (A : Finset G) (g : Fin k → G) :
    HoldsIn L A g = (∀ f ∈ L, f.eval g ∈ A) := rfl

@[simp]
theorem holdsIn_empty (A : Finset G) (g : Fin k → G) : HoldsIn (∅ : LinearFormSystem k) A g := by
  simp [HoldsIn]

@[simp, grind =]
theorem holdsIn_insert (f : LinearForm k) (L : LinearFormSystem k) (A : Finset G)
    (g : Fin k → G) :
    HoldsIn (insert f L) A g ↔ f.eval g ∈ A ∧ HoldsIn L A g := by simp [HoldsIn]

@[simp, grind =]
theorem holdsIn_union (L₁ L₂ : LinearFormSystem k) (A : Finset G) (g : Fin k → G) :
    HoldsIn (L₁ ∪ L₂) A g ↔ HoldsIn L₁ A g ∧ HoldsIn L₂ A g := by
  simp only [HoldsIn, Finset.mem_union, or_imp, forall_and]

@[simp, grind =]
theorem holdsIn_singleton (f : LinearForm k) (A : Finset G) (g : Fin k → G) :
    HoldsIn ({f} : LinearFormSystem k) A g ↔ f.eval g ∈ A := by simp [HoldsIn]

end HoldsIn

end LinearFormSystem

/-- A formal product `L_1 · ... · L_r` of linear-form systems on `k` variables. -/
abbrev QuantumLinearForm (k : ℕ) : Type := List (LinearFormSystem k)

/-- A system of positive (`f(g) ∈ A`) and negated (`¬ h(g) ∈ A`) integer linear forms on `k`
variables. -/
@[ext]
structure SignedLinearFormSystem (k : ℕ) where
  /-- Positive linear forms required to evaluate inside `A`. -/
  pos : Finset (LinearForm k)
  /-- Negated linear forms required to evaluate outside `A`. -/
  neg : Finset (LinearForm k)
  deriving DecidableEq

namespace SignedLinearFormSystem

section Basic

variable {k : ℕ} {G : Type*} [AddCommGroup G]

/-- `S.HoldsIn A g` holds when all `f ∈ S.pos` evaluate in `A` and all `h ∈ S.neg` evaluate
outside `A`. -/
def HoldsIn (S : SignedLinearFormSystem k) (A : Finset G) (g : Fin k → G) : Prop :=
  (∀ f ∈ S.pos, f.eval g ∈ A) ∧ ∀ f ∈ S.neg, f.eval g ∉ A

/-- Decidability of `SignedLinearFormSystem.HoldsIn` when `[DecidableEq G]`. -/
instance instDecidableHoldsIn [DecidableEq G] (S : SignedLinearFormSystem k) (A : Finset G)
    (g : Fin k → G) : Decidable (S.HoldsIn A g) :=
  inferInstanceAs (Decidable ((∀ f ∈ S.pos, f.eval g ∈ A) ∧ ∀ f ∈ S.neg, f.eval g ∉ A))

/-- Definitional unfolding of `SignedLinearFormSystem.HoldsIn`. -/
theorem holdsIn_def (S : SignedLinearFormSystem k) (A : Finset G) (g : Fin k → G) :
    S.HoldsIn A g = ((∀ f ∈ S.pos, f.eval g ∈ A) ∧ ∀ f ∈ S.neg, f.eval g ∉ A) := rfl

/-- Unfolding equivalence for `SignedLinearFormSystem.HoldsIn`. -/
@[grind =]
theorem holdsIn_iff {S : SignedLinearFormSystem k} {A : Finset G} {g : Fin k → G} :
    S.HoldsIn A g ↔ (∀ f ∈ S.pos, f.eval g ∈ A) ∧ ∀ f ∈ S.neg, f.eval g ∉ A := Iff.rfl

@[simp, grind =]
theorem holdsIn_empty_neg (L : LinearFormSystem k) (A : Finset G) (g : Fin k → G) :
    (⟨L, ∅⟩ : SignedLinearFormSystem k).HoldsIn A g ↔ LinearFormSystem.HoldsIn L A g := by
  simp [HoldsIn, LinearFormSystem.HoldsIn]

end Basic

/-- Componentwise union of two signed linear-form systems. -/
def union {k : ℕ} (S₁ S₂ : SignedLinearFormSystem k) : SignedLinearFormSystem k :=
  ⟨S₁.pos ∪ S₂.pos, S₁.neg ∪ S₂.neg⟩

/-- Definitional unfolding of `SignedLinearFormSystem.union`. -/
theorem union_def {k : ℕ} (S₁ S₂ : SignedLinearFormSystem k) :
    S₁.union S₂ = ⟨S₁.pos ∪ S₂.pos, S₁.neg ∪ S₂.neg⟩ := rfl

@[simp, grind =]
theorem holdsIn_union {k : ℕ} {G : Type*} [AddCommGroup G] (S₁ S₂ : SignedLinearFormSystem k)
    (A : Finset G) (g : Fin k → G) :
    (S₁.union S₂).HoldsIn A g ↔ S₁.HoldsIn A g ∧ S₂.HoldsIn A g := by
  simp only [union, holdsIn_iff, Finset.mem_union, or_imp, forall_and]; tauto

/-- Substitutes `Φ : Fin k → LinearForm m` into both positive and negated forms of `S`. -/
def compForms {k m : ℕ} (Φ : Fin k → LinearForm m) (S : SignedLinearFormSystem k) :
    SignedLinearFormSystem m := ⟨S.pos.image (·.compForms Φ), S.neg.image (·.compForms Φ)⟩

/-- Definitional unfolding of `SignedLinearFormSystem.compForms`. -/
theorem compForms_def {k m : ℕ} (Φ : Fin k → LinearForm m) (S : SignedLinearFormSystem k) :
    S.compForms Φ = ⟨S.pos.image (·.compForms Φ), S.neg.image (·.compForms Φ)⟩ := rfl

@[simp, grind =]
theorem holdsIn_compForms {k m : ℕ} {G : Type*} [AddCommGroup G] (Φ : Fin k → LinearForm m)
    (S : SignedLinearFormSystem k) (A : Finset G) (h : Fin m → G) :
    (S.compForms Φ).HoldsIn A h ↔ S.HoldsIn A (fun i ↦ (Φ i).eval h) := by simp [compForms, HoldsIn]

/-- Pulls back a signed system `S` along a variable map `σ : Fin k → Fin m`. -/
def reindex {k m : ℕ} (σ : Fin k → Fin m) (S : SignedLinearFormSystem k) :
    SignedLinearFormSystem m := ⟨S.pos.image (·.reindex σ), S.neg.image (·.reindex σ)⟩

/-- Definitional unfolding of `SignedLinearFormSystem.reindex`. -/
theorem reindex_def {k m : ℕ} (σ : Fin k → Fin m) (S : SignedLinearFormSystem k) :
    S.reindex σ = ⟨S.pos.image (·.reindex σ), S.neg.image (·.reindex σ)⟩ := rfl

@[simp, grind =]
theorem holdsIn_reindex {k m : ℕ} {G : Type*} [AddCommGroup G] (σ : Fin k → Fin m)
    (S : SignedLinearFormSystem k) (A : Finset G) (h : Fin m → G) :
    (S.reindex σ).HoldsIn A h ↔ S.HoldsIn A (h ∘ σ) := by simp [reindex, HoldsIn]

end SignedLinearFormSystem

end Papers.arxiv_2505_07378

end
