module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan L. Merzel, Ján Mináč, Tung T.
   Nguyen, Nguyễn Duy Tân, "On divisibility relation graphs", arXiv:2507.06873,
   https://arxiv.org/abs/2507.06873v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2507_06873.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Zero Up/Down Subspaces and Tensor Multiplication on Hypercubes

This file formalizes Section 3.2.4 of *On divisibility relation graphs* (`arXiv:2507.06873v1`)
under standard Lean axioms: the $\mathbb{C}$-linear subspaces
$V_m \subseteq \mathbb{C}^{\{0, 1\}^{2m}}$ of functions with vanishing strict lower and strict
upper sums (`zeroUpDownSpace`), their containment in the nullspace of the comparability
adjacency matrix of $\{0, 1\}^{2m}$, the injective bilinear tensor multiplication $V_{m_1}
\otimes_{\mathbb{C}} V_{m_2} \hookrightarrow
V_{m_1 + m_2}$, supermultiplicativity $\dim V_{m_1} \cdot \dim V_{m_2} \le \dim V_{m_1 + m_2}$,
and non-vacuity $\dim V_m \ge 1$ for all $m \in \mathbb{N}$.
-/

public section

namespace Papers.arxiv_2507_06873

open Finset BigOperators
open scoped Matrix TensorProduct Papers.arxiv_2507_06873

/-! ### Private comparability-sum helpers -/

private theorem comparabilityGraph_adjMatrix_mulVec_apply {P R : Type*} [PartialOrder P]
    [Fintype P] [DecidableLT P] [NonAssocSemiring R] (f : P → R) (a : P) :
    (((Order.comparabilityGraph P).adjMatrix R) *ᵥ f) a =
      (∑ b with b < a, f b) + (∑ b with a < b, f b) := by
  let _ : DecidableEq P := Classical.decEq P
  rw [SimpleGraph.adjMatrix_mulVec_apply]
  have hset : (Order.comparabilityGraph P).neighborFinset a =
      ({b : P | b < a} : Finset P) ∪ ({b : P | a < b} : Finset P) := by
    ext b; simp [SimpleGraph.mem_neighborFinset, Order.comparabilityGraph_adj, or_comm]
  have hdisj : Disjoint ({b : P | b < a} : Finset P) ({b : P | a < b} : Finset P) := by
    rw [Finset.disjoint_left]; intro b hb1 hb2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2; exact lt_asymm hb1 hb2
  rw [hset, Finset.sum_union hdisj]

private theorem sum_filter_lt_orderIso {P Q R : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] [DecidableLT P] [DecidableLT Q] [AddCommMonoid R]
    (e : P ≃o Q) (g : Q → R) (a : P) :
    (∑ b with b < a, g (e b)) = ∑ q with q < e a, g q := by
  rw [Finset.sum_filter, Finset.sum_filter,
    ← e.toEquiv.sum_comp (fun q ↦ if q < e a then g q else 0)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [e.lt_iff_lt]

private theorem sum_filter_gt_orderIso {P Q R : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] [DecidableLT P] [DecidableLT Q] [AddCommMonoid R]
    (e : P ≃o Q) (g : Q → R) (a : P) :
    (∑ b with a < b, g (e b)) = ∑ q with e a < q, g q := sum_filter_lt_orderIso e.dual g a

private theorem sum_filter_le_eq_sum_filter_lt_add {P R : Type*} [PartialOrder P] [Fintype P]
    [DecidableLE P] [DecidableLT P] [AddCommMonoid R] (f : P → R) (a : P) :
    (∑ x with x ≤ a, f x) = (∑ x with x < a, f x) + f a := by
  classical
  have hset : ({x : P | x ≤ a} : Finset P) = insert a ({x : P | x < a} : Finset P) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h ↦ (eq_or_lt_of_le h).imp_right id,
      fun h ↦ h.elim (fun h1 ↦ h1 ▸ le_rfl) le_of_lt⟩
  rw [hset, Finset.sum_insert (by simp), add_comm]

private theorem sum_lt_funcTensorProd_of_sum_gt_eq_zero {S₁ S₂ R : Type*} [PartialOrder S₁]
    [PartialOrder S₂] [Fintype S₁] [Fintype S₂] [DecidableLE S₁] [DecidableLT S₁]
    [DecidableLE S₂] [DecidableLT S₂] [Ring R] (g : S₁ → R) (h : S₂ → R)
    (α : S₁) (γ : S₂) (hγ : (∑ ε with ε < γ, h ε) = 0) :
    (∑ p : S₁ × S₂ with p < (α, γ), g p.1 * h p.2) = (∑ β with β < α, g β) * h γ := by
  have hprod : ({p : S₁ × S₂ | p ≤ (α, γ)} : Finset (S₁ × S₂)) =
      ({β : S₁ | β ≤ α} : Finset S₁) ×ˢ ({ε : S₂ | ε ≤ γ} : Finset S₂) := by
    ext ⟨β, ε⟩; simp [Prod.le_def]
  have hle : (∑ p : S₁ × S₂ with p ≤ (α, γ), g p.1 * h p.2) =
      (∑ β with β ≤ α, g β) * (∑ ε with ε ≤ γ, h ε) := by
    rw [hprod, Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_filter_le_eq_sum_filter_lt_add (fun p : S₁ × S₂ ↦ g p.1 * h p.2) (α, γ),
    sum_filter_le_eq_sum_filter_lt_add g α,
    sum_filter_le_eq_sum_filter_lt_add h γ, hγ, zero_add, add_mul] at hle
  exact add_right_cancel hle

private theorem sum_gt_funcTensorProd_of_sum_lt_eq_zero {S₁ S₂ R : Type*} [PartialOrder S₁]
    [PartialOrder S₂] [Fintype S₁] [Fintype S₂] [DecidableLE S₁] [DecidableLT S₁]
    [DecidableLE S₂] [DecidableLT S₂] [Ring R] (g : S₁ → R) (h : S₂ → R)
    (α : S₁) (γ : S₂) (hγ : (∑ ε with γ < ε, h ε) = 0) :
    (∑ p : S₁ × S₂ with (α, γ) < p, g p.1 * h p.2) = (∑ β with α < β, g β) * h γ :=
  sum_lt_funcTensorProd_of_sum_gt_eq_zero (S₁ := S₁ᵒᵈ) (S₂ := S₂ᵒᵈ) g h α γ hγ

/-! ### Zero up/down subspaces and tensor multiplication (Section 3.2.4) -/

/-- The $\mathbb{C}$-linear subspace $V_m \subseteq \mathbb{C}^{\{0, 1\}^{2m}}$ of functions whose
strict lower and strict upper sums vanish everywhere. -/
def zeroUpDownSpace (m : ℕ) : Submodule ℂ ((Fin (2 * m) → Fin 2) → ℂ) where
  carrier := {f | (∀ α, (∑ β with β < α, f β) = 0) ∧ (∀ α, (∑ β with α < β, f β) = 0)}
  add_mem' {_ _} hf hg :=
    ⟨fun α ↦ by simp [Finset.sum_add_distrib, hf.1 α, hg.1 α],
     fun α ↦ by simp [Finset.sum_add_distrib, hf.2 α, hg.2 α]⟩
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  smul_mem' _ {_} hf :=
    ⟨fun α ↦ by simp [← Finset.mul_sum, hf.1 α], fun α ↦ by simp [← Finset.mul_sum, hf.2 α]⟩

@[simp, grind =]
theorem mem_zeroUpDownSpace {m : ℕ} {f : (Fin (2 * m) → Fin 2) → ℂ} :
    f ∈ zeroUpDownSpace m ↔
      (∀ α, (∑ β with β < α, f β) = 0) ∧ (∀ α, (∑ β with α < β, f β) = 0) := Iff.rfl

/-- Every function in `zeroUpDownSpace m` lies in the nullspace of the complex adjacency matrix of
`Order.comparabilityGraph (Fin (2 * m) → Fin 2)`. -/
theorem adjMatrix_mulVec_eq_zero_of_mem_zeroUpDownSpace {m : ℕ}
    {f : (Fin (2 * m) → Fin 2) → ℂ} (hf : f ∈ zeroUpDownSpace m) :
    ((Order.comparabilityGraph (Fin (2 * m) → Fin 2)).adjMatrix ℂ) *ᵥ f = 0 := by
  ext α; rw [comparabilityGraph_adjMatrix_mulVec_apply, Pi.zero_apply, hf.1 α, hf.2 α, add_zero]

/-- `zeroUpDownSpace m` is contained in the kernel of the comparability adjacency operator. -/
theorem zeroUpDownSpace_le_ker_adjMatrix (m : ℕ) :
    zeroUpDownSpace m ≤
      LinearMap.ker
        (Matrix.toLin' ((Order.comparabilityGraph (Fin (2 * m) → Fin 2)).adjMatrix ℂ)) :=
  fun _ hf ↦ LinearMap.mem_ker.mpr
    (by simpa [Matrix.toLin'_apply] using adjMatrix_mulVec_eq_zero_of_mem_zeroUpDownSpace hf)

/-- Coordinate-splitting order isomorphism between `Fin (2 * (m₁ + m₂)) → Fin 2` and
`(Fin (2 * m₁) → Fin 2) × (Fin (2 * m₂) → Fin 2)`. -/
@[expose] def hypercubeSplitOrderIso (m₁ m₂ : ℕ) :
    (Fin (2 * (m₁ + m₂)) → Fin 2) ≃o (Fin (2 * m₁) → Fin 2) × (Fin (2 * m₂) → Fin 2) where
  toEquiv :=
    { toFun := fun α ↦
        (fun i ↦ α ((Fin.castAdd (2 * m₂) i).cast (Nat.mul_add 2 m₁ m₂).symm),
         fun j ↦ α ((Fin.natAdd (2 * m₁) j).cast (Nat.mul_add 2 m₁ m₂).symm))
      invFun := fun p k ↦ Fin.addCases p.1 p.2 (k.cast (Nat.mul_add 2 m₁ m₂))
      left_inv := fun α ↦ by
        funext k; let k' : Fin (2 * m₁ + 2 * m₂) := k.cast (Nat.mul_add 2 m₁ m₂)
        have hk : k = k'.cast (Nat.mul_add 2 m₁ m₂).symm := by ext; rfl
        change Fin.addCases _ _ k' = α k; rw [hk]
        exact Fin.addCases (m := 2 * m₁) (n := 2 * m₂) (motive := fun x ↦
          Fin.addCases (fun i ↦ α ((Fin.castAdd (2 * m₂) i).cast (Nat.mul_add 2 m₁ m₂).symm))
            (fun j ↦ α ((Fin.natAdd (2 * m₁) j).cast (Nat.mul_add 2 m₁ m₂).symm)) x =
            α (x.cast (Nat.mul_add 2 m₁ m₂).symm)) (fun _ ↦ by simp) (fun _ ↦ by simp) k'
      right_inv := fun ⟨_, _⟩ ↦ by ext i <;> simp }
  map_rel_iff' := fun {α β} ↦ by
    simp only [Equiv.coe_fn_mk, Prod.le_def, Pi.le_def]
    refine ⟨fun ⟨h1, h2⟩ k ↦ ?_, fun h ↦ ⟨fun i ↦ h _, fun j ↦ h _⟩⟩
    let k' : Fin (2 * m₁ + 2 * m₂) := k.cast (Nat.mul_add 2 m₁ m₂)
    rw [show k = k'.cast (Nat.mul_add 2 m₁ m₂).symm by ext; rfl]
    exact Fin.addCases (m := 2 * m₁) (n := 2 * m₂) (motive := fun x ↦
      α (x.cast (Nat.mul_add 2 m₁ m₂).symm) ≤ β (x.cast (Nat.mul_add 2 m₁ m₂).symm)) h1 h2 k'

@[simp, grind =]
theorem hypercubeSplitOrderIso_symm_apply_fst {m₁ m₂ : ℕ} (f₁ : Fin (2 * m₁) → Fin 2)
    (f₂ : Fin (2 * m₂) → Fin 2) (i : Fin (2 * m₁)) :
    (hypercubeSplitOrderIso m₁ m₂).symm (f₁, f₂)
      ((Fin.castAdd (2 * m₂) i).cast (Nat.mul_add 2 m₁ m₂).symm) = f₁ i := by
  simp [hypercubeSplitOrderIso]

@[simp, grind =]
theorem hypercubeSplitOrderIso_symm_apply_snd {m₁ m₂ : ℕ} (f₁ : Fin (2 * m₁) → Fin 2)
    (f₂ : Fin (2 * m₂) → Fin 2) (j : Fin (2 * m₂)) :
    (hypercubeSplitOrderIso m₁ m₂).symm (f₁, f₂)
      ((Fin.natAdd (2 * m₁) j).cast (Nat.mul_add 2 m₁ m₂).symm) = f₂ j := by
  simp [hypercubeSplitOrderIso]

/-- Pointwise tensor-product multiplication along `hypercubeSplitOrderIso m₁ m₂`. -/
@[expose] def zeroUpDownMul {m₁ m₂ : ℕ} (f₁ : (Fin (2 * m₁) → Fin 2) → ℂ)
    (f₂ : (Fin (2 * m₂) → Fin 2) → ℂ) : (Fin (2 * (m₁ + m₂)) → Fin 2) → ℂ :=
  fun α ↦ f₁ (hypercubeSplitOrderIso m₁ m₂ α).1 * f₂ (hypercubeSplitOrderIso m₁ m₂ α).2

/-- Explicit definition of `zeroUpDownMul`. -/
theorem zeroUpDownMul_def {m₁ m₂ : ℕ} (f₁ : (Fin (2 * m₁) → Fin 2) → ℂ)
    (f₂ : (Fin (2 * m₂) → Fin 2) → ℂ) :
    zeroUpDownMul f₁ f₂ =
      fun α ↦ f₁ (hypercubeSplitOrderIso m₁ m₂ α).1 * f₂ (hypercubeSplitOrderIso m₁ m₂ α).2 := rfl

@[simp, grind =]
theorem zeroUpDownMul_apply {m₁ m₂ : ℕ} (f₁ : (Fin (2 * m₁) → Fin 2) → ℂ)
    (f₂ : (Fin (2 * m₂) → Fin 2) → ℂ) (α : Fin (2 * (m₁ + m₂)) → Fin 2) :
    zeroUpDownMul f₁ f₂ α =
      f₁ (hypercubeSplitOrderIso m₁ m₂ α).1 * f₂ (hypercubeSplitOrderIso m₁ m₂ α).2 := rfl

/-- Multiplicative closure: if $f_1 \in V_{m_1}$ and $f_2 \in V_{m_2}$, then
`zeroUpDownMul f₁ f₂ ∈ zeroUpDownSpace (m₁ + m₂)`. -/
theorem zeroUpDownMul_mem_zeroUpDownSpace {m₁ m₂ : ℕ}
    {f₁ : (Fin (2 * m₁) → Fin 2) → ℂ} {f₂ : (Fin (2 * m₂) → Fin 2) → ℂ}
    (hf₁ : f₁ ∈ zeroUpDownSpace m₁) (hf₂ : f₂ ∈ zeroUpDownSpace m₂) :
    zeroUpDownMul f₁ f₂ ∈ zeroUpDownSpace (m₁ + m₂) := by
  rw [mem_zeroUpDownSpace]; refine ⟨fun α ↦ ?_, fun α ↦ ?_⟩
  · change (∑ β with β < α,
      f₁ (hypercubeSplitOrderIso m₁ m₂ β).1 * f₂ (hypercubeSplitOrderIso m₁ m₂ β).2) = 0
    rw [sum_filter_lt_orderIso (hypercubeSplitOrderIso m₁ m₂) (fun p ↦ f₁ p.1 * f₂ p.2) α]
    rcases hypercubeSplitOrderIso m₁ m₂ α with ⟨α₁, α₂⟩
    rw [sum_lt_funcTensorProd_of_sum_gt_eq_zero f₁ f₂ α₁ α₂ (hf₂.1 α₂), hf₁.1 α₁, zero_mul]
  · change (∑ β with α < β,
      f₁ (hypercubeSplitOrderIso m₁ m₂ β).1 * f₂ (hypercubeSplitOrderIso m₁ m₂ β).2) = 0
    rw [sum_filter_gt_orderIso (hypercubeSplitOrderIso m₁ m₂) (fun p ↦ f₁ p.1 * f₂ p.2) α]
    rcases hypercubeSplitOrderIso m₁ m₂ α with ⟨α₁, α₂⟩
    rw [sum_gt_funcTensorProd_of_sum_lt_eq_zero f₁ f₂ α₁ α₂ (hf₂.2 α₂), hf₁.2 α₁, zero_mul]

/-- The $\mathbb{C}$-bilinear multiplication map $V_{m_1} \to V_{m_2} \to V_{m_1 + m_2}$. -/
@[expose] def zeroUpDownBilin (m₁ m₂ : ℕ) :
    zeroUpDownSpace m₁ →ₗ[ℂ] zeroUpDownSpace m₂ →ₗ[ℂ] zeroUpDownSpace (m₁ + m₂) where
  toFun f₁ :=
    { toFun := fun f₂ ↦ ⟨zeroUpDownMul f₁.1 f₂.1, zeroUpDownMul_mem_zeroUpDownSpace f₁.2 f₂.2⟩
      map_add' := fun _ _ ↦ by ext; simp [zeroUpDownMul_apply, mul_add]
      map_smul' := fun _ _ ↦ by ext; simp [zeroUpDownMul_apply, mul_left_comm] }
  map_add' _ _ := by ext; simp [zeroUpDownMul_apply, add_mul]
  map_smul' _ _ := by ext; simp [zeroUpDownMul_apply, mul_assoc]

/-- Canonical $\mathbb{C}$-linear homomorphism $V_{m_1} \otimes_{\mathbb{C}} V_{m_2} \to
V_{m_1 + m_2}$ induced by `zeroUpDownMul`. -/
noncomputable def zeroUpDownTensorMap (m₁ m₂ : ℕ) :
    TensorProduct ℂ (zeroUpDownSpace m₁) (zeroUpDownSpace m₂) →ₗ[ℂ] zeroUpDownSpace (m₁ + m₂) :=
  TensorProduct.lift (zeroUpDownBilin m₁ m₂)

@[simp, grind =]
theorem coe_zeroUpDownTensorMap_tmul {m₁ m₂ : ℕ} (f₁ : zeroUpDownSpace m₁)
    (f₂ : zeroUpDownSpace m₂) :
    (zeroUpDownTensorMap m₁ m₂ (f₁ ⊗ₜ[ℂ] f₂) : (Fin (2 * (m₁ + m₂)) → Fin 2) → ℂ) =
      zeroUpDownMul f₁.1 f₂.1 := by
  simp [zeroUpDownTensorMap, zeroUpDownBilin]

private theorem eval_zeroUpDownTensorMap_sum {m₁ m₂ : ℕ} {ι : Type*} (s : Finset ι)
    (g₁ : ι → zeroUpDownSpace m₁) (g₂ : ι → zeroUpDownSpace m₂)
    (α₁ : Fin (2 * m₁) → Fin 2) (α₂ : Fin (2 * m₂) → Fin 2) :
    (zeroUpDownTensorMap m₁ m₂ (∑ i ∈ s, g₁ i ⊗ₜ[ℂ] g₂ i)).1
        ((hypercubeSplitOrderIso m₁ m₂).symm (α₁, α₂)) =
      ∑ i ∈ s, (g₁ i).1 α₁ * (g₂ i).1 α₂ := by
  rw [map_sum, Submodule.coe_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coe_zeroUpDownTensorMap_tmul, zeroUpDownMul_apply, OrderIso.apply_symm_apply]

/-- The tensor-product map $V_{m_1} \otimes_{\mathbb{C}} V_{m_2} \to V_{m_1 + m_2}$ is injective. -/
theorem zeroUpDownTensorMap_injective (m₁ m₂ : ℕ) :
    Function.Injective (zeroUpDownTensorMap m₁ m₂) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz; rw [LinearMap.mem_ker] at hz
  let b₁ := Module.Basis.ofVectorSpace ℂ (zeroUpDownSpace m₁)
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left b₁ z
  have hc0 : c = 0 := by
    ext j α₂; let u : zeroUpDownSpace m₁ := c.sum fun i w ↦ (w.1 α₂) • b₁ i
    have hu0 : u = 0 := by
      ext α₁
      have hmap : zeroUpDownTensorMap m₁ m₂ (∑ i ∈ c.support, b₁ i ⊗ₜ[ℂ] c i) = 0 := by
        rw [← Finsupp.sum, hc, hz]
      have hval := congr_fun (congr_arg Subtype.val hmap)
        ((hypercubeSplitOrderIso m₁ m₂).symm (α₁, α₂))
      rw [eval_zeroUpDownTensorMap_sum, Submodule.coe_zero, Pi.zero_apply] at hval
      change (c.sum fun i w ↦ (w.1 α₂) • b₁ i).1 α₁ = 0
      rw [Finsupp.sum, Submodule.coe_sum, Finset.sum_apply]
      exact (Finset.sum_congr rfl fun i _ ↦ mul_comm ((c i).1 α₂) ((b₁ i).1 α₁)).trans hval
    have hcoord : Finsupp.lapply (R := ℂ) j (b₁.repr u) = 0 := by rw [hu0, map_zero, map_zero]
    rw [show u = ∑ i ∈ c.support, ((c i).1 α₂) • b₁ i from rfl, map_sum, map_sum] at hcoord
    have hcongr : (∑ i ∈ c.support, Finsupp.lapply (R := ℂ) j (b₁.repr (((c i).1 α₂) • b₁ i))) =
        ∑ i ∈ c.support, if i = j then (c i).1 α₂ else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, b₁.repr_self, map_smul, Finsupp.lapply_apply, Finsupp.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [hcongr, Finset.sum_ite_eq'] at hcoord
    by_cases hj : j ∈ c.support
    · simpa [hj] using hcoord
    · simp [Finsupp.notMem_support_iff.mp hj]
  rw [← hc, hc0, Finsupp.sum_zero_index]

/-- Supermultiplicativity of $\dim_{\mathbb{C}} V_m$:
$\dim_{\mathbb{C}} V_{m_1} \cdot \dim_{\mathbb{C}} V_{m_2} \le \dim_{\mathbb{C}} V_{m_1 + m_2}$. -/
theorem finrank_zeroUpDownSpace_mul_le (m₁ m₂ : ℕ) :
    Module.finrank ℂ (zeroUpDownSpace m₁) * Module.finrank ℂ (zeroUpDownSpace m₂) ≤
      Module.finrank ℂ (zeroUpDownSpace (m₁ + m₂)) := by
  rw [← Module.finrank_tensorProduct (R := ℂ) (S := ℂ)
    (M := zeroUpDownSpace m₁) (M' := zeroUpDownSpace m₂)]
  exact (LinearEquiv.ofInjective (zeroUpDownTensorMap m₁ m₂)
    (zeroUpDownTensorMap_injective m₁ m₂)).finrank_eq.trans_le (Submodule.finrank_le _)

private def squareSpecialVec : Fin 2 × Fin 2 → ℂ
  | (0, 0) => 0 | (0, 1) => 1 | (1, 0) => -1 | (1, 1) => 0

private theorem sum_lt_squareSpecialVec (γ : Fin 2 × Fin 2) :
    (∑ ε with γ < ε, squareSpecialVec ε) = 0 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  rcases γ with ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
    simp [squareSpecialVec, Fin.sum_univ_two, Prod.lt_iff]

private theorem sum_gt_squareSpecialVec (γ : Fin 2 × Fin 2) :
    (∑ ε with ε < γ, squareSpecialVec ε) = 0 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  rcases γ with ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
    simp [squareSpecialVec, Fin.sum_univ_two, Prod.lt_iff]

private def finTwoPairOrderIso : (Fin (2 * 1) → Fin 2) ≃o Fin 2 × Fin 2 where
  toEquiv :=
    { toFun := fun f ↦ (f 0, f 1), invFun := fun p i ↦ if (i : ℕ) = 0 then p.1 else p.2
      left_inv := fun _ ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  map_rel_iff' := fun {_ _} ↦ by
    simp only [Equiv.coe_fn_mk, Prod.le_def, Pi.le_def]
    exact ⟨fun ⟨h0, h1⟩ i ↦ by fin_cases i; exacts [h0, h1], fun h ↦ ⟨h 0, h 1⟩⟩

/-- Non-vacuity witness at `m = 1`: `1 ≤ Module.finrank ℂ (zeroUpDownSpace 1)`. -/
theorem one_le_finrank_zeroUpDownSpace_one : 1 ≤ Module.finrank ℂ (zeroUpDownSpace 1) := by
  let v : (Fin (2 * 1) → Fin 2) → ℂ := fun α ↦ squareSpecialVec (finTwoPairOrderIso α)
  have hv_mem : v ∈ zeroUpDownSpace 1 := by
    rw [mem_zeroUpDownSpace]
    exact ⟨fun α ↦ (sum_filter_lt_orderIso finTwoPairOrderIso squareSpecialVec α).trans
        (sum_gt_squareSpecialVec _),
      fun α ↦ (sum_filter_gt_orderIso finTwoPairOrderIso squareSpecialVec α).trans
        (sum_lt_squareSpecialVec _)⟩
  have hv_ne : (⟨v, hv_mem⟩ : zeroUpDownSpace 1) ≠ 0 := fun h0 ↦ by
    let α01 : Fin (2 * 1) → Fin 2 := fun i ↦ if (i : ℕ) = 0 then 0 else 1
    have hval := congr_fun (congr_arg Subtype.val h0) α01
    have he : finTwoPairOrderIso α01 = (0, 1) := rfl
    simp [v, he, squareSpecialVec] at hval
  have _ : Nontrivial (zeroUpDownSpace 1) := ⟨⟨⟨v, hv_mem⟩, 0, hv_ne⟩⟩
  exact Module.finrank_pos

/-- Non-vacuity of `zeroUpDownSpace m` for every `m : ℕ`:
`1 ≤ Module.finrank ℂ (zeroUpDownSpace m)`. -/
theorem one_le_finrank_zeroUpDownSpace (m : ℕ) : 1 ≤ Module.finrank ℂ (zeroUpDownSpace m) := by
  induction m with
  | zero =>
    let v : (Fin (2 * 0) → Fin 2) → ℂ := fun _ ↦ 1
    have hsub : ∀ α β : Fin (2 * 0) → Fin 2, ¬ β < α := fun α β hlt ↦
      lt_irrefl α ((funext fun i ↦ Fin.elim0 i : β = α) ▸ hlt)
    have hv_mem : v ∈ zeroUpDownSpace 0 :=
      mem_zeroUpDownSpace.mpr ⟨fun α ↦ by simp [hsub α], fun α ↦ by simp [fun β ↦ hsub β α]⟩
    have hv_ne : (⟨v, hv_mem⟩ : zeroUpDownSpace 0) ≠ 0 := fun h0 ↦ by
      simpa [v] using congr_fun (congr_arg Subtype.val h0) Fin.elim0
    have _ : Nontrivial (zeroUpDownSpace 0) := ⟨⟨⟨v, hv_mem⟩, 0, hv_ne⟩⟩
    exact Module.finrank_pos
  | succ k ih =>
    exact (mul_one 1 ▸ Nat.mul_le_mul ih one_le_finrank_zeroUpDownSpace_one).trans
      (finrank_zeroUpDownSpace_mul_le k 1)

end Papers.arxiv_2507_06873
