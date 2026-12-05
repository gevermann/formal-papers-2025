module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac H. Kim, Tuomas Laakkonen, "Any
   Clifford+T circuit can be controlled with constant T-depth overhead", arXiv:2512.24982,
   https://arxiv.org/abs/2512.24982. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24982.CircuitDepth
public import Papers.arxiv_2512_24982.RationalCanonicalForm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Controlled Companion Matrices and Elementary CNOT Blocks

This module formalizes Lemmas 1 and 2 of Section 3.1 of Isaac H. Kim and Tuomas Laakkonen,
*"Any Clifford+T circuit can be controlled with constant T-depth overhead"* (`arXiv:2512.24982`):

- **Lemma 1 (`controlled_companion_matrix`, `thm:controlledcompanionmatrix`)**: Any controlled
  companion matrix `c(C_f)` over `ZMod 2` (`deg f = d ≥ 2`, `f(0) = 1`) is implemented using at
  most `d` Toffoli gates (and exactly `d` when `f ≠ X^d + 1`).
- **Lemma 2 (`controlled_xp1_companion`, `thm:controlledxp1companion`)**: `c(C_{(X+1)^d})` is
  implemented using exactly `d - 1` Toffoli gates via the bidiagonal Pascal similarity.

## Main definitions

- `consEmb`: prepending a control wire to an embedding `Fin r ↪ Fin N`.
- `controlCNOTCircuit`: direct gate-by-gate controlling of a CNOT circuit by Toffolis.
- `permGL`, `cyclicShiftPerm`, `revPerm`, `revSwapPairs`: permutation matrices and reversal layers.
- `companionGL`, `bidiagGL`, `bidiagCircuit`: invertible companion and bidiagonal matrices.

## Main results

- `controlled_companion_matrix` (Lemma 1), `controlled_xp1_companion` (Lemma 2).
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset
open scoped Polynomial

/-! ### Controlled SWAP, wire-prepending embeddings, and direct CNOT controlling -/

/-- Prepend a control wire `c` disjoint from the range of `e : Fin r ↪ Fin N`. -/
@[expose] def consEmb {r N : ℕ} (c : Fin N) (e : Fin r ↪ Fin N) (hc : ∀ i, e i ≠ c) :
    Fin (r + 1) ↪ Fin N :=
  ⟨Fin.cons c e, fun i j hij ↦ by
    revert hij
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases (fun _ ↦ rfl) (fun j' h ↦ absurd h.symm (hc j')) j
    · refine Fin.cases (fun h ↦ absurd h (hc i'))
        (fun j' h ↦ congrArg Fin.succ (e.injective h)) j⟩

@[simp] theorem consEmb_zero {r N : ℕ} (c : Fin N) (e : Fin r ↪ Fin N) (hc : ∀ i, e i ≠ c) :
    consEmb c e hc 0 = c := rfl

@[simp] theorem consEmb_succ {r N : ℕ} (c : Fin N) (e : Fin r ↪ Fin N) (hc : ∀ i, e i ≠ c)
    (i : Fin r) : consEmb c e hc i.succ = e i := rfl

private lemma sum_fin3_bool {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    ∑ z : Fin 3 → Bool, f z =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        f (fun i ↦ if i = 0 then a else if i = 1 then b else c) := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
      invFun := fun z ↦ (z 0, z 1, z 2)
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ by funext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

private lemma placedCNOT_apply_fin3 (c t : Fin 3) (h : c ≠ t) (y x : Fin 3 → Bool) :
    ((placedCNOT c t h).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if (∀ j : Fin 3, j ≠ t → y j = x j) ∧ y t = (x t ^^ x c) then 1 else 0 := by
  rw [placedCNOT_matrix_apply]
  have hiff : y = Function.update x t (x t ^^ x c) ↔
      (∀ j : Fin 3, j ≠ t → y j = x j) ∧ y t = (x t ^^ x c) := by
    constructor
    · intro hy; subst hy
      exact ⟨fun j hj ↦ Function.update_of_ne hj _ _, Function.update_self _ _ _⟩
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hj : j = t
      · subst hj; rw [hon, Function.update_self]
      · rw [hoff j hj, Function.update_of_ne hj]
  exact if_congr hiff rfl rfl

private lemma placedToffoli_apply_fin3 (c₁ c₂ t : Fin 3)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) (y x : Fin 3 → Bool) :
    ((placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if (∀ j : Fin 3, j ≠ t → y j = x j) ∧ y t = (x t ^^ (x c₁ && x c₂)) then 1 else 0 := by
  rw [placedToffoli_matrix_apply]
  have hiff : y = Function.update x t (x t ^^ (x c₁ && x c₂)) ↔
      (∀ j : Fin 3, j ≠ t → y j = x j) ∧ y t = (x t ^^ (x c₁ && x c₂)) := by
    constructor
    · intro hy; subst hy
      exact ⟨fun j hj ↦ Function.update_of_ne hj _ _, Function.update_self _ _ _⟩
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hj : j = t
      · subst hj; rw [hon, Function.update_self]
      · rw [hoff j hj, Function.update_of_ne hj]
  exact if_congr hiff rfl rfl

private lemma cswap_threeQubit :
    Circuit.matrix (circuitCSwap (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)) =
      controlledUnitary swapGate := by
  have hperm : ∀ (M₁ M₂ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) (f₁ f₂ : (Fin 3 → Bool) → _),
      (∀ y x, M₁ y x = if y = f₁ x then 1 else 0) →
      (∀ y x, M₂ y x = if y = f₂ x then 1 else 0) →
      ∀ y x, (M₁ * M₂) y x = if y = f₁ (f₂ x) then 1 else 0 := by
    intro M₁ M₂ f₁ f₂ h₁ h₂ y x
    rw [Matrix.mul_apply, Finset.sum_eq_single (f₂ x)]
    · rw [h₁, h₂]; simp
    · intro z _ hz; rw [h₂, ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  apply Subtype.ext
  ext y x
  rw [circuitCSwap_eq_list, Circuit.matrix_cons, Circuit.matrix_cons, Circuit.matrix_cons,
    Circuit.matrix_nil, one_mul, controlledUnitary_apply, swapGate_apply,
    Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_assoc]
  rw [hperm _ _ _ _ (placedCNOT_matrix_apply (1 : Fin 3) 2 (by decide))
    (hperm _ _ _ _ (placedToffoli_matrix_apply (0 : Fin 3) 2 1 (by decide) (by decide) (by decide))
      (placedCNOT_matrix_apply (1 : Fin 3) 2 (by decide)))]
  have hsucc : (y ∘ Fin.succ = x ∘ Fin.succ) ↔ (y 1 = x 1 ∧ y 2 = x 2) := by
    simp [funext_iff, Fin.forall_fin_two]
  rw [if_congr hsucc rfl rfl]
  have heq : (y = Function.update
      (Function.update (Function.update x 2 (x 2 ^^ x 1)) 1
        ((Function.update x 2 (x 2 ^^ x 1)) 1 ^^
          ((Function.update x 2 (x 2 ^^ x 1)) 0 && (Function.update x 2 (x 2 ^^ x 1)) 2)))
      2 ((Function.update (Function.update x 2 (x 2 ^^ x 1)) 1
        ((Function.update x 2 (x 2 ^^ x 1)) 1 ^^
          ((Function.update x 2 (x 2 ^^ x 1)) 0 && (Function.update x 2 (x 2 ^^ x 1)) 2))) 2 ^^
        (Function.update (Function.update x 2 (x 2 ^^ x 1)) 1
          ((Function.update x 2 (x 2 ^^ x 1)) 1 ^^
            ((Function.update x 2 (x 2 ^^ x 1)) 0 && (Function.update x 2 (x 2 ^^ x 1)) 2))) 1)) ↔
      (y 0 = x 0 ∧ y 1 = (x 1 ^^ (x 0 && (x 2 ^^ x 1))) ∧
        y 2 = ((x 2 ^^ x 1) ^^ (x 1 ^^ (x 0 && (x 2 ^^ x 1))))) := by
    rw [funext_iff]
    constructor
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)] at h0 h1 h2
      exact ⟨h0, h1, h2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i <;>
        simp [Function.update_self, Function.update_of_ne, h0, h1, h2]
  rw [if_congr heq rfl rfl]
  change (if y 0 = x 0 ∧ y 1 = (x 1 ^^ (x 0 && (x 2 ^^ x 1))) ∧
      y 2 = ((x 2 ^^ x 1) ^^ (x 1 ^^ (x 0 && (x 2 ^^ x 1)))) then (1 : ℂ) else 0) =
    if y 0 = x 0 then if x 0 = true then
      if y 1 = x 2 ∧ y 2 = x 1 then 1 else 0
    else if y 1 = x 1 ∧ y 2 = x 2 then 1 else 0 else 0
  cases y 0 <;> cases y 1 <;> cases y 2 <;> cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- `circuitCSwap c a b` implements `place (wire3 c a b ...) (controlledUnitary swapGate)`. -/
theorem circuitCSwap_matrix {n : ℕ} (c a b : Fin n)
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    Circuit.matrix (circuitCSwap c a b hca hcb hab) =
      place (wire3 c a b hca hcb hab) (controlledUnitary swapGate) := by
  have hmap : circuitCSwap c a b hca hcb hab =
      (circuitCSwap (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)).mapWires
        (wire3 c a b hca hcb hab) := by
    rw [circuitCSwap_mapWires]; rfl
  rw [hmap, circuit_matrix_mapWires_eq_place, cswap_threeQubit]

theorem circuitCSwap_toffoliCount {n : ℕ} (c a b : Fin n)
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    toffoliCount (circuitCSwap c a b hca hcb hab) = 1 := by
  classical
  rw [circuitCSwap_eq_list, toffoliCount_cons, toffoliCount_cons, toffoliCount_cons,
    toffoliCount_nil]
  simp only [placedCNOT_not_mem_toffoliOnly, placedToffoli_mem_toffoliOnly, ↓reduceIte]

theorem circuitCSwap_toffoliDepth {n : ℕ} (c a b : Fin n)
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    toffoliDepth (circuitCSwap c a b hca hcb hab) = 1 := by
  have hle : toffoliDepth (circuitCSwap c a b hca hcb hab) ≤ 1 := by
    have hsplit : circuitCSwap c a b hca hcb hab =
        [placedCNOT a b hab] ++ [placedToffoli c b a hcb hca hab.symm] ++ [placedCNOT a b hab] :=
      rfl
    rw [hsplit]
    have h1 := toffoliDepth_append_le
      ([placedCNOT a b hab] ++ [placedToffoli c b a hcb hca hab.symm]) [placedCNOT a b hab]
    have h2 := toffoliDepth_append_le
      [placedCNOT a b hab] [placedToffoli c b a hcb hca hab.symm]
    have hcn : toffoliDepth [placedCNOT a b hab] = 0 :=
      toffoliDepth_eq_zero_of_disjoint (B := cnotGateSet)
        (isOver_cons (placedCNOT_mem_cnot a b hab) (isOver_nil _)) disjoint_cnot_toffoliOnly
    have htof : toffoliDepth [placedToffoli c b a hcb hca hab.symm] ≤ 1 :=
      toffoliDepth_singleton_le _
    omega
  have hge : 1 ≤ toffoliDepth (circuitCSwap c a b hca hcb hab) :=
    one_le_toffoliDepth_of_mem (g := placedToffoli c b a hcb hca hab.symm)
      (by rw [circuitCSwap_eq_list]; simp)
      (placedToffoli_mem_toffoliOnly _ _ _ _ _ _)
      (exists_wire_placedToffoli_target _ _ _ _ _ _)
  omega

/-- A single `placedToffoli 0 a.succ b.succ` implements `controlledUnitary (placedCNOT a b)`. -/
theorem placedToffoli_eq_controlled_cnot {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    (placedToffoli (0 : Fin (n + 1)) a.succ b.succ (Fin.succ_ne_zero a).symm
      (Fin.succ_ne_zero b).symm (fun h' ↦ h (Fin.succ_injective _ h'))).matrix =
      controlledUnitary ((placedCNOT a b h).matrix) := by
  apply Subtype.ext
  ext y x
  rw [placedToffoli_matrix_apply, controlledUnitary_apply, placedCNOT_matrix_apply]
  cases hx0 : x 0
  · simp only [Bool.false_and, Bool.xor_false, Function.update_eq_self]
    have hiff : (y = x) ↔ (y 0 = false ∧ y ∘ Fin.succ = x ∘ Fin.succ) := by
      constructor
      · intro hy; subst hy; exact ⟨hx0, rfl⟩
      · rintro ⟨h0, hs⟩; funext i; refine Fin.cases (by rw [h0, hx0]) (fun j ↦ congrFun hs j) i
    by_cases hy0 : y 0 = false
    · simp only [hy0, ↓reduceIte, Bool.false_eq_true]
      exact if_congr (by rw [hiff]; simp [hy0]) rfl rfl
    · simp only [hy0]
      have hne : y ≠ x := fun h' ↦ hy0 (by rw [h', hx0])
      exact ite_eq_right hne
  · simp only [Bool.true_and]
    have hiff : y = Function.update x b.succ (x b.succ ^^ x a.succ) ↔
        (y 0 = true ∧ y ∘ Fin.succ =
          Function.update (x ∘ Fin.succ) b ((x ∘ Fin.succ) b ^^ (x ∘ Fin.succ) a)) := by
      constructor
      · intro hy; subst hy
        refine ⟨by rw [Function.update_of_ne (Fin.succ_ne_zero b).symm, hx0], ?_⟩
        funext j
        by_cases hjb : j = b
        · subst hjb; simp
        · simp [Function.update_of_ne hjb, Function.update_of_ne (Fin.succ_injective _ |>.ne hjb)]
      · rintro ⟨h0, hs⟩
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · rw [h0, Function.update_of_ne (Fin.succ_ne_zero b).symm, hx0]
        · have hj := congrFun hs j
          by_cases hjb : j = b
          · subst hjb; simpa using hj
          · simpa [Function.update_of_ne hjb,
              Function.update_of_ne (Fin.succ_injective _ |>.ne hjb)] using hj
    by_cases hy0 : y 0 = true
    · simp only [hy0, ↓reduceIte]
      exact if_congr (by rw [hiff]; simp [hy0]) rfl rfl
    · simp only [hy0, ↓reduceIte]
      have hne : y ≠ Function.update x b.succ (x b.succ ^^ x a.succ) := fun h' ↦
        hy0 ((hiff.mp h').1)
      exact ite_eq_right hne

/-- Replace each `CNOT` gate in a circuit by a Toffoli gate controlled on wire `0`. -/
noncomputable def controlCNOTCircuit {n : ℕ} (C : Circuit n) : Circuit (n + 1) :=
  C.map fun g ↦
    if h2 : g.arity = 2 then
      let a : Fin n := g.wires (Fin.cast h2.symm 0)
      let b : Fin n := g.wires (Fin.cast h2.symm 1)
      have hab : a ≠ b := fun h ↦ by
        have := g.wires.injective h
        have hval := congrArg Fin.val this
        simp at hval
      placedToffoli 0 a.succ b.succ (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm
        (fun h ↦ hab (Fin.succ_injective _ h))
    else g.mapWires (targetEmb n)

theorem controlCNOTCircuit_spec {n : ℕ} {C : Circuit n} (hC : Circuit.IsOver cnotGateSet C) :
    Circuit.IsOver cliffordToffoliGateSet (controlCNOTCircuit C) ∧
    Circuit.matrix (controlCNOTCircuit C) = controlledUnitary (Circuit.matrix C) ∧
    toffoliCount (controlCNOTCircuit C) = C.length := by
  induction C with
  | nil =>
    refine ⟨isOver_nil _, ?_, by simp [controlCNOTCircuit]⟩
    simp [controlCNOTCircuit, controlledUnitary_one]
  | cons g C ih =>
    have hg := hC g List.mem_cons_self
    obtain ⟨hC_over, hC_mat, hC_cnt⟩ := ih (fun g' hg' ↦ hC g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨a, b, hab, rfl⟩ := eq_placedCNOT_of_mem_cnot hg
    have hhead : controlCNOTCircuit (placedCNOT a b hab :: C) =
        placedToffoli 0 a.succ b.succ (Fin.succ_ne_zero _).symm
          (Fin.succ_ne_zero _).symm (fun h ↦ hab (Fin.succ_injective _ h)) ::
          controlCNOTCircuit C := rfl
    rw [hhead]
    refine ⟨isOver_cons (placedToffoli_mem_cliffordToffoli _ _ _ _ _ _) hC_over, ?_, ?_⟩
    · rw [Circuit.matrix_cons, Circuit.matrix_cons, hC_mat, controlledUnitary_mul,
        placedToffoli_eq_controlled_cnot]
    · classical
      rw [toffoliCount_cons]
      simp only [placedToffoli_mem_toffoliOnly, ↓reduceIte, List.length_cons, hC_cnt]
      omega

/-! ### Permutation matrices, cyclic shift, and reversal layers in `GL (Fin n) (ZMod 2)` -/

/-- The permutation matrix `P_σ ∈ GL (Fin n) (ZMod 2)` with `(P_σ *ᵥ v) i = v (σ⁻¹ i)`. -/
def permGL {n : ℕ} (σ : Equiv.Perm (Fin n)) : GL (Fin n) (ZMod 2) :=
  ⟨Matrix.of fun i j ↦ if i = σ j then 1 else 0,
   Matrix.of fun i j ↦ if i = σ⁻¹ j then 1 else 0,
   by
     ext i k
     rw [Matrix.mul_apply, Matrix.one_apply]
     simp only [Matrix.of_apply]
     rw [Finset.sum_eq_single (σ⁻¹ i)]
     · simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, ↓reduceIte, one_mul]
       have hiff : (σ.symm i = σ.symm k) ↔ i = k := σ.symm.injective.eq_iff
       exact if_congr hiff rfl rfl
     · intro j _ hj
       have hne : i ≠ σ j := fun h ↦ hj (by rw [h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
       simp [hne]
     · intro h; exact absurd (Finset.mem_univ _) h,
   by
     ext i k
     rw [Matrix.mul_apply, Matrix.one_apply]
     simp only [Matrix.of_apply]
     rw [Finset.sum_eq_single (σ i)]
     · simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, ↓reduceIte, one_mul]
       have hiff : (σ i = σ k) ↔ i = k := σ.injective.eq_iff
       exact if_congr hiff rfl rfl
     · intro j _ hj
       have hne : i ≠ σ.symm j := fun h ↦ hj (by rw [h, Equiv.apply_symm_apply])
       simp [Equiv.Perm.inv_def, hne]
     · intro h; exact absurd (Finset.mem_univ _) h⟩

theorem permGL_one {n : ℕ} : permGL (1 : Equiv.Perm (Fin n)) = 1 := by
  apply Units.ext; ext i j
  change (if i = j then (1 : ZMod 2) else 0) = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j
  rw [Matrix.one_apply]

theorem permGL_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permGL (σ * τ) = permGL σ * permGL τ := by
  apply Units.ext
  ext i k
  change (if i = σ (τ k) then (1 : ZMod 2) else 0) =
    ∑ j : Fin n, (if i = σ j then 1 else 0) * (if j = τ k then 1 else 0)
  rw [Finset.sum_eq_single (τ k)]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem permGL_mulVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ZMod 2) (i : Fin n) :
    ((permGL σ).val *ᵥ v) i = v (σ⁻¹ i) := by
  rw [Matrix.mulVec, dotProduct]
  change ∑ j : Fin n, (if i = σ j then (1 : ZMod 2) else 0) * v j = v (σ⁻¹ i)
  rw [Finset.sum_eq_single (σ⁻¹ i)]
  · simp [Equiv.Perm.inv_def]
  · intro j _ hj
    have hne : i ≠ σ j := fun h ↦ hj (by rw [h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `cnotUnitary (permGL (Equiv.swap a b))` equals `place (wire2 a b h) swapGate`. -/
theorem cnotUnitary_permGL_swap {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    cnotUnitary (permGL (Equiv.swap a b)) = place (wire2 a b h) swapGate := by
  apply Subtype.ext
  ext y x
  rw [cnotUnitary_apply, place_apply, swapGate_apply]
  have hiff : vecBoolToZMod2 y = (permGL (Equiv.swap a b)).val *ᵥ vecBoolToZMod2 x ↔
      ((∀ j : Fin n, (¬∃ i : Fin 2, wire2 a b h i = j) → y j = x j) ∧
        ((y ∘ wire2 a b h) 0 = (x ∘ wire2 a b h) 1 ∧
          (y ∘ wire2 a b h) 1 = (x ∘ wire2 a b h) 0)) := by
    constructor
    · intro heq
      have hpt (j : Fin n) : y j = x (Equiv.swap a b j) := by
        have h1 := congrFun heq j
        rw [permGL_mulVec] at h1
        exact boolToZMod2.injective (by simpa using h1)
      refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
      · have hja : j ≠ a := fun h' ↦ hj ⟨0, h'.symm⟩
        have hjb : j ≠ b := fun h' ↦ hj ⟨1, h'.symm⟩
        rw [hpt j, Equiv.swap_apply_of_ne_of_ne hja hjb]
      · simpa [wire2_zero, wire2_one] using hpt a
      · simpa [wire2_zero, wire2_one] using hpt b
    · rintro ⟨hoff, h0, h1⟩
      funext j
      rw [permGL_mulVec]
      change boolToZMod2 (y j) = boolToZMod2 (x (Equiv.swap a b j))
      congr 1
      by_cases hja : j = a
      · subst hja; simpa [wire2_zero, wire2_one] using h0
      · by_cases hjb : j = b
        · subst hjb; simpa [wire2_zero, wire2_one] using h1
        · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
          exact hoff j (by
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hja hi.symm
            · exact hjb hi.symm)
  rw [← ite_and, if_congr hiff rfl rfl]

/-- Cyclic shift permutation `j ↦ (j + 1) mod d` on `Fin d`. -/
def cyclicShiftPerm (d : ℕ) : Equiv.Perm (Fin d) where
  toFun j := ⟨(j.1 + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩
  invFun j := ⟨(j.1 + (d - 1)) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩
  left_inv j := by
    apply Fin.ext
    dsimp only
    have hj := j.2
    by_cases h : j.1 + 1 < d
    · rw [Nat.mod_eq_of_lt h]
      have : j.1 + 1 + (d - 1) = j.1 + d := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have hEq : j.1 + 1 = d := by omega
      rw [hEq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  right_inv j := by
    apply Fin.ext
    dsimp only
    have hj := j.2
    by_cases h0 : j.1 = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
      have h1 : d - 1 + 1 = d := by omega
      rw [h1, Nat.mod_self]
    · have h1 : j.1 + (d - 1) = (j.1 - 1) + d := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.1 - 1 < d)]
      have h2 : j.1 - 1 + 1 = j.1 := by omega
      rw [h2, Nat.mod_eq_of_lt hj]

private def revIdx (d m : ℕ) (hm : m ≤ d) (i : Fin d) : Fin d :=
  if h : i.1 < m then ⟨m - 1 - i.1, by omega⟩ else i

private lemma revIdx_of_lt {d m : ℕ} (hm : m ≤ d) {i : Fin d} (h : i.1 < m) :
    revIdx d m hm i = ⟨m - 1 - i.1, by omega⟩ := dite_eq_left h

private lemma revIdx_of_not_lt {d m : ℕ} (hm : m ≤ d) {i : Fin d} (h : ¬i.1 < m) :
    revIdx d m hm i = i := dite_eq_right h

private lemma revIdx_invol {d m : ℕ} (hm : m ≤ d) (i : Fin d) :
    revIdx d m hm (revIdx d m hm i) = i := by
  apply Fin.ext
  by_cases h : i.1 < m
  · rw [revIdx_of_lt hm h, revIdx_of_lt hm (by dsimp only; omega)]; dsimp only; omega
  · rw [revIdx_of_not_lt hm h, revIdx_of_not_lt hm h]

/-- Prefix-reversal involution `i ↦ m - 1 - i` on indices `< m` (`m ≤ d`). -/
def revPerm (d m : ℕ) (hm : m ≤ d) : Equiv.Perm (Fin d) where
  toFun := revIdx d m hm
  invFun := revIdx d m hm
  left_inv := revIdx_invol hm
  right_inv := revIdx_invol hm

/-- Cyclic shift = reversal of all `d` qubits after reversal of the first `d - 1` qubits
(Lemma 4, `main.tex:280-282`). -/
theorem revPerm_mul_revPerm_eq_cyclicShift {d : ℕ} (hd : 1 ≤ d) :
    revPerm d d le_rfl * revPerm d (d - 1) (Nat.sub_le d 1) = cyclicShiftPerm d := by
  ext j
  change (revIdx d d le_rfl (revIdx d (d - 1) (Nat.sub_le d 1) j)).1 = (cyclicShiftPerm d j).1
  simp only [cyclicShiftPerm, Equiv.coe_fn_mk]
  have hj := j.2
  by_cases h : j.1 < d - 1
  · rw [revIdx_of_lt _ h, revIdx_of_lt _ (by dsimp only; omega)]
    dsimp only
    have hlt : j.1 + 1 < d := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [revIdx_of_not_lt _ h, revIdx_of_lt _ hj]
    dsimp only
    have heq : j.1 + 1 = d := by omega
    rw [heq, Nat.mod_self]; omega

/-- Disjoint swap pairs realizing `revPerm d m hm`. -/
def revSwapPairs (d m : ℕ) (hm : m ≤ d) : List (Fin d × Fin d) :=
  (List.finRange (m / 2)).map fun i ↦ (⟨i.1, by omega⟩, ⟨m - 1 - i.1, by omega⟩)

theorem revSwapPairs_length (d m : ℕ) (hm : m ≤ d) :
    (revSwapPairs d m hm).length = m / 2 := by
  simp [revSwapPairs]

theorem revSwapPairs_ne {d m : ℕ} (hm : m ≤ d) {p : Fin d × Fin d}
    (hp : p ∈ revSwapPairs d m hm) : p.1 ≠ p.2 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  intro h
  have hval := congrArg Fin.val h
  dsimp only at hval
  have hi := i.2
  omega

theorem revSwapPairs_pairwise_disjoint {d m : ℕ} (hm : m ≤ d) :
    (revSwapPairs d m hm).Pairwise fun p q ↦
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
  unfold revSwapPairs
  rw [List.pairwise_map]
  refine (List.nodup_finRange (m / 2)).imp ?_
  intro i j hij
  have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  have hi := i.2; have hj := j.2
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    (have hval := congrArg Fin.val h; dsimp only at hval; omega)

private def partialRevIdx (d m k : ℕ) (hm : m ≤ d) (x : Fin d) : Fin d :=
  if h : x.1 < k ∨ (m - k ≤ x.1 ∧ x.1 < m) then ⟨m - 1 - x.1, by omega⟩ else x

private lemma partialRevIdx_of_mem {d m k : ℕ} (hm : m ≤ d) {x : Fin d}
    (h : x.1 < k ∨ (m - k ≤ x.1 ∧ x.1 < m)) :
    partialRevIdx d m k hm x = ⟨m - 1 - x.1, by omega⟩ := dite_eq_left h

private lemma partialRevIdx_of_not_mem {d m k : ℕ} (hm : m ≤ d) {x : Fin d}
    (h : ¬(x.1 < k ∨ (m - k ≤ x.1 ∧ x.1 < m))) :
    partialRevIdx d m k hm x = x := dite_eq_right h

private lemma partialRevIdx_invol {d m k : ℕ} (hm : m ≤ d) (hk : k ≤ m / 2) (x : Fin d) :
    partialRevIdx d m k hm (partialRevIdx d m k hm x) = x := by
  apply Fin.ext
  by_cases h : x.1 < k ∨ (m - k ≤ x.1 ∧ x.1 < m)
  · rw [partialRevIdx_of_mem hm h, partialRevIdx_of_mem hm (by dsimp only; omega)]
    dsimp only; omega
  · rw [partialRevIdx_of_not_mem hm h, partialRevIdx_of_not_mem hm h]

/-- Product of the disjoint swaps in `revSwapPairs d m hm` equals `revPerm d m hm`. -/
theorem prod_swap_revSwapPairs {d m : ℕ} (hm : m ≤ d) :
    ((revSwapPairs d m hm).map fun p ↦ Equiv.swap p.1 p.2).prod = revPerm d m hm := by
  have haux : ∀ k : ℕ, (hk : k ≤ m / 2) →
      (((List.finRange k).map fun i ↦
          Equiv.swap (⟨i.1, by omega⟩ : Fin d) ⟨m - 1 - i.1, by omega⟩).prod : Equiv.Perm (Fin d)) =
        ⟨partialRevIdx d m k hm, partialRevIdx d m k hm,
         partialRevIdx_invol hm hk, partialRevIdx_invol hm hk⟩ := by
    intro k hk
    induction k with
    | zero =>
      ext x
      simp only [List.finRange_zero, List.map_nil, List.prod_nil, Equiv.Perm.one_apply,
        Equiv.coe_fn_mk]
      rw [partialRevIdx_of_not_mem hm (by omega)]
    | succ k ih =>
      rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton,
        List.prod_append, List.prod_singleton]
      have hmap : ((List.finRange k).map
          ((fun i : Fin (k + 1) ↦ Equiv.swap (⟨i.1, by omega⟩ : Fin d)
            ⟨m - 1 - i.1, by omega⟩) ∘ Fin.castSucc)) =
          (List.finRange k).map (fun i : Fin k ↦ Equiv.swap (⟨i.1, by omega⟩ : Fin d)
            ⟨m - 1 - i.1, by omega⟩) := rfl
      rw [hmap, ih (Nat.le_of_succ_le hk)]
      ext x
      change (partialRevIdx d m k hm
          (Equiv.swap (⟨k, by omega⟩ : Fin d) ⟨m - 1 - k, by omega⟩ x)).1 =
        (partialRevIdx d m (k + 1) hm x).1
      by_cases hxk : x = ⟨k, by omega⟩
      · subst hxk
        rw [Equiv.swap_apply_left, partialRevIdx_of_not_mem hm (by dsimp only; omega),
          partialRevIdx_of_mem hm (Or.inl (by dsimp only; omega))]
      · by_cases hxm : x = ⟨m - 1 - k, by omega⟩
        · subst hxm
          rw [Equiv.swap_apply_right, partialRevIdx_of_not_mem hm (by dsimp only; omega),
            partialRevIdx_of_mem hm (Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩)]
          dsimp only; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hxk hxm]
          have hne1 : x.1 ≠ k := fun h ↦ hxk (Fin.ext h)
          have hne2 : x.1 ≠ m - 1 - k := fun h ↦ hxm (Fin.ext h)
          have hiff : (x.1 < k ∨ (m - k ≤ x.1 ∧ x.1 < m)) ↔
              (x.1 < k + 1 ∨ (m - (k + 1) ≤ x.1 ∧ x.1 < m)) := by omega
          by_cases h : x.1 < k ∨ (m - k ≤ x.1 ∧ x.1 < m)
          · rw [partialRevIdx_of_mem hm h, partialRevIdx_of_mem hm (hiff.mp h)]
          · rw [partialRevIdx_of_not_mem hm h, partialRevIdx_of_not_mem hm (mt hiff.mpr h)]
  have h1 := haux (m / 2) le_rfl
  rw [revSwapPairs, List.map_map]
  change ((List.finRange (m / 2)).map fun i ↦
    Equiv.swap (⟨i.1, by omega⟩ : Fin d) ⟨m - 1 - i.1, by omega⟩).prod = revPerm d m hm
  rw [h1]
  ext x
  change (partialRevIdx d m (m / 2) hm x).1 = (revIdx d m hm x).1
  by_cases h : x.1 < m / 2 ∨ (m - m / 2 ≤ x.1 ∧ x.1 < m)
  · rw [partialRevIdx_of_mem hm h, revIdx_of_lt hm (by omega)]
  · rw [partialRevIdx_of_not_mem hm h]
    by_cases hlt : x.1 < m
    · rw [revIdx_of_lt hm hlt]; dsimp only; omega
    · rw [revIdx_of_not_lt hm hlt]

/-- Over `ZMod 2`, `companionMatrix d (X^d + 1)` equals `permGL (cyclicShiftPerm d)` for `d ≥ 1`. -/
theorem companion_xd_add_one_eq_permGL {d : ℕ} (_hd : 1 ≤ d) :
    companionMatrix d (Polynomial.X ^ d + 1 : (ZMod 2)[X]) = (permGL (cyclicShiftPerm d)).val := by
  ext i j
  rw [companionMatrix_apply]
  change (if j.1 + 1 < d then if i.1 = j.1 + 1 then (1 : ZMod 2) else 0
      else -((Polynomial.X ^ d + 1 : (ZMod 2)[X]).coeff i.1)) =
    if i = cyclicShiftPerm d j then 1 else 0
  have hneg : ∀ z : ZMod 2, -z = z := by decide
  by_cases hlt : j.1 + 1 < d
  · rw [ite_eq_left hlt]
    have hiff : i.1 = j.1 + 1 ↔ i = cyclicShiftPerm d j := by
      simp only [cyclicShiftPerm, Equiv.coe_fn_mk, Fin.ext_iff, Nat.mod_eq_of_lt hlt]
    exact if_congr hiff rfl rfl
  · rw [ite_eq_right hlt, hneg, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_one]
    have hne : i.1 ≠ d := Nat.ne_of_lt i.2
    rw [ite_eq_right hne, zero_add]
    have hmod : (j.1 + 1) % d = 0 := by
      have heq : j.1 + 1 = d := by omega
      rw [heq, Nat.mod_self]
    have hiff : i.1 = 0 ↔ i = cyclicShiftPerm d j := by
      simp only [cyclicShiftPerm, Equiv.coe_fn_mk, Fin.ext_iff, hmod]
    exact if_congr hiff rfl rfl

/-- Invertible companion matrix `C_f ∈ GL (Fin d) (ZMod 2)` for `d ≥ 1` and `f.coeff 0 = 1`. -/
noncomputable def companionGL (d : ℕ) (f : (ZMod 2)[X]) (_hd : 1 ≤ d) (hf0 : f.coeff 0 = 1) :
    GL (Fin d) (ZMod 2) :=
  let R : GL (Fin d) (ZMod 2) :=
    ⟨Matrix.of fun i j ↦
        if i = j then 1 else if j.1 = 0 ∧ 0 < i.1 ∧ f.coeff i.1 = 1 then 1 else 0,
     Matrix.of fun i j ↦
        if i = j then 1 else if j.1 = 0 ∧ 0 < i.1 ∧ f.coeff i.1 = 1 then 1 else 0,
     by
       ext i k
       rw [Matrix.mul_apply, Matrix.one_apply]
       simp only [Matrix.of_apply]
       have h2 : (1 : ZMod 2) + 1 = 0 := rfl
       by_cases hik : i = k
       · subst hik
         rw [ite_eq_left rfl, Finset.sum_eq_single i]
         · simp
         · intro j _ hji
           by_cases hjk : j = i
           · exact absurd hjk hji
           · by_cases hi0 : i.1 = 0
             · have hno : ¬(0 < i.1) := by omega
               simp [hji.symm, hno]
             · have hj0 : ¬(j.1 = 0 ∧ 0 < i.1 ∧ f.coeff i.1 = 1) ∨
                 ¬(i.1 = 0 ∧ 0 < j.1 ∧ f.coeff j.1 = 1) := Or.inr (fun h ↦ hi0 h.1)
               rcases hj0 with h | h <;> simp [hji.symm, hjk, h]
         · intro hi; exact absurd (Finset.mem_univ i) hi
       · rw [ite_eq_right hik]
         by_cases hk0 : k.1 = 0
         · have hi0 : 0 < i.1 := by
             have : i.1 ≠ 0 := fun h ↦ hik (Fin.ext (by omega))
             omega
           have hpair : ({i, k} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
           rw [← Finset.sum_subset hpair, Finset.sum_pair hik]
           · simp only [↓reduceIte, hik, hk0, hi0, true_and, one_mul, mul_one]
             by_cases hfi : f.coeff i.1 = 1
             · simp [hfi, h2]
             · simp [hfi]
           · intro j _ hj
             simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
             have hno : ¬(k.1 = 0 ∧ 0 < j.1 ∧ f.coeff j.1 = 1) ∨
                 ¬(j.1 = 0 ∧ 0 < i.1 ∧ f.coeff i.1 = 1) := by
               by_cases hj0 : j.1 = 0
               · exact Or.inl (fun h ↦ by omega)
               · exact Or.inr (fun h ↦ hj0 h.1)
             rcases hno with h | h <;> simp [Ne.symm hj.1, hj.2, h]
         · refine Finset.sum_eq_zero fun j _ ↦ ?_
           by_cases hjk : j = k
           · subst hjk; simp [hik, hk0]
           · simp [hjk, hk0],
     by
       ext i k
       rw [Matrix.mul_apply, Matrix.one_apply]
       simp only [Matrix.of_apply]
       have h2 : (1 : ZMod 2) + 1 = 0 := rfl
       by_cases hik : i = k
       · subst hik
         rw [ite_eq_left rfl, Finset.sum_eq_single i]
         · simp
         · intro j _ hji
           by_cases hi0 : i.1 = 0
           · have hno : ¬(0 < i.1) := by omega
             simp [hji.symm, hno]
           · simp [hji.symm, hji, hi0]
         · intro hi; exact absurd (Finset.mem_univ i) hi
       · rw [ite_eq_right hik]
         by_cases hk0 : k.1 = 0
         · have hi0 : 0 < i.1 := by
             have : i.1 ≠ 0 := fun h ↦ hik (Fin.ext (by omega))
             omega
           have hpair : ({i, k} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
           rw [← Finset.sum_subset hpair, Finset.sum_pair hik]
           · simp only [↓reduceIte, hik, hk0, hi0, true_and, one_mul, mul_one]
             by_cases hfi : f.coeff i.1 = 1
             · simp [hfi, h2]
             · simp [hfi]
           · intro j _ hj
             simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
             by_cases hj0 : j.1 = 0
             · have hno : ¬(0 < j.1) := by omega
               simp [Ne.symm hj.1, hj.2, hno]
             · simp [Ne.symm hj.1, hj.2, hj0]
         · refine Finset.sum_eq_zero fun j _ ↦ ?_
           by_cases hjk : j = k
           · subst hjk; simp [hik, hk0]
           · simp [hjk, hk0]⟩
  let P := R * permGL (cyclicShiftPerm d)
  ⟨companionMatrix d f, P.inv,
   by
     have hP : P.val = companionMatrix d f := by
       ext i j
       change (∑ k : Fin d, R.val i k * (permGL (cyclicShiftPerm d)).val k j) =
         companionMatrix d f i j
       rw [Finset.sum_eq_single (cyclicShiftPerm d j)]
       · simp only [permGL, Matrix.of_apply, ↓reduceIte, mul_one, companionMatrix_apply]
         have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
         have hneg : ∀ z : ZMod 2, -z = z := by decide
         dsimp only [R, Matrix.of_apply]
         by_cases hlt : j.1 + 1 < d
         · rw [ite_eq_left hlt]
           have hcs : (cyclicShiftPerm d j).1 = j.1 + 1 := by
             simp [cyclicShiftPerm, Nat.mod_eq_of_lt hlt]
           have hnz : (cyclicShiftPerm d j).1 ≠ 0 := by omega
           have hiff : i = cyclicShiftPerm d j ↔ i.1 = j.1 + 1 := by
             rw [Fin.ext_iff, hcs]
           simp only [hnz, false_and, ↓reduceIte]
           exact if_congr hiff rfl rfl
         · rw [ite_eq_right hlt, hneg]
           have hcs0 : (cyclicShiftPerm d j).1 = 0 := by
             have : j.1 + 1 = d := by omega
             simp [cyclicShiftPerm, this]
           by_cases hi0 : i.1 = 0
           · have hi_eq : i = cyclicShiftPerm d j := Fin.ext (by omega)
             rw [ite_eq_left hi_eq, hi0, hf0]
           · have hi_ne : i ≠ cyclicShiftPerm d j := fun h ↦ hi0 (by rw [h, hcs0])
             rw [ite_eq_right hi_ne]
             have hpos : 0 < i.1 := by omega
             simp only [hcs0, hpos, true_and]
             rcases hz2 (f.coeff i.1) with h0 | h1
             · simp [h0]
             · simp [h1]
       · intro k _ hk
         change R.val i k * (if k = cyclicShiftPerm d j then 1 else 0) = 0
         simp [hk]
       · intro h; exact absurd (Finset.mem_univ _) h
     rw [← hP]; exact P.val_inv,
   by
     have hP : P.val = companionMatrix d f := by
       ext i j
       change (∑ k : Fin d, R.val i k * (permGL (cyclicShiftPerm d)).val k j) =
         companionMatrix d f i j
       rw [Finset.sum_eq_single (cyclicShiftPerm d j)]
       · simp only [permGL, Matrix.of_apply, ↓reduceIte, mul_one, companionMatrix_apply]
         have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
         have hneg : ∀ z : ZMod 2, -z = z := by decide
         dsimp only [R, Matrix.of_apply]
         by_cases hlt : j.1 + 1 < d
         · rw [ite_eq_left hlt]
           have hcs : (cyclicShiftPerm d j).1 = j.1 + 1 := by
             simp [cyclicShiftPerm, Nat.mod_eq_of_lt hlt]
           have hnz : (cyclicShiftPerm d j).1 ≠ 0 := by omega
           have hiff : i = cyclicShiftPerm d j ↔ i.1 = j.1 + 1 := by
             rw [Fin.ext_iff, hcs]
           simp only [hnz, false_and, ↓reduceIte]
           exact if_congr hiff rfl rfl
         · rw [ite_eq_right hlt, hneg]
           have hcs0 : (cyclicShiftPerm d j).1 = 0 := by
             have : j.1 + 1 = d := by omega
             simp [cyclicShiftPerm, this]
           by_cases hi0 : i.1 = 0
           · have hi_eq : i = cyclicShiftPerm d j := Fin.ext (by omega)
             rw [ite_eq_left hi_eq, hi0, hf0]
           · have hi_ne : i ≠ cyclicShiftPerm d j := fun h ↦ hi0 (by rw [h, hcs0])
             rw [ite_eq_right hi_ne]
             have hpos : 0 < i.1 := by omega
             simp only [hcs0, hpos, true_and]
             rcases hz2 (f.coeff i.1) with h0 | h1
             · simp [h0]
             · simp [h1]
       · intro k _ hk
         change R.val i k * (if k = cyclicShiftPerm d j then 1 else 0) = 0
         simp [hk]
       · intro h; exact absurd (Finset.mem_univ _) h
     rw [← hP]; exact P.inv_val⟩

@[simp] theorem companionGL_val (d : ℕ) (f : (ZMod 2)[X]) (hd : 1 ≤ d) (hf0 : f.coeff 0 = 1) :
    (companionGL d f hd hf0).val = companionMatrix d f := by rfl

/-- The factorization `C_f = R_f * S_d` over `ZMod 2`, where `R_f` is the product of `CNOT_{0, j}`
over all `j > 0` with `f.coeff j = 1`, and if that set is nonempty with member `k`,
`R_f = Q * CNOT_{0, k} * Q` for `Q = ∏_{j ∈ S \ {k}} CNOT_{k, j}` (Lemma 1). -/
theorem companionGL_factor {d : ℕ} (f : (ZMod 2)[X]) (hd : 1 ≤ d) (hf0 : f.coeff 0 = 1) :
    (∃ (k : Fin d) (hk : 0 < k.1), f.coeff k.1 = 1 ∧
      ∃ Q : GL (Fin d) (ZMod 2),
        companionGL d f hd hf0 =
          Q * cnotTransvection ⟨0, hd⟩ k
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) *
          Q⁻¹ * permGL (cyclicShiftPerm d)) ∨
    (∀ j : Fin d, 0 < j.1 → f.coeff j.1 = 0) ∧
      companionGL d f hd hf0 = permGL (cyclicShiftPerm d) := by
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  by_cases hex : ∃ k : Fin d, 0 < k.1 ∧ f.coeff k.1 = 1
  · left
    obtain ⟨k, hk_pos, hk_one⟩ := hex
    let Qmat : Matrix (Fin d) (Fin d) (ZMod 2) := Matrix.of fun i j ↦
      if i = j then 1 else if j = k ∧ 0 < i.1 ∧ f.coeff i.1 = 1 then 1 else 0
    have hQ2 : Qmat * Qmat = 1 := by
      ext i m
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Qmat, Matrix.of_apply]
      have h2 : (1 : ZMod 2) + 1 = 0 := rfl
      by_cases him : i = m
      · subst him
        rw [ite_eq_left rfl, Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          by_cases hik : i = k
          · subst hik; simp [hji.symm, hji]
          · simp [hji.symm, hji, hik]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · rw [ite_eq_right him]
        by_cases hmk : m = k
        · subst hmk
          have hpair : ({i, m} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hpair, Finset.sum_pair him]
          · simp only [↓reduceIte, him, true_and, one_mul, mul_one]
            by_cases hcond : 0 < i.1 ∧ f.coeff i.1 = 1
            · simp [hcond, h2]
            · simp [hcond]
          · intro j _ hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            simp [Ne.symm hj.1, hj.2]
        · refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hjm : j = m
          · subst hjm; simp [him, hmk]
          · simp [hjm, hmk]
    let Q : GL (Fin d) (ZMod 2) := ⟨Qmat, Qmat, hQ2, hQ2⟩
    have h0k : (⟨0, hd⟩ : Fin d) ≠ k := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    refine ⟨k, hk_pos, hk_one, Q, ?_⟩
    apply Units.ext
    ext i j
    -- Check `(Q * E_{k, 0} * Q * S_d) = C_f` column-by-column.
    have hQE : (Q.val * (cnotTransvection ⟨0, hd⟩ k h0k).val * Q.inv) =
        Matrix.of fun r c ↦
          if r = c then 1 else if c.1 = 0 ∧ 0 < r.1 ∧ f.coeff r.1 = 1 then 1 else 0 := by
      ext r c
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, cnotTransvection_val]
      change (∑ m : Fin d, (∑ l : Fin d, Qmat r l *
          (Matrix.transvection k ⟨0, hd⟩ (1 : ZMod 2)) l m) * Qmat m c) = _
      have hQE1 (l m : Fin d) :
          (Matrix.transvection k ⟨0, hd⟩ (1 : ZMod 2)) l m =
            if l = m then 1 else if l = k ∧ m.1 = 0 then 1 else 0 := by
        simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single,
          Matrix.of_apply]
        by_cases hlm : l = m
        · subst hlm
          have hno : ¬(k = l ∧ (⟨0, hd⟩ : Fin d) = l) := fun ⟨h1, h2⟩ ↦ h0k (h2.trans h1.symm)
          simp [hno]
        · rw [ite_eq_right hlm, ite_eq_right hlm, zero_add]
          have hiff : (k = l ∧ (⟨0, hd⟩ : Fin d) = m) ↔ (l = k ∧ m.1 = 0) := by
            constructor
            · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
            · rintro ⟨rfl, hm0⟩; exact ⟨rfl, Fin.ext hm0.symm⟩
          exact if_congr hiff rfl rfl
      have hmid (m : Fin d) :
          (∑ l : Fin d, Qmat r l * (Matrix.transvection k ⟨0, hd⟩ (1 : ZMod 2)) l m) =
            Qmat r m + if m.1 = 0 then Qmat r k else 0 := by
        simp_rw [hQE1]
        by_cases hm0 : m.1 = 0
        · rw [ite_eq_left hm0]
          have hmk : k ≠ m := fun h ↦ h0k (Fin.ext (by rw [h]; exact hm0.symm))
          have hpair : ({m, k} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hpair, Finset.sum_pair hmk.symm]
          · simp [hm0, hmk]
          · intro l _ hl
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
            simp [hl.1, hl.2]
        · rw [ite_eq_right hm0, add_zero, Finset.sum_eq_single m]
          · simp
          · intro l _ hlm; simp [hlm, hm0]
          · intro hm; exact absurd (Finset.mem_univ m) hm
      simp_rw [hmid, add_mul, Finset.sum_add_distrib]
      have h1 : (∑ m : Fin d, Qmat r m * Qmat m c) = if r = c then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hQ2 r) c
      have h2 : (∑ m : Fin d, (if m.1 = 0 then Qmat r k else 0) * Qmat m c) =
          Qmat r k * Qmat ⟨0, hd⟩ c := by
        rw [Finset.sum_eq_single ⟨0, hd⟩]
        · simp
        · intro m _ hm
          have hm0 : m.1 ≠ 0 := fun h ↦ hm (Fin.ext h)
          simp [hm0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2]
      have hQ0 : Qmat ⟨0, hd⟩ c = if c.1 = 0 then 1 else 0 := by
        simp only [Qmat, Matrix.of_apply]
        have hiff : (⟨0, hd⟩ : Fin d) = c ↔ c.1 = 0 := ⟨fun h ↦ by rw [← h], fun h ↦ Fin.ext h.symm⟩
        by_cases hc0 : c.1 = 0
        · rw [ite_eq_left (hiff.mpr hc0), ite_eq_left hc0]
        · rw [ite_eq_right (mt hiff.mp hc0), ite_eq_right hc0]
          simp
      rw [hQ0]
      simp only [Matrix.of_apply]
      by_cases hrc : r = c
      · subst hrc
        rw [ite_eq_left rfl, ite_eq_left rfl]
        by_cases hr0 : r.1 = 0
        · have hrk : r ≠ k := fun h ↦ by rw [h] at hr0; omega
          have hQrk : Qmat r k = 0 := by simp [Qmat, hrk, hr0]
          simp [hr0, hQrk]
        · simp [hr0]
      · rw [ite_eq_right hrc, ite_eq_right hrc, zero_add]
        by_cases hc0 : c.1 = 0
        · rw [ite_eq_left hc0, mul_one]
          have hrpos : 0 < r.1 := by
            have : r.1 ≠ 0 := fun h ↦ hrc (Fin.ext (by omega))
            omega
          simp only [Qmat, Matrix.of_apply, hc0, hrpos, true_and]
          by_cases hrk : r = k
          · subst hrk; simp [hk_one]
          · simp [hrk]
        · simp [hc0]
    symm
    change ((Q.val * (cnotTransvection ⟨0, hd⟩ k h0k).val * Q.inv) *
        (permGL (cyclicShiftPerm d)).val) i j = companionMatrix d f i j
    rw [hQE, Matrix.mul_apply, Finset.sum_eq_single (cyclicShiftPerm d j)]
    · simp only [permGL, Matrix.of_apply, ↓reduceIte, mul_one, companionMatrix_apply]
      have hneg : ∀ z : ZMod 2, -z = z := by decide
      by_cases hlt : j.1 + 1 < d
      · rw [ite_eq_left hlt]
        have hcs : (cyclicShiftPerm d j).1 = j.1 + 1 := by
          simp [cyclicShiftPerm, Nat.mod_eq_of_lt hlt]
        have hnz : (cyclicShiftPerm d j).1 ≠ 0 := by omega
        have hiff : i = cyclicShiftPerm d j ↔ i.1 = j.1 + 1 := by rw [Fin.ext_iff, hcs]
        simp only [hnz, false_and, ↓reduceIte]
        exact if_congr hiff rfl rfl
      · rw [ite_eq_right hlt, hneg]
        have hcs0 : (cyclicShiftPerm d j).1 = 0 := by
          have : j.1 + 1 = d := by omega
          simp [cyclicShiftPerm, this]
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = cyclicShiftPerm d j := Fin.ext (by omega)
          rw [ite_eq_left hi_eq, hi0, hf0]
        · have hi_ne : i ≠ cyclicShiftPerm d j := fun h ↦ hi0 (by rw [h, hcs0])
          rw [ite_eq_right hi_ne]
          have hpos : 0 < i.1 := by omega
          simp only [hcs0, hpos, true_and]
          rcases hz2 (f.coeff i.1) with h0 | h1
          · simp [h0]
          · simp [h1]
    · intro l _ hl
      change _ * (if l = cyclicShiftPerm d j then 1 else 0) = 0
      simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  · right
    have hall : ∀ j : Fin d, 0 < j.1 → f.coeff j.1 = 0 := by
      intro j hj
      rcases hz2 (f.coeff j.1) with h0 | h1
      · exact h0
      · exact absurd ⟨j, hj, h1⟩ hex
    refine ⟨hall, ?_⟩
    apply Units.ext
    change companionMatrix d f = (permGL (cyclicShiftPerm d)).val
    rw [← companion_xd_add_one_eq_permGL hd]
    ext i j
    simp only [companionMatrix_apply]
    by_cases hlt : j.1 + 1 < d
    · simp [hlt]
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      congr 1
      by_cases hi0 : i.1 = 0
      · rw [hi0, hf0, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
        have hd0 : (0 : ℕ) ≠ d := by omega
        simp [hd0]
      · rw [hall i (by omega), Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
        have hne : i.1 ≠ d := Nat.ne_of_lt i.2
        simp [hne, hi0]

/-! ### Lemma 1 (`thm:controlledcompanionmatrix`) and Lemma 2 (`thm:controlledxp1companion`) -/

/-- Controlled reversal layer `c(revPerm d m hm)` using `m / 2` `circuitCSwap` gadgets. -/
noncomputable def controlledRevCircuit (d m : ℕ) (hm : m ≤ d) : Circuit (d + 1) :=
  ((revSwapPairs d m hm).attach.map fun ⟨p, hp⟩ ↦
    let hne := revSwapPairs_ne hm hp
    circuitCSwap (0 : Fin (d + 1)) p.1.succ p.2.succ (Fin.succ_ne_zero _).symm
      (Fin.succ_ne_zero _).symm (fun h ↦ hne (Fin.succ_injective _ h))).flatten

theorem controlledRevCircuit_spec (d m : ℕ) (hm : m ≤ d) :
    Circuit.IsOver cliffordToffoliGateSet (controlledRevCircuit d m hm) ∧
    Circuit.matrix (controlledRevCircuit d m hm) =
      controlledUnitary (cnotUnitary (permGL (revPerm d m hm))) ∧
    toffoliCount (controlledRevCircuit d m hm) = m / 2 := by
  have haux : ∀ (ps : List (Fin d × Fin d)) (hne : ∀ p ∈ ps, p.1 ≠ p.2),
      let C : Circuit (d + 1) :=
        (ps.attach.map fun ⟨p, hp⟩ ↦
          circuitCSwap (0 : Fin (d + 1)) p.1.succ p.2.succ (Fin.succ_ne_zero _).symm
            (Fin.succ_ne_zero _).symm (fun h ↦ hne p hp (Fin.succ_injective _ h))).flatten
      Circuit.IsOver cliffordToffoliGateSet C ∧
      Circuit.matrix C =
        controlledUnitary (cnotUnitary (permGL
          ((ps.map fun p ↦ Equiv.swap p.1 p.2).reverse.prod))) ∧
      toffoliCount C = ps.length := by
    intro ps
    induction ps with
    | nil =>
      intro _
      refine ⟨isOver_nil _, ?_, by simp⟩
      simp [permGL_one, cnotUnitary_one, controlledUnitary_one]
    | cons p ps ih =>
      intro hne
      have hp : p.1 ≠ p.2 := hne p List.mem_cons_self
      obtain ⟨h_over, h_mat, h_cnt⟩ := ih (fun q hq ↦ hne q (List.mem_cons_of_mem _ hq))
      have hsplit : ((p :: ps).attach.map fun ⟨q, hq⟩ ↦
          circuitCSwap (0 : Fin (d + 1)) q.1.succ q.2.succ (Fin.succ_ne_zero _).symm
            (Fin.succ_ne_zero _).symm (fun h ↦ hne q hq (Fin.succ_injective _ h))).flatten =
          circuitCSwap (0 : Fin (d + 1)) p.1.succ p.2.succ (Fin.succ_ne_zero _).symm
            (Fin.succ_ne_zero _).symm (fun h ↦ hp (Fin.succ_injective _ h)) ++
          (ps.attach.map fun ⟨q, hq⟩ ↦
            circuitCSwap (0 : Fin (d + 1)) q.1.succ q.2.succ (Fin.succ_ne_zero _).symm
              (Fin.succ_ne_zero _).symm
              (fun h ↦ hne q (List.mem_cons_of_mem _ hq) (Fin.succ_injective _ h))).flatten := by
        simp only [List.attach_cons, List.map_cons, List.flatten_cons, List.map_map]
        rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hsplit]
        exact isOver_append (circuitCSwap_isOver _ _ _ _ _ _) h_over
      · rw [hsplit, Circuit.matrix_append, h_mat, circuitCSwap_matrix]
        have hswap_ctrl :
            place (wire3 (0 : Fin (d + 1)) p.1.succ p.2.succ (Fin.succ_ne_zero _).symm
              (Fin.succ_ne_zero _).symm (fun h ↦ hp (Fin.succ_injective _ h)))
              (controlledUnitary swapGate) =
            controlledUnitary (cnotUnitary (permGL (Equiv.swap p.1 p.2))) := by
          rw [cnotUnitary_permGL_swap p.1 p.2 hp]
          apply Subtype.ext
          ext y x
          rw [place_apply, controlledUnitary_apply, controlledUnitary_apply, place_apply]
          let w3 := wire3 (0 : Fin (d + 1)) p.1.succ p.2.succ (Fin.succ_ne_zero _).symm
            (Fin.succ_ne_zero _).symm (fun h ↦ hp (Fin.succ_injective _ h))
          have hiff0 : (∀ j : Fin (d + 1), (¬∃ i : Fin 3, w3 i = j) → y j = x j) ∧ y 0 = x 0 ↔
              y 0 = x 0 ∧ ∀ j : Fin d,
                (¬∃ i : Fin 2, wire2 p.1 p.2 hp i = j) → (y ∘ Fin.succ) j = (x ∘ Fin.succ) j := by
            constructor
            · rintro ⟨hoff, h0⟩
              refine ⟨h0, fun j hj ↦ hoff j.succ ?_⟩
              rintro ⟨i, hi⟩
              fin_cases i
              · exact Fin.succ_ne_zero j hi.symm
              · exact hj ⟨0, Fin.succ_injective _ hi⟩
              · exact hj ⟨1, Fin.succ_injective _ hi⟩
            · rintro ⟨h0, hoff⟩
              refine ⟨fun j ↦ ?_, h0⟩
              refine Fin.cases (fun _ ↦ h0) (fun j' hj ↦ hoff j' ?_) j
              rintro ⟨i, hi⟩
              fin_cases i
              · exact hj ⟨1, by simpa [w3, wire3_one, wire2_zero] using congrArg Fin.succ hi⟩
              · exact hj ⟨2, by simpa [w3, wire3_two, wire2_one] using congrArg Fin.succ hi⟩
          by_cases h0 : y 0 = x 0
          · rw [ite_eq_left h0]
            cases hx0 : x 0
            · have hy0 : y 0 = false := h0.trans hx0
              have hcomp_eq : (y ∘ w3) ∘ Fin.succ = (x ∘ w3) ∘ Fin.succ ↔
                  y p.1.succ = x p.1.succ ∧ y p.2.succ = x p.2.succ := by
                simp [funext_iff, Fin.forall_fin_two, w3, wire3_one, wire3_two]
              simp only [Function.comp_apply, wire3_zero, hy0, hx0, ↓reduceIte, Bool.false_eq_true]
              change (if ∀ j : Fin (d + 1), (¬∃ i : Fin 3, w3 i = j) → y j = x j then
                  if (y ∘ w3) ∘ Fin.succ = (x ∘ w3) ∘ Fin.succ then (1 : ℂ) else 0 else 0) = _
              rw [if_congr hcomp_eq rfl rfl, ← ite_and]
              have hiff_f : ((∀ j : Fin (d + 1), (¬∃ i : Fin 3, w3 i = j) → y j = x j) ∧
                  (y p.1.succ = x p.1.succ ∧ y p.2.succ = x p.2.succ)) ↔
                  y ∘ Fin.succ = x ∘ Fin.succ := by
                constructor
                · rintro ⟨hoff, h1, h2⟩
                  funext j
                  by_cases hj1 : j = p.1
                  · subst hj1; exact h1
                  · by_cases hj2 : j = p.2
                    · subst hj2; exact h2
                    · exact hoff j.succ (by
                        rintro ⟨i, hi⟩
                        fin_cases i
                        · exact Fin.succ_ne_zero j hi.symm
                        · exact hj1 (Fin.succ_injective _ hi.symm)
                        · exact hj2 (Fin.succ_injective _ hi.symm))
                · intro hs
                  refine ⟨fun j _ ↦ Fin.cases h0 (fun j' ↦ congrFun hs j') j,
                    congrFun hs p.1, congrFun hs p.2⟩
              exact if_congr hiff_f rfl rfl
            · have hy0 : y 0 = true := h0.trans hx0
              simp only [Function.comp_apply, wire3_zero, hy0, hx0, ↓reduceIte]
              have hsw : ((y ∘ w3) ∘ Fin.succ) = (y ∘ Fin.succ) ∘ wire2 p.1 p.2 hp := by
                funext i; fin_cases i <;> rfl
              have hswx : ((x ∘ w3) ∘ Fin.succ) = (x ∘ Fin.succ) ∘ wire2 p.1 p.2 hp := by
                funext i; fin_cases i <;> rfl
              change (if ∀ j : Fin (d + 1), (¬∃ i : Fin 3, w3 i = j) → y j = x j then
                  (swapGate : Matrix _ _ ℂ) ((y ∘ w3) ∘ Fin.succ) ((x ∘ w3) ∘ Fin.succ) else 0) = _
              rw [hsw, hswx]
              have hcond : (∀ j : Fin (d + 1), (¬∃ i : Fin 3, w3 i = j) → y j = x j) ↔
                  ∀ j : Fin d, (¬∃ i : Fin 2, wire2 p.1 p.2 hp i = j) →
                    (y ∘ Fin.succ) j = (x ∘ Fin.succ) j := by
                have := hiff0; tauto
              exact if_congr hcond rfl rfl
          · rw [ite_eq_right h0]
            by_cases hoff : ∀ j : Fin (d + 1), (¬∃ i : Fin 3, w3 i = j) → y j = x j
            · change (if ∀ j : Fin (d + 1), (¬∃ i : Fin 3, w3 i = j) → y j = x j then
                if (y ∘ w3) 0 = (x ∘ w3) 0 then _ else 0 else 0) = 0
              rw [ite_eq_left hoff, ite_eq_right (by simpa [w3, wire3_zero] using h0)]
            · change (if ∀ j : Fin (d + 1), (¬∃ i : Fin 3, w3 i = j) → y j = x j then _ else 0) = 0
              rw [ite_eq_right hoff]
        rw [hswap_ctrl, ← controlledUnitary_mul, ← cnotUnitary_mul, ← permGL_mul]
        simp [List.map_cons, List.reverse_cons]
      · rw [hsplit, toffoliCount_append, circuitCSwap_toffoliCount, h_cnt, List.length_cons,
          Nat.add_comm]
  obtain ⟨h1, h2, h3⟩ := haux (revSwapPairs d m hm) (fun p hp ↦ revSwapPairs_ne hm hp)
  unfold controlledRevCircuit
  refine ⟨h1, ?_, by rw [h3, revSwapPairs_length]⟩
  -- Since the swaps in `revSwapPairs d m hm` are pairwise disjoint, they commute, so reversing
  -- their order yields the same permutation!
  have hrev_eq : ((revSwapPairs d m hm).map fun p ↦ Equiv.swap p.1 p.2).reverse.prod =
      ((revSwapPairs d m hm).map fun p ↦ Equiv.swap p.1 p.2).prod := by
    have hcomm : ∀ (l : List (Equiv.Perm (Fin d))),
        l.Pairwise Commute → l.reverse.prod = l.prod := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a l ihl =>
        intro hp
        obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hp
        rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons, ihl hl]
        have hac : Commute l.prod a := by
          clear ihl hl hp
          induction l with
          | nil => exact Commute.one_left a
          | cons b l ihl' =>
            rw [List.prod_cons]
            exact Commute.mul_left (ha b List.mem_cons_self).symm
              (ihl' fun c hc ↦ ha c (List.mem_cons_of_mem _ hc))
        exact hac
    apply hcomm
    rw [List.pairwise_map]
    refine (revSwapPairs_pairwise_disjoint hm).imp ?_
    intro p q ⟨h11, h12, h21, h22⟩
    apply Equiv.ext
    intro x
    simp only [Equiv.Perm.mul_apply]
    by_cases hxp1 : x = p.1
    · subst hxp1
      rw [Equiv.swap_apply_of_ne_of_ne h11 h12, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne h21 h22]
    · by_cases hxp2 : x = p.2
      · subst hxp2
        rw [Equiv.swap_apply_of_ne_of_ne h21 h22, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne h11 h12]
      · by_cases hxq1 : x = q.1
        · subst hxq1
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h12.symm h22.symm,
            Equiv.swap_apply_of_ne_of_ne hxp1 hxp2, Equiv.swap_apply_left]
        · by_cases hxq2 : x = q.2
          · subst hxq2
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h11.symm h21.symm,
              Equiv.swap_apply_of_ne_of_ne hxp1 hxp2, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hxq1 hxq2, Equiv.swap_apply_of_ne_of_ne hxp1 hxp2,
              Equiv.swap_apply_of_ne_of_ne hxq1 hxq2]
  rw [h2, hrev_eq, prod_swap_revSwapPairs hm]

/-- **Lemma 1 (`thm:controlledcompanionmatrix`)**: For any polynomial `f ∈ (ZMod 2)[X]` and
`d ≥ 2` with `f.coeff 0 = 1`, the controlled companion matrix `c(C_f)` can be implemented without
ancillas over `cliffordToffoliGateSet` using at most `d` Toffoli gates (and exactly `d` Toffoli
gates whenever `∃ j : Fin d, 0 < j.1 ∧ f.coeff j.1 = 1`). -/
theorem controlled_companion_matrix {d : ℕ} (hd : 2 ≤ d) (f : (ZMod 2)[X])
    (hf0 : f.coeff 0 = 1) :
    ∃ W : Circuit (d + 1),
      Circuit.IsOver cliffordToffoliGateSet W ∧
      Circuit.matrix W = controlledUnitary (cnotUnitary (companionGL d f (by omega) hf0)) ∧
      toffoliCount W ≤ d ∧
      ((∃ j : Fin d, 0 < j.1 ∧ f.coeff j.1 = 1) → toffoliCount W = d) := by
  have hd1 : 1 ≤ d := by omega
  -- First build `c(S_d)` as `controlledRevCircuit d (d - 1) ++ controlledRevCircuit d d`.
  obtain ⟨hR1_over, hR1_mat, hR1_cnt⟩ := controlledRevCircuit_spec d (d - 1) (Nat.sub_le d 1)
  obtain ⟨hR2_over, hR2_mat, hR2_cnt⟩ := controlledRevCircuit_spec d d le_rfl
  let Wshift : Circuit (d + 1) :=
    controlledRevCircuit d (d - 1) (Nat.sub_le d 1) ++ controlledRevCircuit d d le_rfl
  have hWshift_over : Circuit.IsOver cliffordToffoliGateSet Wshift :=
    isOver_append hR1_over hR2_over
  have hWshift_mat :
      Circuit.matrix Wshift = controlledUnitary (cnotUnitary (permGL (cyclicShiftPerm d))) := by
    rw [Circuit.matrix_append, hR2_mat, hR1_mat, ← controlledUnitary_mul, ← cnotUnitary_mul,
      ← permGL_mul, revPerm_mul_revPerm_eq_cyclicShift hd1]
  have hWshift_cnt : toffoliCount Wshift = d - 1 := by
    rw [toffoliCount_append, hR1_cnt, hR2_cnt]; omega
  rcases companionGL_factor f hd1 hf0 with ⟨k, hk_pos, hk_one, Q, hfac⟩ | ⟨hall, hfac⟩
  · obtain ⟨CQ, hCQ_over, hCQ_mat⟩ := exists_cnotCircuit_of_invertible Q
    obtain ⟨CQinv, hCQinv_over, hCQinv_mat⟩ := exists_cnotCircuit_of_invertible Q⁻¹
    have h0k : (⟨0, hd1⟩ : Fin d) ≠ k := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    let Tmid : PlacedGate (d + 1) :=
      placedToffoli 0 (⟨0, hd1⟩ : Fin d).succ k.succ (Fin.succ_ne_zero _).symm
        (Fin.succ_ne_zero _).symm (fun h ↦ h0k (Fin.succ_injective _ h))
    let WR : Circuit (d + 1) :=
      CQinv.mapWires (targetEmb d) ++ [Tmid] ++ CQ.mapWires (targetEmb d)
    have hWR_cnt : toffoliCount (Wshift ++ WR) = d := by
      have hc1 : toffoliCount (CQinv.mapWires (targetEmb d)) = 0 := by
        rw [toffoliCount_mapWires]
        exact toffoliCount_eq_zero_of_disjoint hCQinv_over disjoint_cnot_toffoliOnly
      have hc2 : toffoliCount (CQ.mapWires (targetEmb d)) = 0 := by
        rw [toffoliCount_mapWires]
        exact toffoliCount_eq_zero_of_disjoint hCQ_over disjoint_cnot_toffoliOnly
      have hcT : toffoliCount [Tmid] = 1 :=
        toffoliCount_singleton_of_mem (placedToffoli_mem_toffoliOnly _ _ _ _ _ _)
      simp only [WR, toffoliCount_append, hWshift_cnt, hc1, hcT, hc2]
      omega
    refine ⟨Wshift ++ WR, ?_, ?_, by omega, fun _ ↦ hWR_cnt⟩
    · refine isOver_append hWshift_over (isOver_append (isOver_append ?_ ?_) ?_)
      · exact isOver_mapWires _ (isOver_mono (cnotGateSet_subset_clifford.trans
          cliffordGateSet_subset_cliffordToffoli) hCQinv_over)
      · exact isOver_cons (placedToffoli_mem_cliffordToffoli _ _ _ _ _ _) (isOver_nil _)
      · exact isOver_mapWires _ (isOver_mono (cnotGateSet_subset_clifford.trans
          cliffordGateSet_subset_cliffordToffoli) hCQ_over)
    · rw [Circuit.matrix_append, Circuit.matrix_append, Circuit.matrix_append,
        circuit_matrix_mapWires_eq_place, circuit_matrix_mapWires_eq_place, hCQ_mat, hCQinv_mat,
        Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
      have hTmid : Tmid.matrix =
          controlledUnitary (cnotUnitary (cnotTransvection ⟨0, hd1⟩ k h0k)) := by
        rw [placedToffoli_eq_controlled_cnot, placedCNOT_matrix_eq_cnotUnitary]
      rw [hTmid, hWshift_mat]
      have hconj : place (targetEmb d) (cnotUnitary Q) *
          controlledUnitary (cnotUnitary (cnotTransvection ⟨0, hd1⟩ k h0k)) *
          place (targetEmb d) (cnotUnitary Q⁻¹) =
          controlledUnitary (cnotUnitary (Q * cnotTransvection ⟨0, hd1⟩ k h0k * Q⁻¹)) := by
        rw [cnotUnitary_mul, cnotUnitary_mul, cnotUnitary_inv, controlledUnitary_conj]; rfl
      rw [← mul_assoc, hconj, ← controlledUnitary_mul, ← cnotUnitary_mul, ← hfac]
  · refine ⟨Wshift, hWshift_over, by rw [hWshift_mat, hfac], by omega, ?_⟩
    rintro ⟨j, hj_pos, hj_one⟩
    have h0 := hall j hj_pos
    rw [h0] at hj_one
    exact absurd hj_one (by decide)

/-- The invertible bidiagonal matrix `B_d ∈ GL (Fin d) (ZMod 2)`. -/
noncomputable def bidiagGL (d : ℕ) : GL (Fin d) (ZMod 2) :=
  (isUnit_bidiagMatrix d).unit

@[simp] theorem bidiagGL_val (d : ℕ) : (bidiagGL d).val = bidiagMatrix d :=
  IsUnit.unit_spec (isUnit_bidiagMatrix d)

/-- Explicit `(d - 1)`-gate CNOT circuit implementing `bidiagGL d`:
`CNOT_{d-2, d-1}` first, down to `CNOT_{0, 1}` last (`main.tex:227-232`). -/
noncomputable def bidiagCircuit (d : ℕ) : Circuit d :=
  ((List.finRange (d - 1)).reverse.map fun i ↦
    placedCNOT ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega))

theorem bidiagCircuit_spec (d : ℕ) :
    Circuit.IsOver cnotGateSet (bidiagCircuit d) ∧
    (bidiagCircuit d).length = d - 1 ∧
    Circuit.matrix (bidiagCircuit d) = cnotUnitary (bidiagGL d) := by
  have hover : Circuit.IsOver cnotGateSet (bidiagCircuit d) := by
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    exact placedCNOT_mem_cnot _ _ _
  have hlen : (bidiagCircuit d).length = d - 1 := by simp [bidiagCircuit]
  refine ⟨hover, hlen, ?_⟩
  let partialMat (k : ℕ) : Matrix (Fin d) (Fin d) (ZMod 2) :=
    Matrix.of fun r c ↦ if r = c ∨ (r.1 = c.1 + 1 ∧ r.1 ≤ k) then 1 else 0
  have hind : ∀ (k : ℕ) (hk : k ≤ d - 1),
      ∃ G : GL (Fin d) (ZMod 2),
        G.val = partialMat k ∧
        Circuit.matrix ((List.finRange k).reverse.map fun i ↦
          placedCNOT ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega)) = cnotUnitary G := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, ?_, ?_⟩
      · ext r c
        simp only [Units.val_one, Matrix.one_apply, partialMat, Matrix.of_apply, Nat.le_zero]
        have hno : ¬(r.1 = c.1 + 1 ∧ r.1 = 0) := by omega
        simp [hno]
      · simp [cnotUnitary_one]
    | succ k ih =>
      intro hk
      obtain ⟨G, hGval, hGmat⟩ := ih (Nat.le_of_succ_le hk)
      have hne : (⟨k, by omega⟩ : Fin d) ≠ ⟨k + 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      refine ⟨G * cnotTransvection ⟨k, by omega⟩ ⟨k + 1, by omega⟩ hne, ?_, ?_⟩
      · ext r c
        rw [Units.val_mul, cnotTransvection_val, hGval, Matrix.mul_apply]
        simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single,
          Matrix.of_apply, mul_add, Finset.sum_add_distrib]
        have h1 : (∑ j : Fin d, partialMat k r j * if j = c then (1 : ZMod 2) else 0) =
            partialMat k r c := by
          rw [Finset.sum_eq_single c]
          · simp
          · intro j _ hj; simp [hj]
          · intro hc; exact absurd (Finset.mem_univ c) hc
        have h2 : (∑ j : Fin d, partialMat k r j *
            if (⟨k + 1, by omega⟩ : Fin d) = j ∧ (⟨k, by omega⟩ : Fin d) = c then (1 : ZMod 2)
            else 0) = if c.1 = k then partialMat k r ⟨k + 1, by omega⟩ else 0 := by
          by_cases hck : c.1 = k
          · have hcEq : (⟨k, by omega⟩ : Fin d) = c := Fin.ext hck.symm
            rw [ite_eq_left hck, Finset.sum_eq_single ⟨k + 1, by omega⟩]
            · simp [hcEq]
            · intro j _ hj; simp [Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right hck]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hcNe : (⟨k, by omega⟩ : Fin d) ≠ c := fun h ↦ hck (congrArg Fin.val h).symm
            simp [hcNe]
        rw [h1, h2]
        simp only [partialMat, Matrix.of_apply]
        by_cases hck : c.1 = k
        · rw [ite_eq_left hck]
          by_cases hrk1 : r.1 = k + 1
          · have hrEq : r = ⟨k + 1, by omega⟩ := Fin.ext hrk1
            have hrc : r ≠ c := fun h ↦ by rw [h] at hrk1; omega
            have hno1 : ¬(r = c ∨ (r.1 = c.1 + 1 ∧ r.1 ≤ k)) := by omega
            have hyes1 : r = ⟨k + 1, by omega⟩ ∨ (r.1 = (k + 1) + 1 ∧ r.1 ≤ k) := Or.inl hrEq
            have hyes2 : r = c ∨ (r.1 = c.1 + 1 ∧ r.1 ≤ k + 1) := Or.inr ⟨by omega, by omega⟩
            rw [ite_eq_right hno1, ite_eq_left hyes1, ite_eq_left hyes2, zero_add]
          · have hno1 : ¬(r = ⟨k + 1, by omega⟩ ∨ (r.1 = (k + 1) + 1 ∧ r.1 ≤ k)) := by
              rintro (h | ⟨h1, h2⟩)
              · exact hrk1 (congrArg Fin.val h)
              · omega
            have hiff : (r = c ∨ (r.1 = c.1 + 1 ∧ r.1 ≤ k)) ↔
                (r = c ∨ (r.1 = c.1 + 1 ∧ r.1 ≤ k + 1)) := by omega
            rw [ite_eq_right hno1, add_zero, if_congr hiff rfl rfl]
        · rw [ite_eq_right hck, add_zero]
          have hiff : (r = c ∨ (r.1 = c.1 + 1 ∧ r.1 ≤ k)) ↔
              (r = c ∨ (r.1 = c.1 + 1 ∧ r.1 ≤ k + 1)) := by omega
          exact if_congr hiff rfl rfl
      · rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_cons, List.map_reverse, List.map_map,
          Circuit.matrix_cons, placedCNOT_matrix_eq_cnotUnitary, cnotUnitary_mul]
        congr 1
        rw [← hGmat]
        congr 1
        rw [List.map_reverse]
        rfl
  obtain ⟨G, hGval, hGmat⟩ := hind (d - 1) le_rfl
  rw [bidiagCircuit, hGmat]
  congr 1
  apply Units.ext
  rw [hGval, bidiagGL_val]
  ext r c
  rw [bidiagMatrix_apply]
  simp only [partialMat, Matrix.of_apply]
  have hiff : (r = c ∨ (r.1 = c.1 + 1 ∧ r.1 ≤ d - 1)) ↔ (r.1 = c.1 ∨ r.1 = c.1 + 1) := by
    constructor
    · rintro (rfl | ⟨h1, _⟩)
      · exact Or.inl rfl
      · exact Or.inr h1
    · rintro (h | h)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr ⟨h, by omega⟩
  exact if_congr hiff rfl rfl

/-- **Lemma 2 (`thm:controlledxp1companion`)**: For any `d ≥ 1`, the controlled CNOT circuit with
parity matrix `C_{(X + 1)^d}` can be implemented without ancillas over `cliffordToffoliGateSet`
using exactly `d - 1` Toffoli gates. -/
theorem controlled_xp1_companion {d : ℕ} (hd : 1 ≤ d) :
    ∃ W : Circuit (d + 1),
      Circuit.IsOver cliffordToffoliGateSet W ∧
      Circuit.matrix W = controlledUnitary (cnotUnitary
        (companionGL d ((Polynomial.X + 1 : (ZMod 2)[X]) ^ d) hd (by
          rw [Polynomial.coeff_zero_eq_eval_zero]; simp))) ∧
      toffoliCount W = d - 1 := by
  have hf0 : ((Polynomial.X + 1 : (ZMod 2)[X]) ^ d).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; simp
  obtain ⟨CM, hCM_over, hCM_mat⟩ := exists_cnotCircuit_of_invertible (pascalGL d)
  obtain ⟨hB_over, hB_len, hB_mat⟩ := bidiagCircuit_spec d
  obtain ⟨hcB_over, hcB_mat, hcB_cnt⟩ := controlCNOTCircuit_spec hB_over
  let W : Circuit (d + 1) :=
    CM.mapWires (targetEmb d) ++ controlCNOTCircuit (bidiagCircuit d) ++ CM.mapWires (targetEmb d)
  refine ⟨W, ?_, ?_, ?_⟩
  · have hM_over : Circuit.IsOver cliffordToffoliGateSet (CM.mapWires (targetEmb d)) :=
      isOver_mapWires _ (isOver_mono (cnotGateSet_subset_clifford.trans
        cliffordGateSet_subset_cliffordToffoli) hCM_over)
    exact isOver_append (isOver_append hM_over hcB_over) hM_over
  · rw [Circuit.matrix_append, Circuit.matrix_append, circuit_matrix_mapWires_eq_place,
      hcB_mat, hB_mat, hCM_mat]
    have hinv : pascalGL d = (pascalGL d)⁻¹ := (pascalGL_inv d).symm
    have hcomp_eq : companionGL d ((Polynomial.X + 1 : (ZMod 2)[X]) ^ d) hd hf0 =
        (pascalGL d)⁻¹ * bidiagGL d * pascalGL d := by
      apply Units.ext
      change companionMatrix d ((Polynomial.X + 1 : (ZMod 2)[X]) ^ d) =
        ((pascalGL d)⁻¹).val * (bidiagGL d).val * (pascalGL d).val
      rw [bidiagGL_val, companion_xp1_eq_conj_bidiag]
    rw [hcomp_eq, cnotUnitary_mul, cnotUnitary_mul, cnotUnitary_inv,
      show (cnotUnitary (pascalGL d))⁻¹ * cnotUnitary (bidiagGL d) * cnotUnitary (pascalGL d) =
        (cnotUnitary (pascalGL d))⁻¹ * cnotUnitary (bidiagGL d) *
          ((cnotUnitary (pascalGL d))⁻¹)⁻¹ by simp,
      controlledUnitary_conj, ← cnotUnitary_inv, ← hinv]
    simp only [placeTarget_eq_place, ← cnotUnitary_inv, ← hinv, mul_assoc]
  · have hM0 : toffoliCount (CM.mapWires (targetEmb d)) = 0 := by
      rw [toffoliCount_mapWires]
      exact toffoliCount_eq_zero_of_disjoint hCM_over disjoint_cnot_toffoliOnly
    dsimp only [W]
    rw [toffoliCount_append, toffoliCount_append, hM0, hcB_cnt, hB_len]
    omega

end Papers.arxiv_2512_24982
