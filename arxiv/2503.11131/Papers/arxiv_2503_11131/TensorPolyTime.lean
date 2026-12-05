module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Venkatesan Guruswami,
   Xuandi Ren, "PCP-free APX-Hardness of Nearest Codeword and Minimum Distance",
   arXiv:2503.11131, https://arxiv.org/abs/2503.11131. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import Papers.arxiv_2503_11131.LinearAlgebraPolyTime
public import Papers.arxiv_2503_11131.TensorRank

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time MDP Tensoring and Distinguished-Coordinate MDP-to-NCP Reduction

This module formalizes executable MDP tensoring and the gap-preserving Karp reduction from
distinguished-coordinate MDP to NCP (`arXiv:2503.11131`, Sections 4, 5, and Appendix B):

- **Tensoring of MDP instances (`tensorMDP`, `tensorPowMDP`, `tensorPowMDPBudget`)**: Kronecker
  product of bases preserving linear independence, subspace tensor product, minimum distance,
  and the distinguished-coordinate property, computable in polynomial time for any constant power
  `t` and in polynomial time in `(input, budget)` with a unary budget for quasipolynomial powers.
- **Distinguished-coordinate MDP to NCP Karp reduction (`distMdpToNcp`)** (`main.tex:387-395`):
  maps `V ⊆ F ^ N` to the affine subspace `V' = {x ∈ V : xₙ = 1}` (or the canonical all-ones
  singleton when `V'` is empty) in polynomial time, proving
  `polyTimeReducible_distGapMDP_gapNCP` and exposing the direction subspace characterization
  `distMdpToNcp_direction` needed for Remark 14 (`GapRNC`).
-/

public section

namespace Papers.arxiv_2503_11131

open Finset Turing.MultiTapeTM ComputableInPolyTime

private lemma getD_of_lt'' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma getD_of_le'' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

private lemma getD_append_left'' {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [getD_of_lt'' (l₁ ++ l₂) d (by simp; omega), List.getElem_append_left hi,
    getD_of_lt'' l₁ d hi]

private lemma getD_append_right'' {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  by_cases h : i < (l₁ ++ l₂).length
  · rw [getD_of_lt'' (l₁ ++ l₂) d h, List.getElem_append_right hi,
      getD_of_lt'' l₂ d (by simp at h; omega)]
  · rw [getD_of_le'' (l₁ ++ l₂) d (by omega), getD_of_le'' l₂ d (by simp at h; omega)]

private theorem length_encList_F_le'' {F : Type} [Finite F] (l : List F) :
    (encList (encFinite F) l).length ≤ l.length * (2 * Nat.card F + 2) :=
  (length_encList_le (encFinite F) l (b := Nat.card F)
    (fun a _ => (length_encFinite_lt a).le)).trans (Nat.mul_le_mul_left _ (by omega))

/-! ### Executable Kronecker tensoring of MDP instances -/

/-- Kronecker product of two coefficient lists `u` and `v` over `F`. -/
@[expose] def kronList {F : Type*} [Mul F] (u v : List F) : List F :=
  u.flatMap fun a => v.map fun b => a * b

/-- Tensor product of two `MDPInstance`s via Kronecker product of basis vectors. -/
@[expose] def tensorMDP {F : Type} [Mul F] (V₁ V₂ : MDPInstance F) : MDPInstance F where
  dim := V₁.dim * V₂.dim
  basis := V₁.basis.flatMap fun u => V₂.basis.map fun v => kronList u v

/-- Iterated `t`-fold tensor power of an `MDPInstance`. -/
@[expose] def tensorPowMDP {F : Type} [Semiring F] (V : MDPInstance F) : ℕ → MDPInstance F
  | 0 => ⟨1, [[1]]⟩
  | t + 1 => tensorMDP (tensorPowMDP V t) V

/-- Budget-capped `t`-fold tensor power of an `MDPInstance`: performs `tensorMDP` at each step
whenever the resulting dimension and basis size stay within `budget` and every basis vector of `V`
has length at most `V.dim`, matching `tensorPowMDP` on well-formed instances whenever
`budget ≥ max (V.dim ^ t) (V.basis.length ^ t)`. -/
def tensorPowMDPBudget {F : Type} [Semiring F] (V : MDPInstance F) (t budget : ℕ) :
    MDPInstance F :=
  (List.range t).foldl
    (fun acc _ =>
      if acc.dim * V.dim ≤ budget ∧ acc.basis.length * V.basis.length ≤ budget ∧
          V.basis.all fun w => decide (w.length ≤ V.dim) then
        tensorMDP acc V
      else acc)
    ⟨1, [[1]]⟩

/-- `vecOfList (n * m) (kronList u v) = kronVec (vecOfList n u) (vecOfList m v)`. -/
theorem vecOfList_kronList {F : Type*} [Semiring F] {n m : ℕ}
    {u v : List F} (hu : u.length = n) (hv : v.length = m) :
    vecOfList (n * m) (kronList u v) = kronVec (vecOfList n u) (vecOfList m v) := by
  ext k
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp only [vecOfList_apply, kronVec_apply, Equiv.symm_apply_apply]
  have hidx : (finProdFinEquiv (i, j)).val = i.val * m + j.val := by
    change j.val + m * i.val = i.val * m + j.val
    ring
  rw [hidx]
  have hflat : ∀ (L : List F) (p q : ℕ), p < L.length → q < m →
      (L.flatMap fun a => v.map fun b => a * b).getD (p * m + q) 0 =
        L.getD p 0 * v.getD q 0 := by
    intro L
    induction L with
    | nil => intro p _ hp; exact absurd hp (Nat.not_lt_zero p)
    | cons a L ih =>
      intro p q hp hq
      rw [List.flatMap_cons]
      have hlen_map : (v.map fun b => a * b).length = m := by simp [hv]
      cases p with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.getD_cons_zero]
        rw [getD_append_left'' _ _ _ (by omega), getD_of_lt'' _ _ (by omega),
          List.getElem_map, getD_of_lt'' v 0 (by omega)]
      | succ p' =>
        have hle : (v.map fun b => a * b).length ≤ (p' + 1) * m + q := by
          rw [hlen_map, Nat.succ_mul]; omega
        rw [getD_append_right'' _ _ _ hle, hlen_map,
          show (p' + 1) * m + q - m = p' * m + q by rw [Nat.succ_mul]; omega,
          List.getD_cons_succ]
        exact ih p' q (by simpa using hp) hq
  exact hflat u i.val j.val (by omega) j.isLt

/-- Exact specification of `tensorMDP`: preserves well-formedness and computes `flatTensorCode`. -/
theorem tensorMDP_spec {F : Type} [Field F] {V₁ V₂ : MDPInstance F}
    (h₁ : V₁.IsWellFormed) (h₂ : V₂.IsWellFormed) :
    (tensorMDP V₁ V₂).IsWellFormed ∧
    (tensorMDP V₁ V₂).toSubspace = flatTensorCode V₁.toSubspace V₂.toSubspace := by
  rw [MDPInstance.isWellFormed_iff] at h₁ h₂
  have hblen : (tensorMDP V₁ V₂).basis.length = V₁.basis.length * V₂.basis.length := by
    simp only [tensorMDP, List.length_flatMap, List.length_map,
      List.map_const', List.sum_replicate, smul_eq_mul]
  have helen : ∀ w ∈ (tensorMDP V₁ V₂).basis, w.length = V₁.dim * V₂.dim := by
    intro w hw
    simp only [tensorMDP, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := hw
    have hu' := h₁.1 u hu
    have hv' := h₂.1 v hv
    simp only [kronList, List.length_flatMap, List.length_map,
      List.map_const', List.sum_replicate, smul_eq_mul, hu', hv']
  have hget : ∀ (i : Fin V₁.basis.length) (j : Fin V₂.basis.length),
      (tensorMDP V₁ V₂).basisVec
        ⟨(finProdFinEquiv (i, j)).val, by rw [hblen]; exact (finProdFinEquiv (i, j)).isLt⟩ =
      kronVec (V₁.basisVec i) (V₂.basisVec j) := by
    intro i j
    have hidx : (finProdFinEquiv (i, j)).val = i.val * V₂.basis.length + j.val := by
      change j.val + V₂.basis.length * i.val = i.val * V₂.basis.length + j.val
      ring
    have hflat : ∀ (L : List (List F)) (p q : ℕ) (hp : p < L.length) (hq : q < V₂.basis.length),
        (L.flatMap fun u => V₂.basis.map fun v => kronList u v).getD (p * V₂.basis.length + q) [] =
          kronList (L[p]'hp) (V₂.basis[q]'hq) := by
      intro L
      induction L with
      | nil => intro p _ hp; exact absurd hp (Nat.not_lt_zero p)
      | cons u L ih =>
        intro p q hp hq
        rw [List.flatMap_cons]
        have hlen_m : (V₂.basis.map fun v => kronList u v).length = V₂.basis.length := by simp
        cases p with
        | zero =>
          simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
          rw [getD_append_left'' _ _ _ (by omega), getD_of_lt'' _ _ (by omega),
            List.getElem_map]
        | succ p' =>
          have hle : (V₂.basis.map fun v => kronList u v).length ≤
              (p' + 1) * V₂.basis.length + q := by rw [hlen_m, Nat.succ_mul]; omega
          rw [getD_append_right'' _ _ _ hle, hlen_m,
            show (p' + 1) * V₂.basis.length + q - V₂.basis.length = p' * V₂.basis.length + q by
              rw [Nat.succ_mul]; omega, List.getElem_cons_succ]
          exact ih p' q (by simpa using hp) hq
    have hrow : (tensorMDP V₁ V₂).basis[(finProdFinEquiv (i, j)).val]'(by
        rw [hblen]; exact (finProdFinEquiv (i, j)).isLt) =
        kronList (V₁.basis[i.val]) (V₂.basis[j.val]) := by
      have h1 := hflat V₁.basis i.val j.val i.isLt j.isLt
      rw [← getD_of_lt'' (tensorMDP V₁ V₂).basis []
        (by rw [hblen]; exact (finProdFinEquiv (i, j)).isLt), hidx]
      exact h1
    change vecOfList (V₁.dim * V₂.dim) _ = _
    rw [hrow]
    exact vecOfList_kronList (h₁.1 _ (List.getElem_mem i.isLt)) (h₂.1 _ (List.getElem_mem j.isLt))
  let b₁ : Module.Basis (Fin V₁.basis.length) F V₁.toSubspace :=
    (Module.Basis.span h₁.2).map (LinearEquiv.ofEq _ _ V₁.toSubspace_eq.symm)
  let b₂ : Module.Basis (Fin V₂.basis.length) F V₂.toSubspace :=
    (Module.Basis.span h₂.2).map (LinearEquiv.ofEq _ _ V₂.toSubspace_eq.symm)
  let bProd := Coding.tensorProductCodeBasis b₁ b₂
  let eIdx : Fin (tensorMDP V₁ V₂).basis.length ≃ Fin V₁.basis.length × Fin V₂.basis.length :=
    (finCongr hblen).trans finProdFinEquiv.symm
  have hmatch : ∀ k : Fin (tensorMDP V₁ V₂).basis.length,
      (tensorMDP V₁ V₂).basisVec k =
        LinearMap.funLeft F F finProdFinEquiv.symm
          (bProd (eIdx k) : Fin V₁.dim × Fin V₂.dim → F) := by
    intro k
    obtain ⟨⟨i, j⟩, hij⟩ := eIdx.symm.surjective k
    have hk : eIdx k = (i, j) := by rw [← hij]; exact eIdx.apply_symm_apply (i, j)
    rw [hk]
    have hkeq : k = ⟨(finProdFinEquiv (i, j)).val, by
        rw [hblen]; exact (finProdFinEquiv (i, j)).isLt⟩ := by
      rw [← hij]
      apply Fin.ext
      simp [eIdx]
    rw [hkeq, hget i j]
    ext p
    simp only [LinearMap.funLeft_apply, bProd, Coding.coe_tensorProductCodeBasis_apply,
      Coding.pureTensorCodeword_apply, kronVec_apply, b₁, b₂, Module.Basis.map_apply,
      Module.Basis.span_apply]
    rfl
  refine ⟨(MDPInstance.isWellFormed_iff _).2 ⟨helen, ?_⟩, ?_⟩
  · have hlin_prod : LinearIndependent F
        (fun p : Fin V₁.basis.length × Fin V₂.basis.length =>
          LinearMap.funLeft F F finProdFinEquiv.symm (bProd p : Fin V₁.dim × Fin V₂.dim → F)) := by
      have hinj : Function.Injective (LinearMap.funLeft F F (finProdFinEquiv.symm :
          Fin (V₁.dim * V₂.dim) → Fin V₁.dim × Fin V₂.dim)) := fun f g h =>
        funext fun p => by
          have := congrFun h (finProdFinEquiv p)
          simpa using this
      exact (bProd.linearIndependent.map'
        (Coding.tensorProductCode V₁.toSubspace V₂.toSubspace).subtype
        (Submodule.ker_subtype _)).map' _ (LinearMap.ker_eq_bot.2 hinj)
    have hfn : (tensorMDP V₁ V₂).basisVec =
        (fun p => LinearMap.funLeft F F finProdFinEquiv.symm
          (bProd p : Fin V₁.dim × Fin V₂.dim → F)) ∘ eIdx := funext hmatch
    rw [hfn]
    exact hlin_prod.comp eIdx eIdx.injective
  · have hrange : Set.range (tensorMDP V₁ V₂).basisVec =
        (LinearMap.funLeft F F finProdFinEquiv.symm) ''
          Set.range (fun p : Fin V₁.basis.length × Fin V₂.basis.length =>
            (bProd p : Fin V₁.dim × Fin V₂.dim → F)) := by
      ext w
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨_, ⟨eIdx k, rfl⟩, (hmatch k).symm⟩
      · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
        exact ⟨eIdx.symm p, by rw [hmatch, Equiv.apply_symm_apply]⟩
    rw [MDPInstance.toSubspace_eq, hrange]
    change Submodule.span F ((LinearMap.funLeft F F finProdFinEquiv.symm) ''
      Set.range fun p => (bProd p : Fin V₁.dim × Fin V₂.dim → F)) =
      flatTensorCode V₁.toSubspace V₂.toSubspace
    rw [← LinearMap.map_span, flatTensorCode_eq]
    congr 1
    have hspan_prod :
        Submodule.span F (Set.range fun p => (bProd p : Fin V₁.dim × Fin V₂.dim → F)) =
        Coding.tensorProductCode V₁.toSubspace V₂.toSubspace := by
      have h1 : Set.range (fun p => (bProd p : Fin V₁.dim × Fin V₂.dim → F)) =
          (Coding.tensorProductCode V₁.toSubspace V₂.toSubspace).subtype '' Set.range bProd := by
        ext x; simp
      rw [h1, ← LinearMap.map_span, bProd.span_eq, Submodule.map_top, Submodule.range_subtype]
    exact hspan_prod

/-- Exact specification of `tensorPowMDP`: dimension `V.dim ^ t`, well-formedness, and subspace
matching `tensorPowCode V.toSubspace t`. -/
theorem tensorPowMDP_spec {F : Type} [Field F] {V : MDPInstance F} (hV : V.IsWellFormed) :
    ∀ t : ℕ,
      (tensorPowMDP V t).dim = V.dim ^ t ∧
      (tensorPowMDP V t).basis.length = V.basis.length ^ t ∧
      (tensorPowMDP V t).IsWellFormed ∧
      ∀ hdim : (tensorPowMDP V t).dim = V.dim ^ t,
        (tensorPowMDP V t).toSubspace.map (LinearMap.funLeft F F (finCongr hdim).symm) =
          tensorPowCode V.toSubspace t
  | 0 => by
    have hwf : (tensorPowMDP V 0).IsWellFormed := by
      rw [MDPInstance.isWellFormed_iff]
      refine ⟨fun v hv => by simp [tensorPowMDP] at hv; simp [hv, tensorPowMDP], ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congrFun hg ⟨0, by simp [tensorPowMDP]⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      have hlen1 : (tensorPowMDP V 0).basis.length = 1 := rfl
      rw [Finset.sum_eq_single ⟨0, by omega⟩
        (fun k _ hk => absurd (Fin.ext (by omega)) hk)
        (fun h => absurd (Finset.mem_univ _) h)] at h0
      have hval : (tensorPowMDP V 0).basisVec ⟨0, by omega⟩ ⟨0, by simp [tensorPowMDP]⟩ = 1 := rfl
      rw [hval, mul_one] at h0
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rwa [hi]
    refine ⟨rfl, rfl, hwf, fun hdim' => ?_⟩
    rw [tensorPowCode_zero, eq_top_iff]
    intro x _
    refine Submodule.mem_map.2 ⟨fun _ => x ⟨0, by simp⟩, ?_, ?_⟩
    · have h1 : (fun _ : Fin (tensorPowMDP V 0).dim => x ⟨0, by simp⟩) =
          x ⟨0, by simp⟩ • (tensorPowMDP V 0).basisVec ⟨0, by simp [tensorPowMDP]⟩ := by
        ext j
        have hj : j = ⟨0, by simp [tensorPowMDP]⟩ := Fin.ext (by
          have := j.isLt; simp [tensorPowMDP] at this; omega)
        subst hj
        change x ⟨0, by simp⟩ = x ⟨0, by simp⟩ * (1 : F)
        rw [mul_one]
      rw [h1, MDPInstance.toSubspace_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by simp [tensorPowMDP]⟩, rfl⟩)
    · ext j
      have hj : j = ⟨0, by simp⟩ :=
        Fin.ext (Nat.lt_one_iff.1 (by simpa only [pow_zero] using j.isLt))
      subst hj; rfl
  | t + 1 => by
    obtain ⟨hdim_t, hblen_t, hwf_t, hsub_t⟩ := tensorPowMDP_spec hV t
    obtain ⟨hwf_next, hsub_next⟩ := tensorMDP_spec hwf_t hV
    have hdim_next : (tensorPowMDP V (t + 1)).dim = V.dim ^ (t + 1) := by
      change (tensorPowMDP V t).dim * V.dim = V.dim ^ (t + 1)
      rw [hdim_t, pow_succ]
    have hblen_next : (tensorPowMDP V (t + 1)).basis.length = V.basis.length ^ (t + 1) := by
      change ((tensorPowMDP V t).basis.flatMap fun u =>
        V.basis.map fun v => kronList u v).length = _
      simp only [List.length_flatMap, List.length_map,
        List.map_const', List.sum_replicate, smul_eq_mul, hblen_t, pow_succ]
    refine ⟨hdim_next, hblen_next, hwf_next, fun hdim' => ?_⟩
    have hdim_eq : (tensorPowMDP V t).dim * V.dim = V.dim ^ (t + 1) := by rw [hdim_t, pow_succ]
    change (tensorMDP (tensorPowMDP V t) V).toSubspace.map
      (LinearMap.funLeft F F (finCongr hdim_eq).symm) = tensorPowCode V.toSubspace (t + 1)
    rw [hsub_next, tensorPowCode_succ, ← hsub_t hdim_t]
    rw [flatTensorCode_eq, flatTensorCode_eq, ← Submodule.map_comp, ← Submodule.map_comp]
    have htp : Coding.tensorProductCode
        ((tensorPowMDP V t).toSubspace.map (LinearMap.funLeft F F (finCongr hdim_t).symm))
        V.toSubspace =
        (Coding.tensorProductCode (tensorPowMDP V t).toSubspace V.toSubspace).map
          (LinearMap.funLeft F F (Prod.map (finCongr hdim_t).symm id)) := by
      have h := Coding.map_funLeft_prodMap_tensorProductCode
        (tensorPowMDP V t).toSubspace V.toSubspace (finCongr hdim_t).symm id
      have hid : V.toSubspace.map (LinearMap.funLeft F F (id : Fin V.dim → Fin V.dim)) =
          V.toSubspace := by
        ext x; simp
      rw [hid] at h
      exact h.symm
    rw [htp, ← Submodule.map_comp]
    congr 1

/-- Minimum distance preservation for `tensorPowMDP V t`. -/
theorem tensorPowMDP_hammingMinDist {F : Type} [Field F] [DecidableEq F]
    {V : MDPInstance F} (hV : V.IsWellFormed) (t : ℕ) :
    Set.hammingMinDist ((tensorPowMDP V t).toSubspace : Set (Fin (tensorPowMDP V t).dim → F)) =
      (Set.hammingMinDist (V.toSubspace : Set (Fin V.dim → F))) ^ t := by
  obtain ⟨hdim, _, _, hsub⟩ := tensorPowMDP_spec hV t
  have hpow := hammingMinDist_tensorPowCode V.toSubspace t
  rw [← hsub hdim] at hpow
  rw [← hpow]
  have himg : ((tensorPowMDP V t).toSubspace.map (LinearMap.funLeft F F (finCongr hdim).symm) :
      Set (Fin (V.dim ^ t) → F)) =
      (fun w : Fin (tensorPowMDP V t).dim → F => w ∘ (finCongr hdim).symm) ''
        ((tensorPowMDP V t).toSubspace : Set (Fin (tensorPowMDP V t).dim → F)) := by
    ext x
    simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_image]
    rfl
  rw [himg, Set.hammingMinDist_image]
  intro x _ y _ _
  simp only [hammingDist]
  refine Finset.card_bij (fun k _ => (finCongr hdim).symm k) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, hk.2⟩
  · intro _ _ _ _ h; exact (finCongr hdim).symm.injective h
  · intro p hp
    rw [Finset.mem_filter] at hp
    refine ⟨finCongr hdim p, ?_, (finCongr hdim).symm_apply_apply p⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change x ((finCongr hdim).symm (finCongr hdim p)) ≠ y ((finCongr hdim).symm (finCongr hdim p))
    rw [Equiv.symm_apply_apply]
    exact hp.2

/-- If `x ∈ V.toSubspace` is nonzero with `hammingNorm x ≤ k` and `x (Fin.last _) = 1`, then
`tensorPowMDP V t` has a nonzero vector of Hamming weight `≤ k ^ t` with last coordinate `1`. -/
theorem tensorPowMDP_yes_distinguished {F : Type} [Field F] [DecidableEq F]
    {V : MDPInstance F} (hV : V.IsWellFormed) (hpos : 0 < V.dim)
    {x : Fin V.dim → F} (hx : x ∈ V.toSubspace) (hx0 : x ≠ 0) {k : ℕ} (hxk : hammingNorm x ≤ k)
    (hlast : x ⟨V.dim - 1, Nat.sub_lt hpos Nat.one_pos⟩ = 1) (t : ℕ) :
    ∃ (hpos_t : 0 < (tensorPowMDP V t).dim) (y : Fin (tensorPowMDP V t).dim → F),
      y ∈ (tensorPowMDP V t).toSubspace ∧ y ≠ 0 ∧ hammingNorm y ≤ k ^ t ∧
      y ⟨(tensorPowMDP V t).dim - 1, Nat.sub_lt hpos_t Nat.one_pos⟩ = 1 := by
  obtain ⟨hdim, _, _, hsub⟩ := tensorPowMDP_spec hV t
  have hpos_t : 0 < (tensorPowMDP V t).dim := hdim ▸ pow_pos hpos t
  have hmem := kronPowVec_mem_tensorPowCode hx t
  rw [← hsub hdim] at hmem
  obtain ⟨y, hy_mem, hy_eq⟩ := Submodule.mem_map.1 hmem
  have hy_at : ∀ i : Fin (V.dim ^ t), y ((finCongr hdim).symm i) = kronPowVec x t i := fun i =>
    congrFun hy_eq i
  have hnorm_y : hammingNorm y = (hammingNorm x) ^ t := by
    rw [← hammingNorm_kronPowVec x t]
    simp only [hammingNorm]
    refine Finset.card_bij (fun j _ => finCongr hdim j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have := hy_at (finCongr hdim j)
      rw [(finCongr hdim).symm_apply_apply] at this
      exact this ▸ hj.2
    · intro _ _ _ _ h; exact (finCongr hdim).injective h
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨(finCongr hdim).symm i, ?_, (finCongr hdim).apply_symm_apply i⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hy_at i ▸ hi.2⟩
  have hy0 : y ≠ 0 := by
    have : 0 < hammingNorm y := by
      rw [hnorm_y]
      exact pow_pos (hammingNorm_pos_iff.2 hx0) t
    exact hammingNorm_pos_iff.1 this
  have hylast : y ⟨(tensorPowMDP V t).dim - 1, Nat.sub_lt hpos_t Nat.one_pos⟩ = 1 := by
    have hidx : (⟨(tensorPowMDP V t).dim - 1, Nat.sub_lt hpos_t Nat.one_pos⟩ :
        Fin (tensorPowMDP V t).dim) =
        (finCongr hdim).symm ⟨V.dim ^ t - 1, Nat.sub_lt (pow_pos hpos t) Nat.one_pos⟩ := by
      apply Fin.ext; simp [hdim]
    rw [hidx, hy_at, kronPowVec_last hpos x t, hlast, one_pow]
  exact ⟨hpos_t, y, hy_mem, hy0, hnorm_y ▸ Nat.pow_le_pow_left hxk t, hylast⟩

/-- `tensorPowMDPBudget V t budget = tensorPowMDP V t` whenever `budget` dominates both
`V.dim ^ t` and `V.basis.length ^ t` (for `V.dim ≥ 1` and `V.basis.length ≥ 1`). -/
theorem tensorPowMDPBudget_eq_tensorPowMDP {F : Type} [Field F] {V : MDPInstance F}
    (hV : V.IsWellFormed) (hdim1 : 1 ≤ V.dim) (hb1 : 1 ≤ V.basis.length)
    {t budget : ℕ} (hb_dim : V.dim ^ t ≤ budget) (hb_len : V.basis.length ^ t ≤ budget) :
    tensorPowMDPBudget V t budget = tensorPowMDP V t := by
  have hall_len : (V.basis.all fun w => decide (w.length ≤ V.dim)) = true :=
    List.all_eq_true.2 fun w hw =>
      decide_eq_true (((MDPInstance.isWellFormed_iff V).1 hV).1 w hw).le
  have haux : ∀ s : ℕ, s ≤ t →
      (List.range s).foldl
        (fun acc _ =>
          if acc.dim * V.dim ≤ budget ∧ acc.basis.length * V.basis.length ≤ budget ∧
              V.basis.all fun w => decide (w.length ≤ V.dim) then
            tensorMDP acc V
          else acc)
        ⟨1, [[1]]⟩ = tensorPowMDP V s := by
    intro s hs
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_succ_le hs)]
      obtain ⟨hds, hbs, _, _⟩ := tensorPowMDP_spec hV s
      have h1 : (tensorPowMDP V s).dim * V.dim ≤ budget := by
        rw [hds, ← pow_succ]
        exact (Nat.pow_le_pow_right hdim1 hs).trans hb_dim
      have h2 : (tensorPowMDP V s).basis.length * V.basis.length ≤ budget := by
        rw [hbs, ← pow_succ]
        exact (Nat.pow_le_pow_right hb1 hs).trans hb_len
      simp [h1, h2, hall_len, tensorPowMDP]
  exact haux t le_rfl

/-- `tensorMDP` is computable in polynomial time. -/
theorem computableInPolyTime_tensorMDP (F : Type) [Field F] [Finite F] :
    ComputableInPolyTime (fun p : MDPInstance F × MDPInstance F => tensorMDP p.1 p.2)
      (encPair (encMDPInstance F) (encMDPInstance F)) (encMDPInstance F) := by
  have hmul : ComputableInPolyTime (fun p : F × F => p.1 * p.2)
      (encPair (encFinite F) (encFinite F)) (encFinite F) := of_finite _
  have hkron : ComputableInPolyTime (fun p : List F × List F => kronList p.1 p.2)
      (encPair (encList (encFinite F)) (encList (encFinite F))) (encList (encFinite F)) := by
    unfold kronList
    refine flatMapWithInput (fst _ _) ?_
    refine mapWithInput ((snd _ _).comp (fst _ _)) ?_
    exact hmul.comp (((snd _ _).comp (fst _ _)).prod (snd _ _))
  unfold tensorMDP
  refine computableInPolyTime_mdpInstance_mk
    (unary_mul.comp ((computableInPolyTime_mdpInstance_dim.comp (fst _ _)).prod
      (computableInPolyTime_mdpInstance_dim.comp (snd _ _)))) ?_
  refine flatMapWithInput (computableInPolyTime_mdpInstance_basis.comp (fst _ _)) ?_
  refine mapWithInput ((computableInPolyTime_mdpInstance_basis.comp (snd _ _)).comp (fst _ _)) ?_
  exact hkron.comp (((snd _ _).comp (fst _ _)).prod (snd _ _))

/-- For any fixed constant `t : ℕ`, `V ↦ tensorPowMDP V t` is computable in polynomial time. -/
theorem computableInPolyTime_tensorPowMDP (F : Type) [Field F] [Finite F] (t : ℕ) :
    ComputableInPolyTime (fun V : MDPInstance F => tensorPowMDP V t)
      (encMDPInstance F) (encMDPInstance F) := by
  induction t with
  | zero => exact const (⟨1, [[1]]⟩ : MDPInstance F)
  | succ t ih => exact (computableInPolyTime_tensorMDP F).comp (ih.prod id')

/-- With a unary budget `budget`, `((V, t), budget) ↦ tensorPowMDPBudget V t budget` is
computable in polynomial time. -/
theorem computableInPolyTime_tensorPowMDPBudget (F : Type) [Field F] [Finite F] :
    ComputableInPolyTime
      (fun p : (MDPInstance F × ℕ) × ℕ => tensorPowMDPBudget p.1.1 p.1.2 p.2)
      (encPair (encPair (encMDPInstance F) encUnary) encUnary) (encMDPInstance F) := by
  have hten := computableInPolyTime_tensorMDP F
  let encP := encPair (encMDPInstance F) encUnary
  let encQ := encPair (encPair encP (encMDPInstance F)) encUnary
  have hstep : ComputableInPolyTime
      (fun q : ((MDPInstance F × ℕ) × MDPInstance F) × ℕ =>
        if q.1.2.dim * q.1.1.1.dim ≤ q.1.1.2 ∧
           q.1.2.basis.length * q.1.1.1.basis.length ≤ q.1.1.2 ∧
           q.1.1.1.basis.all fun w => decide (w.length ≤ q.1.1.1.dim) then
          tensorMDP q.1.2 q.1.1.1
        else q.1.2)
      encQ (encMDPInstance F) := by
    have hc1 : ComputableInPolyTime
        (fun q : ((MDPInstance F × ℕ) × MDPInstance F) × ℕ =>
          decide (q.1.2.dim * q.1.1.1.dim ≤ q.1.1.2))
        encQ encBool :=
      unary_le.comp ((unary_mul.comp
        ((computableInPolyTime_mdpInstance_dim.comp (fst _ _).snd').prod
          (computableInPolyTime_mdpInstance_dim.comp (fst _ _).fst'.fst'))).prod
        (fst _ _).fst'.snd')
    have hc2 : ComputableInPolyTime
        (fun q : ((MDPInstance F × ℕ) × MDPInstance F) × ℕ =>
          decide (q.1.2.basis.length * q.1.1.1.basis.length ≤ q.1.1.2))
        encQ encBool :=
      unary_le.comp ((unary_mul.comp
        (((length (enc := encList (encFinite F))).comp
            (computableInPolyTime_mdpInstance_basis.comp (fst _ _).snd')).prod
          ((length (enc := encList (encFinite F))).comp
            (computableInPolyTime_mdpInstance_basis.comp (fst _ _).fst'.fst')))).prod
        (fst _ _).fst'.snd')
    have hc3 : ComputableInPolyTime
        (fun q : ((MDPInstance F × ℕ) × MDPInstance F) × ℕ =>
          q.1.1.1.basis.all fun w => decide (w.length ≤ q.1.1.1.dim))
        encQ encBool :=
      allWithInput (computableInPolyTime_mdpInstance_basis.comp (fst _ _).fst'.fst')
        (unary_le.comp (((length (enc := encFinite F)).comp (snd _ _)).prod
          ((computableInPolyTime_mdpInstance_dim.comp (fst _ _).fst'.fst').comp (fst _ _))))
    have hcond := bool_and.comp (hc1.prod (bool_and.comp (hc2.prod hc3)))
    have hq1 : ComputableInPolyTime
        (fun q : ((MDPInstance F × ℕ) × MDPInstance F) × ℕ => q.1)
        encQ (encPair encP (encMDPInstance F)) := fst (encPair encP (encMDPInstance F)) encUnary
    have hq_acc : ComputableInPolyTime
        (fun q : ((MDPInstance F × ℕ) × MDPInstance F) × ℕ => q.1.2)
        encQ (encMDPInstance F) := (snd encP (encMDPInstance F)).comp hq1
    have hq_V : ComputableInPolyTime
        (fun q : ((MDPInstance F × ℕ) × MDPInstance F) × ℕ => q.1.1.1)
        encQ (encMDPInstance F) :=
      (fst (encMDPInstance F) encUnary).comp ((fst encP (encMDPInstance F)).comp hq1)
    have hten' : ComputableInPolyTime
        (fun q : ((MDPInstance F × ℕ) × MDPInstance F) × ℕ => tensorMDP q.1.2 q.1.1.1)
        encQ (encMDPInstance F) :=
      (hten.comp (hq_acc.prod hq_V)).of_enc_eq fun _ => rfl
    refine (hcond.ite hten' hq_acc).of_enc_eq fun q => ?_
    simp [Bool.and_eq_true]
  let encIn := encPair (encPair (encMDPInstance F) encUnary) encUnary
  let CF := 2 * Nat.card F + 2
  unfold tensorPowMDPBudget
  have h := (foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (encB := encMDPInstance F)
    (par := fun p : (MDPInstance F × ℕ) × ℕ => (p.1.1, p.2))
    (list := fun p => List.range p.1.2)
    (step := fun pb acc _ =>
      if acc.dim * pb.1.dim ≤ pb.2 ∧ acc.basis.length * pb.1.basis.length ≤ pb.2 ∧
          pb.1.basis.all fun w => decide (w.length ≤ pb.1.dim) then
        tensorMDP acc pb.1
      else acc)
    (((fst (encMDPInstance F) encUnary).comp (fst encP encUnary)).prod (snd encP encUnary))
    (range.comp ((snd (encMDPInstance F) encUnary).comp (fst encP encUnary)))
    (const (⟨1, [[1]]⟩ : MDPInstance F))
    hstep
    (fun p _ acc =>
      acc.dim ≤ p.2 + 1 ∧ acc.basis.length ≤ p.2 + 1 ∧ ∀ v ∈ acc.basis, v.length ≤ acc.dim)
    (fun p => by simp)
    (fun p _ acc _ _ hinv => by
      split_ifs with hcond
      · rcases hcond with ⟨hd_le, hb_le, hall⟩
        dsimp only at hd_le hb_le hall
        have hall' : ∀ w ∈ p.1.1.basis, w.length ≤ p.1.1.dim := fun w hw =>
          of_decide_eq_true (List.all_eq_true.1 hall w hw)
        refine ⟨by simp [tensorMDP]; omega, ?_, ?_⟩
        · simp only [tensorMDP, List.length_flatMap,
            List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
          omega
        · intro v hv
          simp only [tensorMDP, List.mem_flatMap, List.mem_map] at hv
          obtain ⟨u, hu, w, hw, rfl⟩ := hv
          have hkl : (kronList u w).length = u.length * w.length := by
            simp only [kronList, List.length_flatMap,
              List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
          rw [hkl]
          exact Nat.mul_le_mul (hinv.2.2 u hu) (hall' w hw)
      · exact hinv)
    (size := fun p => 2 * (p.2 + 1) + 1 + (p.2 + 1) * (2 * ((p.2 + 1) * CF) + 2))
    (by
      refine PolyBounded.of_forall_le (4 * CF + 8) 2 fun p => ?_
      have h2 : p.2 ≤ (encPair encP encUnary p).length := by
        have h := length_le_encPair_right encP encUnary p
        rw [encUnary_apply, List.length_replicate] at h
        exact h
      set L := (encPair encP encUnary p).length
      have hsq : (p.2 + 1) * (p.2 + 1) ≤ (L + 1) * (L + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hCF_sq : (p.2 + 1) * (p.2 + 1) * CF ≤ (L + 1) * (L + 1) * CF :=
        Nat.mul_le_mul_right CF hsq
      have hlin : p.2 + 1 ≤ (L + 1) * (L + 1) :=
        le_trans (by omega) (Nat.le_mul_self (L + 1))
      nlinarith)
    (fun p _ acc _ hinv => by
      rw [encMDPInstance_apply, length_encPair, encUnary_apply, List.length_replicate]
      dsimp only
      have hb : (encList (encList (encFinite F)) acc.basis).length ≤
          (p.2 + 1) * (2 * ((p.2 + 1) * CF) + 2) := by
        have h := length_encList_le (encList (encFinite F)) acc.basis (b := (p.2 + 1) * CF)
          fun v hv => (length_encList_F_le'' v).trans
            (Nat.mul_le_mul_right CF ((hinv.2.2 v hv).trans hinv.1))
        exact h.trans (Nat.mul_le_mul hinv.2.1 (by omega))
      omega)).1
  exact h

/-! ### Polynomial-time reduction from distinguished-coordinate MDP to NCP (`main.tex:387-395`) -/

/-- The Karp reduction from distinguished-coordinate MDP (`dist:mdp`) to NCP (`main.tex:387-395`):
maps a subspace `V ⊆ F ^ N` to the affine subspace `V' = {x ∈ V : xₙ = 1}` when nonempty, and to
the canonical singleton `{1} ⊆ F ^ N` when every `x ∈ V` has `xₙ = 0`. -/
def distMdpToNcp {F : Type} [Field F] [DecidableEq F] (inst : GapMDPInstance F) :
    GapNCPInstance F :=
  let N := inst.mdp.dim
  let lastIdx := N - 1
  match inst.mdp.basis.zipIdx.find? fun p => decide (p.1.getD lastIdx 0 ≠ 0) with
  | none =>
    ⟨⟨N, List.replicate N 1, []⟩, inst.threshold⟩
  | some (v, idx) =>
    let c := v.getD lastIdx 0
    let b := (List.range N).map fun k => c⁻¹ * v.getD k 0
    let W := (inst.mdp.basis.zipIdx.filter fun p => decide (p.2 ≠ idx)).map fun p =>
      let u := p.1
      let uLast := u.getD lastIdx 0
      (List.range N).map fun k => u.getD k 0 - uLast * b.getD k 0
    ⟨⟨N, b, W⟩, inst.threshold⟩

/-- `distMdpToNcp` preserves ambient dimension and threshold. -/
theorem distMdpToNcp_dim_threshold {F : Type} [Field F] [DecidableEq F] (inst : GapMDPInstance F) :
    (distMdpToNcp inst).ncp.dim = inst.mdp.dim ∧
      (distMdpToNcp inst).threshold = inst.threshold := by
  unfold distMdpToNcp
  dsimp only
  cases inst.mdp.basis.zipIdx.find? fun p => decide (p.1.getD (inst.mdp.dim - 1) 0 ≠ 0) with
  | none => exact ⟨rfl, rfl⟩
  | some p => cases p; exact ⟨rfl, rfl⟩

/-- Detailed subspace characterization of `distMdpToNcp`: when `V` has some vector with nonzero
last coordinate, `(distMdpToNcp inst).ncp` is well-formed, its linear direction is
`{w ∈ V | w_last = 0}`, and its affine subspace is `{y ∈ V | y_last = 1}`; otherwise it is the
well-formed singleton `{1} ⊆ F ^ N`. -/
theorem distMdpToNcp_branch {F : Type} [Field F] [DecidableEq F]
    (inst : GapMDPInstance F) (hN : 0 < inst.mdp.dim) (hwf : inst.mdp.IsWellFormed) :
    match inst.mdp.basis.zipIdx.find? fun p => decide (p.1.getD (inst.mdp.dim - 1) 0 ≠ 0) with
    | none =>
      (∀ x ∈ inst.mdp.toSubspace, x ⟨inst.mdp.dim - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0) ∧
      (distMdpToNcp inst).ncp.IsWellFormed ∧
      ∀ y ∈ (distMdpToNcp inst).ncp.toAffineSubspace, hammingNorm y = inst.mdp.dim
    | some _ =>
      (distMdpToNcp inst).ncp.IsWellFormed ∧
      (∀ w : Fin inst.mdp.dim → F,
        w ∘ finCongr (distMdpToNcp_dim_threshold inst).1 ∈ (distMdpToNcp inst).ncp.toDirection ↔
          w ∈ inst.mdp.toSubspace ∧ w ⟨inst.mdp.dim - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0) ∧
      (∀ y : Fin inst.mdp.dim → F,
        y ∘ finCongr (distMdpToNcp_dim_threshold inst).1 ∈
            (distMdpToNcp inst).ncp.toAffineSubspace ↔
          y ∈ inst.mdp.toSubspace ∧ y ⟨inst.mdp.dim - 1, Nat.sub_lt hN Nat.one_pos⟩ = 1) := by
  rw [MDPInstance.isWellFormed_iff] at hwf
  set N := inst.mdp.dim
  set last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  cases hfind : inst.mdp.basis.zipIdx.find? fun p => decide (p.1.getD (N - 1) 0 ≠ 0) with
  | none =>
    have hzero_basis : ∀ i : Fin inst.mdp.basis.length, inst.mdp.basisVec i last = 0 := by
      intro i
      have hmem : (inst.mdp.basis[i.val], i.val) ∈ inst.mdp.basis.zipIdx := by
        have hlt : i.val < inst.mdp.basis.zipIdx.length := by simp
        simpa [List.getElem_zipIdx] using List.getElem_mem hlt
      have hfalse := List.find?_eq_none.1 hfind _ hmem
      simpa [MDPInstance.basisVec_apply, last] using hfalse
    have hzero_sub : ∀ x ∈ inst.mdp.toSubspace, x last = 0 := by
      intro x hx
      have hle : inst.mdp.toSubspace ≤ LinearMap.ker (LinearMap.proj last) := by
        rw [MDPInstance.toSubspace_eq, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hzero_basis i
      exact hle hx
    have hncp : (distMdpToNcp inst).ncp = ⟨N, List.replicate N 1, []⟩ := by
      have hf : inst.mdp.basis.zipIdx.find?
          (fun p => decide (p.1.getD (inst.mdp.dim - 1) 0 ≠ 0)) = none := hfind
      unfold distMdpToNcp
      dsimp only
      rw [hf]
    have hwf_ncp : (distMdpToNcp inst).ncp.IsWellFormed := by
      rw [NCPInstance.isWellFormed_iff, hncp]
      refine ⟨by simp, fun _ hv => by simp at hv, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro _ _ i; exact Fin.elim0 i
    have hnorm_eq : ∀ {A B : NCPInstance F} (h : A = B) (y : Fin A.dim → F),
        y ∈ A.toAffineSubspace → (∀ z ∈ B.toAffineSubspace, hammingNorm z = B.dim) →
        hammingNorm y = B.dim := by
      rintro A _ rfl y hy hB; exact hB y hy
    refine ⟨hzero_sub, hwf_ncp, fun y hy => hnorm_eq hncp y hy fun z hz => ?_⟩
    rw [NCPInstance.mem_toAffineSubspace_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hw0 : w = 0 := by
      have hbot : (NCPInstance.mk (F := F) N (List.replicate N 1) []).toDirection = ⊥ := by
        rw [NCPInstance.toDirection_eq]
        simp
      rwa [hbot, Submodule.mem_bot] at hw
    subst hw0
    rw [add_zero]
    have hshift : (NCPInstance.mk (F := F) N (List.replicate N 1) []).shiftVec = fun _ => 1 := by
      ext i
      simp only [NCPInstance.shiftVec_apply]
      rw [getD_of_lt'' _ _ (by simp), List.getElem_replicate]
    rw [hshift, hammingNorm]
    simp only [ne_eq, one_ne_zero, not_false_eq_true, Finset.filter_true, Finset.card_univ,
      Fintype.card_fin]
  | some p =>
    obtain ⟨v, idx⟩ := p
    have hmem := List.mem_of_find?_eq_some hfind
    have hc_ne : v.getD (N - 1) 0 ≠ 0 := by simpa using List.find?_some hfind
    obtain ⟨j, hj, hzip⟩ := List.getElem_of_mem hmem
    have hj_lt : j < inst.mdp.basis.length := by simpa using hj
    simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hzip
    have hidx_eq : idx = j := hzip.2.symm
    have hv_eq : v = inst.mdp.basis[j]'hj_lt := hzip.1.symm
    set c := v.getD (N - 1) 0
    set b := (List.range N).map fun k => c⁻¹ * v.getD k 0
    set W := (inst.mdp.basis.zipIdx.filter fun p => decide (p.2 ≠ idx)).map fun p =>
      (List.range N).map fun k => p.1.getD k 0 - p.1.getD (N - 1) 0 * b.getD k 0
    have hncp : (distMdpToNcp inst).ncp = ⟨N, b, W⟩ := by
      have hf : inst.mdp.basis.zipIdx.find?
          (fun p => decide (p.1.getD (inst.mdp.dim - 1) 0 ≠ 0)) = some (v, idx) := hfind
      unfold distMdpToNcp
      dsimp only
      rw [hf]
    have hb_len : b.length = N := by simp [b]
    have hb_vec : vecOfList N b = c⁻¹ • inst.mdp.basisVec ⟨j, hj_lt⟩ := by
      ext k
      simp only [vecOfList_apply, b, MDPInstance.basisVec_apply, Pi.smul_apply, smul_eq_mul, hv_eq]
      rw [getD_of_lt'' _ _ (by simp), List.getElem_map, List.getElem_range]
    have hb_mem : vecOfList N b ∈ inst.mdp.toSubspace := by
      rw [hb_vec, MDPInstance.toSubspace_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj_lt⟩, rfl⟩)
    have hb_last : vecOfList N b last = 1 := by
      rw [hb_vec, Pi.smul_apply, smul_eq_mul, MDPInstance.basisVec_apply, ← hv_eq]
      exact inv_mul_cancel₀ hc_ne
    have hW_len : ∀ w ∈ W, w.length = N := by
      intro w hw
      simp only [W, List.mem_map] at hw
      obtain ⟨_, _, rfl⟩ := hw
      simp
    have hW_get : ∀ w_idx : Fin W.length,
        ∃ i : Fin inst.mdp.basis.length, i.val ≠ j ∧
          vecOfList N W[w_idx.val] =
            inst.mdp.basisVec i - (inst.mdp.basisVec i last) • vecOfList N b := by
      intro w_idx
      have hmem_filt : (inst.mdp.basis.zipIdx.filter fun p => decide (p.2 ≠ idx))[w_idx.val]'(by
          simpa [W] using w_idx.isLt) ∈
          inst.mdp.basis.zipIdx.filter fun p => decide (p.2 ≠ idx) := List.getElem_mem _
      obtain ⟨hm1, hm2⟩ := List.mem_filter.1 hmem_filt
      obtain ⟨i, hi, hzi⟩ := List.getElem_of_mem hm1
      have hi_lt : i < inst.mdp.basis.length := by simpa using hi
      simp only [List.getElem_zipIdx, Nat.zero_add] at hzi
      have hine : i ≠ j := by
        have : ((inst.mdp.basis.zipIdx.filter fun p => decide (p.2 ≠ idx))[w_idx.val]'(by
            simpa [W] using w_idx.isLt)).2 ≠ idx := by simpa using hm2
        rw [← hzi] at this
        omega
      refine ⟨⟨i, hi_lt⟩, hine, ?_⟩
      ext k
      simp only [W, vecOfList_apply, List.getElem_map, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        MDPInstance.basisVec_apply, last]
      rw [getD_of_lt'' _ _ (by simp), List.getElem_map, List.getElem_range, ← hzi]
    have hW_nodup : (inst.mdp.basis.zipIdx.filter fun p => decide (p.2 ≠ idx)).Nodup := by
      refine List.Nodup.filter _ ?_
      rw [List.nodup_iff_injective_getElem]
      intro a b h
      have h2 := congrArg Prod.snd h
      simp only [List.getElem_zipIdx, Nat.zero_add] at h2
      exact Fin.ext h2
    have hW_li : LinearIndependent F (fun k : Fin W.length => vecOfList N W[k.val]) := by
      choose f hf_ne hf_eq using hW_get
      have hf_inj : Function.Injective f := by
        intro a₁ a₂ hab
        have hpair : ∀ x : Fin W.length,
            (inst.mdp.basis.zipIdx.filter fun p => decide (p.2 ≠ idx))[x.val]'(by
              simpa [W] using x.isLt) = (inst.mdp.basis[(f x).val], (f x).val) := by
          intro x
          have hW_x : vecOfList N W[x.val] =
              inst.mdp.basisVec (f x) - (inst.mdp.basisVec (f x) last) • vecOfList N b := hf_eq x
          have hm := List.mem_of_mem_filter (List.getElem_mem (show x.val <
            (inst.mdp.basis.zipIdx.filter fun p => decide (p.2 ≠ idx)).length by
            simpa [W] using x.isLt))
          obtain ⟨i', hi', hzi'⟩ := List.getElem_of_mem hm
          have hi'_lt : i' < inst.mdp.basis.length := by simpa using hi'
          simp only [List.getElem_zipIdx, Nat.zero_add] at hzi'
          have hvec_i' : vecOfList N W[x.val] =
              inst.mdp.basisVec ⟨i', hi'_lt⟩ -
                (inst.mdp.basisVec ⟨i', hi'_lt⟩ last) • vecOfList N b := by
            ext k
            simp only [W, vecOfList_apply, List.getElem_map, Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul, MDPInstance.basisVec_apply, last]
            rw [getD_of_lt'' _ _ (by simp), List.getElem_map, List.getElem_range, ← hzi']
          have heq_f : f x = ⟨i', hi'_lt⟩ := by
            by_contra hne
            have hdiff : inst.mdp.basisVec (f x) - inst.mdp.basisVec ⟨i', hi'_lt⟩ -
                ((inst.mdp.basisVec (f x) last - inst.mdp.basisVec ⟨i', hi'_lt⟩ last) * c⁻¹) •
                  inst.mdp.basisVec ⟨j, hj_lt⟩ = 0 := by
              have := hW_x.symm.trans hvec_i'
              rw [hb_vec, smul_smul, smul_smul] at this
              have hsub0 : (inst.mdp.basisVec (f x) -
                  (inst.mdp.basisVec (f x) last * c⁻¹) • inst.mdp.basisVec ⟨j, hj_lt⟩) -
                  (inst.mdp.basisVec ⟨i', hi'_lt⟩ -
                  (inst.mdp.basisVec ⟨i', hi'_lt⟩ last * c⁻¹) • inst.mdp.basisVec ⟨j, hj_lt⟩) = 0 :=
                sub_eq_zero.2 this
              rw [← hsub0]
              ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
            let g : Fin inst.mdp.basis.length → F := fun r =>
              (if r = f x then 1 else 0) + (if r = ⟨i', hi'_lt⟩ then -1 else 0) +
              (if r = ⟨j, hj_lt⟩ then
                -((inst.mdp.basisVec (f x) last - inst.mdp.basisVec ⟨i', hi'_lt⟩ last) * c⁻¹)
              else 0)
            have hsum0 : ∑ r : Fin inst.mdp.basis.length, g r • inst.mdp.basisVec r = 0 := by
              simp only [g, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_smul, neg_smul]
              rw [← hdiff]
              abel
            have hg_fx := (Fintype.linearIndependent_iff.1 hwf.2) g hsum0 (f x)
            have hfx_j : f x ≠ ⟨j, hj_lt⟩ := fun h => hf_ne x (congrArg Fin.val h)
            simp [g, hne, hfx_j] at hg_fx
          simp only [heq_f]
          exact hzi'.symm
        have h1 := hpair a₁
        have h2 := hpair a₂
        simp only [hab] at h1
        exact Fin.ext ((List.Nodup.getElem_inj_iff hW_nodup).1 (h1.trans h2.symm))
      rw [Fintype.linearIndependent_iff]
      intro g hg k₀
      have hcomb : ∑ k : Fin W.length, g k • inst.mdp.basisVec (f k) -
          (∑ k : Fin W.length, g k * (inst.mdp.basisVec (f k) last * c⁻¹)) •
            inst.mdp.basisVec ⟨j, hj_lt⟩ = 0 := by
        simpa only [hf_eq, hb_vec, smul_sub, Finset.sum_sub_distrib, smul_smul,
          ← Finset.sum_smul] using hg
      let coeff : Fin inst.mdp.basis.length → F := fun r =>
        (∑ k ∈ Finset.univ.filter fun k => f k = r, g k) +
        (if r = ⟨j, hj_lt⟩ then
          -(∑ k : Fin W.length, g k * (inst.mdp.basisVec (f k) last * c⁻¹))
        else 0)
      have hsum_eq : ∑ r : Fin inst.mdp.basis.length, coeff r • inst.mdp.basisVec r = 0 := by
        have hsum1 : ∑ r : Fin inst.mdp.basis.length,
            (∑ k ∈ Finset.univ.filter fun k => f k = r, g k) • inst.mdp.basisVec r =
            ∑ k : Fin W.length, g k • inst.mdp.basisVec (f k) := by
          simp only [Finset.sum_smul]
          calc ∑ r : Fin inst.mdp.basis.length,
                ∑ k ∈ Finset.univ.filter fun k => f k = r, g k • inst.mdp.basisVec r
              = ∑ r : Fin inst.mdp.basis.length,
                ∑ k ∈ Finset.univ.filter fun k => f k = r, g k • inst.mdp.basisVec (f k) := by
                  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k hk => ?_
                  rw [(Finset.mem_filter.1 hk).2]
            _ = ∑ k : Fin W.length, g k • inst.mdp.basisVec (f k) :=
                  Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
        simp only [coeff, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_smul]
        rw [hsum1, ← sub_eq_add_neg]
        exact hcomb
      have hc := (Fintype.linearIndependent_iff.1 hwf.2) coeff hsum_eq (f k₀)
      have hne_j : f k₀ ≠ ⟨j, hj_lt⟩ := fun h => hf_ne k₀ (congrArg Fin.val h)
      simp only [coeff, hne_j, ↓reduceIte, add_zero] at hc
      have hfilt_eq : (Finset.univ.filter fun k : Fin W.length => f k = f k₀) = {k₀} := by
        ext k; simp [hf_inj.eq_iff]
      rw [hfilt_eq, Finset.sum_singleton] at hc
      exact hc
    have hwf_ncp : (distMdpToNcp inst).ncp.IsWellFormed := by
      rw [NCPInstance.isWellFormed_iff, hncp]
      exact ⟨hb_len, hW_len, hW_li⟩
    -- Prove direction and affine characterizations on the concrete `⟨N, b, W⟩` instance
    have hW_sub : (NCPInstance.mk N b W).toDirection =
        { carrier := {w : Fin N → F | w ∈ inst.mdp.toSubspace ∧ w last = 0}
          add_mem' := fun h1 h2 => ⟨inst.mdp.toSubspace.add_mem h1.1 h2.1, by simp [h1.2, h2.2]⟩
          zero_mem' := ⟨inst.mdp.toSubspace.zero_mem, rfl⟩
          smul_mem' := fun a _ h => ⟨inst.mdp.toSubspace.smul_mem a h.1, by simp [h.2]⟩ } := by
      apply le_antisymm
      · rw [NCPInstance.toDirection_eq, Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        obtain ⟨i, _, hi_eq⟩ := hW_get k
        change vecOfList N W[k.val] ∈ _
        rw [hi_eq]
        refine ⟨inst.mdp.toSubspace.sub_mem
          (by rw [MDPInstance.toSubspace_eq]; exact Submodule.subset_span ⟨i, rfl⟩)
          (inst.mdp.toSubspace.smul_mem _ hb_mem), ?_⟩
        simp [hb_last]
      · intro w ⟨hw_sub, hw_last⟩
        rw [MDPInstance.toSubspace_eq] at hw_sub
        obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hw_sub
        have hw_eq : w = ∑ i ∈ (Finset.univ.erase ⟨j, hj_lt⟩),
            a i • (inst.mdp.basisVec i - (inst.mdp.basisVec i last) • vecOfList N b) := by
          have hlast_sum : ∑ i : Fin inst.mdp.basis.length, a i * inst.mdp.basisVec i last = 0 := by
            have := congrFun ha last
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hw_last] using this
          have h1 : w = ∑ i : Fin inst.mdp.basis.length,
              a i • (inst.mdp.basisVec i - (inst.mdp.basisVec i last) • vecOfList N b) := by
            simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul,
              hlast_sum, zero_smul, sub_zero, ha]
          rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨j, hj_lt⟩)]
          have hj0 : inst.mdp.basisVec ⟨j, hj_lt⟩ -
              (inst.mdp.basisVec ⟨j, hj_lt⟩ last) • vecOfList N b = 0 := by
            rw [hb_vec, smul_smul]
            have hcl : inst.mdp.basisVec ⟨j, hj_lt⟩ last * c⁻¹ = 1 := by
              change (inst.mdp.basis[j]'hj_lt).getD (N - 1) 0 * c⁻¹ = 1
              rw [← hv_eq]
              exact mul_inv_cancel₀ hc_ne
            rw [hcl, one_smul, sub_self]
          rw [hj0, smul_zero, zero_add]
        rw [hw_eq, NCPInstance.toDirection_eq]
        refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ (a i) ?_
        have hine : i.val ≠ idx := by
          have := Finset.ne_of_mem_erase hi
          intro heq; exact this (Fin.ext (heq.trans hidx_eq))
        have hmem_W : ((List.range N).map fun k =>
            inst.mdp.basis[i.val].getD k 0 -
              inst.mdp.basis[i.val].getD (N - 1) 0 * b.getD k 0) ∈ W := by
          simp only [W, List.mem_map, List.mem_filter]
          refine ⟨(inst.mdp.basis[i.val], i.val), ⟨?_, by simp [hine]⟩, rfl⟩
          have hlt : i.val < inst.mdp.basis.zipIdx.length := by simp
          simpa [List.getElem_zipIdx] using List.getElem_mem hlt
        obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem hmem_W
        have hvec_r : inst.mdp.basisVec i - (inst.mdp.basisVec i last) • vecOfList N b =
            (NCPInstance.mk N b W).basisVec ⟨r, hr⟩ := by
          ext k
          simp only [NCPInstance.basisVec_apply, vecOfList_apply, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, MDPInstance.basisVec_apply, last]
          conv_rhs =>
            rw [hr_eq, getD_of_lt'' _ _ (by rw [List.length_map, List.length_range]; exact k.isLt),
              List.getElem_map, List.getElem_range]
        rw [hvec_r]
        exact Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩
    have haff : ∀ y : Fin N → F,
        y ∈ (NCPInstance.mk N b W).toAffineSubspace ↔ y ∈ inst.mdp.toSubspace ∧ y last = 1 := by
      intro y
      rw [NCPInstance.mem_toAffineSubspace_iff, hW_sub]
      constructor
      · rintro ⟨w, ⟨hw_sub, hw_last⟩, rfl⟩
        exact ⟨inst.mdp.toSubspace.add_mem hb_mem hw_sub, by
          change vecOfList N b last + w last = 1; simp [hb_last, hw_last]⟩
      · rintro ⟨hy_sub, hy_last⟩
        refine ⟨y - vecOfList N b,
          ⟨inst.mdp.toSubspace.sub_mem hy_sub hb_mem, by simp [hy_last, hb_last]⟩, by
          change y = vecOfList N b + (y - vecOfList N b); abel⟩
    have htr : ∀ {A B : NCPInstance F} (h : A = B),
        (∀ w : Fin B.dim → F, w ∘ finCongr (congrArg NCPInstance.dim h) ∈ A.toDirection ↔
          w ∈ B.toDirection) ∧
        (∀ y : Fin B.dim → F, y ∘ finCongr (congrArg NCPInstance.dim h) ∈ A.toAffineSubspace ↔
          y ∈ B.toAffineSubspace) := by
      rintro A _ rfl; exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    refine ⟨hwf_ncp, fun w => ?_, fun y => ?_⟩
    · rw [(htr hncp).1 w, hW_sub]
      rfl
    · rw [(htr hncp).2 y]
      exact haff y

/-- **Exact correctness of `distMdpToNcp` (`main.tex:387-395`)**: maps YES instances of
`DistGapMDPWithFactor F γ hγ` to YES instances of `GapNCPWithFactor F γ hγ`, and NO instances to
NO instances. -/
theorem distMdpToNcp_mapsTo {F : Type} [Field F] [DecidableEq F]
    (γ : ℕ → ℝ) (hγ : ∀ n, 1 ≤ γ n) :
    Set.MapsTo (distMdpToNcp (F := F)) (DistGapMDPWithFactor F γ hγ).yes
      (GapNCPWithFactor F γ hγ).yes ∧
    Set.MapsTo (distMdpToNcp (F := F)) (DistGapMDPWithFactor F γ hγ).no
      (GapNCPWithFactor F γ hγ).no := by
  have hnorm_comp : ∀ {n m : ℕ} (h : n = m) (v : Fin m → F),
      hammingNorm (v ∘ finCongr h) = hammingNorm v := fun h v => by
    subst h; rfl
  constructor
  · intro inst hinst
    rw [mem_distGapMDPWithFactor_yes, MDPInstance.isNontrivial_iff] at hinst
    obtain ⟨⟨hwf, _⟩, hpos, v, hv_sub, _, hv_le, hv_last⟩ := hinst
    rw [mem_gapNCPWithFactor_yes]
    have hb := distMdpToNcp_branch inst hpos hwf
    cases hfind : inst.mdp.basis.zipIdx.find?
        (fun p => decide (p.1.getD (inst.mdp.dim - 1) 0 ≠ 0)) with
    | none =>
      rw [hfind] at hb
      have h0 := hb.1 v hv_sub
      rw [hv_last] at h0
      exact absurd h0 one_ne_zero
    | some p =>
      rw [hfind] at hb
      refine ⟨hb.1, v ∘ finCongr (distMdpToNcp_dim_threshold inst).1,
        (hb.2.2 v).2 ⟨hv_sub, hv_last⟩, ?_⟩
      rw [hnorm_comp, (distMdpToNcp_dim_threshold inst).2]
      exact hv_le
  · intro inst hinst
    rw [mem_distGapMDPWithFactor_no, MDPInstance.isNontrivial_iff] at hinst
    obtain ⟨⟨hwf, hne_bot⟩, hpos, hno⟩ := hinst
    rw [mem_gapNCPWithFactor_no]
    have hb := distMdpToNcp_branch inst hpos hwf
    cases hfind : inst.mdp.basis.zipIdx.find?
        (fun p => decide (p.1.getD (inst.mdp.dim - 1) 0 ≠ 0)) with
    | none =>
      rw [hfind] at hb
      obtain ⟨x0, hx0_sub, hx0_ne⟩ := (Submodule.ne_bot_iff _).1 hne_bot
      have hx0_gt := hno x0 hx0_sub hx0_ne
      have hx0_le : (hammingNorm x0 : ℝ) ≤ (inst.mdp.dim : ℝ) := by
        exact_mod_cast (hammingNorm_le_card_fintype (x := x0) |>.trans_eq (Fintype.card_fin _))
      refine ⟨hb.2.1, fun y hy => ?_⟩
      have hynorm := hb.2.2 y hy
      rw [hynorm, (distMdpToNcp_dim_threshold inst).2]
      conv_lhs => rw [(distMdpToNcp_dim_threshold inst).1]
      linarith
    | some p =>
      rw [hfind] at hb
      refine ⟨hb.1, fun y hy => ?_⟩
      have heq_y : (y ∘ finCongr (distMdpToNcp_dim_threshold inst).1.symm) ∘
          finCongr (distMdpToNcp_dim_threshold inst).1 = y := by
        ext i; simp
      have hy' := (hb.2.2 (y ∘ finCongr (distMdpToNcp_dim_threshold inst).1.symm)).1
        (heq_y.symm ▸ hy)
      have hy0 : y ∘ finCongr (distMdpToNcp_dim_threshold inst).1.symm ≠ 0 := fun h0 =>
        one_ne_zero (by rw [← hy'.2, h0]; rfl)
      have hgt := hno _ hy'.1 hy0
      rw [hnorm_comp] at hgt
      rw [(distMdpToNcp_dim_threshold inst).2]
      conv_lhs => rw [(distMdpToNcp_dim_threshold inst).1]
      exact hgt

/-- `distMdpToNcp` is computable in polynomial time. -/
theorem computableInPolyTime_distMdpToNcp (F : Type) [Field F] [Finite F] [DecidableEq F] :
    ComputableInPolyTime (distMdpToNcp (F := F)) (encGapMDP F) (encGapNCP F) := by
  have hsub : ComputableInPolyTime (fun p : F × F => p.1 - p.2)
      (encPair (encFinite F) (encFinite F)) (encFinite F) := of_finite _
  have hmul : ComputableInPolyTime (fun p : F × F => p.1 * p.2)
      (encPair (encFinite F) (encFinite F)) (encFinite F) := of_finite _
  have hinv : ComputableInPolyTime (fun a : F => a⁻¹) (encFinite F) (encFinite F) := of_finite _
  have hne0 : ComputableInPolyTime (fun a : F => decide (a ≠ 0)) (encFinite F) encBool :=
    of_finite _
  let encVec := encList (encFinite F)
  let encMat := encList encVec
  have hN : ComputableInPolyTime (fun g : GapMDPInstance F => g.mdp.dim) (encGapMDP F) encUnary :=
    computableInPolyTime_mdpInstance_dim.comp computableInPolyTime_gapMDPInstance_mdp
  have hB : ComputableInPolyTime (fun g : GapMDPInstance F => g.mdp.basis) (encGapMDP F) encMat :=
    computableInPolyTime_mdpInstance_basis.comp computableInPolyTime_gapMDPInstance_mdp
  have hlast : ComputableInPolyTime (fun g : GapMDPInstance F => g.mdp.dim - 1)
      (encGapMDP F) encUnary := unary_sub.comp (hN.prod (const 1))
  have hfind : ComputableInPolyTime
      (fun g : GapMDPInstance F =>
        g.mdp.basis.zipIdx.find? fun p => decide (p.1.getD (g.mdp.dim - 1) 0 ≠ 0))
      (encGapMDP F) (encOption (encPair encVec encUnary)) :=
    findWithInput ((zipIdx encVec).comp hB)
      (hne0.comp (listGetDWithInput (snd _ _).fst' (hlast.comp (fst _ _)) (0 : F)))
  have hnone : ComputableInPolyTime
      (fun g : GapMDPInstance F =>
        GapNCPInstance.mk ⟨g.mdp.dim, List.replicate g.mdp.dim 1, []⟩ g.threshold)
      (encGapMDP F) (encGapNCP F) :=
    computableInPolyTime_gapNCPInstance_mk
      (computableInPolyTime_ncpInstance_mk hN (replicate hN (const (1 : F))) (const []))
      computableInPolyTime_gapMDPInstance_threshold
  have hsome : ComputableInPolyTime
      (fun g : GapMDPInstance F =>
        let p := (g.mdp.basis.zipIdx.find? fun p => decide (p.1.getD (g.mdp.dim - 1) 0 ≠ 0)).getD
          ([], 0)
        let c := p.1.getD (g.mdp.dim - 1) 0
        let b := (List.range g.mdp.dim).map fun k => c⁻¹ * p.1.getD k 0
        let W := (g.mdp.basis.zipIdx.filter fun q => decide (q.2 ≠ p.2)).map fun q =>
          (List.range g.mdp.dim).map fun k =>
            q.1.getD k 0 - q.1.getD (g.mdp.dim - 1) 0 * b.getD k 0
        GapNCPInstance.mk ⟨g.mdp.dim, b, W⟩ g.threshold)
      (encGapMDP F) (encGapNCP F) := by
    have hp : ComputableInPolyTime
        (fun g : GapMDPInstance F =>
          (g.mdp.basis.zipIdx.find? fun p => decide (p.1.getD (g.mdp.dim - 1) 0 ≠ 0)).getD ([], 0))
        (encGapMDP F) (encPair encVec encUnary) :=
      optionGetDWithInput hfind (const ([], 0))
    have hc : ComputableInPolyTime
        (fun g : GapMDPInstance F =>
          ((g.mdp.basis.zipIdx.find? fun p => decide (p.1.getD (g.mdp.dim - 1) 0 ≠ 0)).getD
            ([], 0)).1.getD (g.mdp.dim - 1) 0)
        (encGapMDP F) (encFinite F) :=
      listGetDWithInput hp.fst' hlast (0 : F)
    have hb : ComputableInPolyTime
        (fun g : GapMDPInstance F =>
          let p := (g.mdp.basis.zipIdx.find? fun p => decide (p.1.getD (g.mdp.dim - 1) 0 ≠ 0)).getD
            ([], 0)
          let c := p.1.getD (g.mdp.dim - 1) 0
          (List.range g.mdp.dim).map fun k => c⁻¹ * p.1.getD k 0)
        (encGapMDP F) encVec :=
      mapWithInput (range.comp hN)
        (hmul.comp ((hinv.comp (hc.comp (fst _ _))).prod
          (listGetDWithInput (hp.fst'.comp (fst _ _)) (snd _ _) (0 : F))))
    have hfilt : ComputableInPolyTime
        (fun g : GapMDPInstance F =>
          g.mdp.basis.zipIdx.filter fun q =>
            decide (q.2 ≠ ((g.mdp.basis.zipIdx.find?
              fun p => decide (p.1.getD (g.mdp.dim - 1) 0 ≠ 0)).getD ([], 0)).2))
        (encGapMDP F) (encList (encPair encVec encUnary)) := by
      refine filterWithInput ((zipIdx encVec).comp hB) ?_
      have hne : ComputableInPolyTime
          (fun t : GapMDPInstance F × (List F × ℕ) =>
            !(t.2.2 == ((t.1.mdp.basis.zipIdx.find?
              fun p => decide (p.1.getD (t.1.mdp.dim - 1) 0 ≠ 0)).getD ([], 0)).2))
          (encPair (encGapMDP F) (encPair encVec encUnary)) encBool :=
        bool_not.comp (unary_beq (snd _ _).snd' (hp.snd'.comp (fst _ _)))
      exact hne.of_enc_eq fun t => by
        generalize ((t.1.mdp.basis.zipIdx.find?
          fun p => decide (p.1.getD (t.1.mdp.dim - 1) 0 ≠ 0)).getD ([], 0)).2 = r
        by_cases h : t.2.2 = r <;> simp [h]
    have hW : ComputableInPolyTime
        (fun g : GapMDPInstance F =>
          let p := (g.mdp.basis.zipIdx.find? fun p => decide (p.1.getD (g.mdp.dim - 1) 0 ≠ 0)).getD
            ([], 0)
          let c := p.1.getD (g.mdp.dim - 1) 0
          let b := (List.range g.mdp.dim).map fun k => c⁻¹ * p.1.getD k 0
          (g.mdp.basis.zipIdx.filter fun q => decide (q.2 ≠ p.2)).map fun q =>
            (List.range g.mdp.dim).map fun k =>
              q.1.getD k 0 - q.1.getD (g.mdp.dim - 1) 0 * b.getD k 0)
        (encGapMDP F) encMat := by
      let encE := encPair (encGapMDP F) (encPair encVec encUnary)
      refine mapWithInput hfilt ?_
      refine mapWithInput
        (range.comp (hN.comp (fst (encGapMDP F) (encPair encVec encUnary)))) ?_
      have hu := listGetDWithInput
        (((fst encVec encUnary).comp (snd (encGapMDP F) (encPair encVec encUnary))).comp
          (fst encE encUnary))
        (snd encE encUnary) (0 : F)
      have hulast := listGetDWithInput
        (((fst encVec encUnary).comp (snd (encGapMDP F) (encPair encVec encUnary))).comp
          (fst encE encUnary))
        ((hlast.comp (fst (encGapMDP F) (encPair encVec encUnary))).comp (fst encE encUnary))
        (0 : F)
      have hbk := listGetDWithInput
        ((hb.comp (fst (encGapMDP F) (encPair encVec encUnary))).comp (fst encE encUnary))
        (snd encE encUnary) (0 : F)
      exact hsub.comp (hu.prod (hmul.comp (hulast.prod hbk)))
    exact computableInPolyTime_gapNCPInstance_mk
      (computableInPolyTime_ncpInstance_mk hN hb hW)
      computableInPolyTime_gapMDPInstance_threshold
  refine ((optionIsSome hfind).ite hsome hnone).of_enc_eq fun g => ?_
  congr 1
  unfold distMdpToNcp
  dsimp only
  cases h : g.mdp.basis.zipIdx.find? fun p => decide (p.1.getD (g.mdp.dim - 1) 0 ≠ 0) with
  | none => simp
  | some p => cases p; simp

/-- **Polynomial-time Karp reduction from `DistGapMDPWithFactor` to `GapNCPWithFactor`
(`main.tex:387-395`)**. -/
theorem polyTimeReducible_distGapMDP_gapNCP (F : Type) [Field F] [Finite F] [DecidableEq F]
    (γ : ℕ → ℝ) (hγ : ∀ n, 1 ≤ γ n) :
    Cslib.Complexity.PromiseProblem.PolyTimeReducible (encGapMDP F) (encGapNCP F)
      (DistGapMDPWithFactor F γ hγ) (GapNCPWithFactor F γ hγ) :=
  ⟨distMdpToNcp, computableInPolyTime_distMdpToNcp F, (distMdpToNcp_mapsTo γ hγ).1,
    (distMdpToNcp_mapsTo γ hγ).2⟩

end Papers.arxiv_2503_11131
