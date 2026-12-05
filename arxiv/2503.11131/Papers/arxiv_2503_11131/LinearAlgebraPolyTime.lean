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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2503_11131.BalancedCode
public import Papers.arxiv_2503_11131.Defs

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
# Polynomial-Time Instance Encodings and Kernel Basis over Finite Fields (`arXiv:2503.11131`)

This module builds the deterministic polynomial-time encoding rules and Gaussian-elimination kernel
basis routine over any fixed finite field `F` used in Sections 4 and 5 of `arXiv:2503.11131`:

- **Structure encoding rules**: `ComputableInPolyTime` constructors and projections for
  `QuadEqSystem`, `MDPInstance`, `GapMDPInstance`, `NCPInstance`, and `GapNCPInstance`.
- **Kernel basis by elimination (`nonzeroKernelBasisList`)**: straight-line Gaussian elimination
  over any fixed finite field `F`, computing a linearly independent basis of the kernel of a
  row-list matrix in polynomial time (`nonzeroKernelBasisList_spec`,
  `computableInPolyTime_nonzeroKernelBasisList`).
-/

public section

namespace Papers.arxiv_2503_11131

open Finset Turing.MultiTapeTM ComputableInPolyTime

private lemma getD_of_lt' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma getD_of_le' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

/-! ### Encoding projection and constructor certificates -/

section EncRules

variable {F : Type} [Finite F] {α : Type} {encIn : α ↪ List Bool}

/-- `QuadEqSystem.mk` is polynomial-time. -/
theorem computableInPolyTime_quadEqSystem_mk {nv : α → ℕ} {eqs : α → List (List (List F))}
    (hnv : ComputableInPolyTime nv encIn encUnary)
    (heqs : ComputableInPolyTime eqs encIn (encList (encList (encList (encFinite F))))) :
    ComputableInPolyTime (fun a => QuadEqSystem.mk (nv a) (eqs a)) encIn (encQuadEqSystem F) :=
  (hnv.prod heqs).of_enc_eq fun _ => encQuadEqSystem_apply _

/-- `QuadEqSystem.numVars` is polynomial-time. -/
theorem computableInPolyTime_quadEqSystem_numVars :
    ComputableInPolyTime (QuadEqSystem.numVars (F := F)) (encQuadEqSystem F) encUnary :=
  (fst encUnary (encList (encList (encList (encFinite F))))).comp
    (of_eq (f := fun s : QuadEqSystem F => (s.numVars, s.equations))
      fun s => (encQuadEqSystem_apply s).symm)

/-- `QuadEqSystem.equations` is polynomial-time. -/
theorem computableInPolyTime_quadEqSystem_equations :
    ComputableInPolyTime (QuadEqSystem.equations (F := F)) (encQuadEqSystem F)
      (encList (encList (encList (encFinite F)))) :=
  (snd encUnary (encList (encList (encList (encFinite F))))).comp
    (of_eq (f := fun s : QuadEqSystem F => (s.numVars, s.equations))
      fun s => (encQuadEqSystem_apply s).symm)

/-- `MDPInstance.mk` is polynomial-time. -/
theorem computableInPolyTime_mdpInstance_mk {d : α → ℕ} {b : α → List (List F)}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hb : ComputableInPolyTime b encIn (encList (encList (encFinite F)))) :
    ComputableInPolyTime (fun a => MDPInstance.mk (d a) (b a)) encIn (encMDPInstance F) :=
  (hd.prod hb).of_enc_eq fun _ => encMDPInstance_apply _

/-- `MDPInstance.dim` is polynomial-time. -/
theorem computableInPolyTime_mdpInstance_dim :
    ComputableInPolyTime (MDPInstance.dim (F := F)) (encMDPInstance F) encUnary :=
  (fst encUnary (encList (encList (encFinite F)))).comp
    (of_eq (f := fun m : MDPInstance F => (m.dim, m.basis))
      fun m => (encMDPInstance_apply m).symm)

/-- `MDPInstance.basis` is polynomial-time. -/
theorem computableInPolyTime_mdpInstance_basis :
    ComputableInPolyTime (MDPInstance.basis (F := F)) (encMDPInstance F)
      (encList (encList (encFinite F))) :=
  (snd encUnary (encList (encList (encFinite F)))).comp
    (of_eq (f := fun m : MDPInstance F => (m.dim, m.basis))
      fun m => (encMDPInstance_apply m).symm)

/-- `GapMDPInstance.mk` is polynomial-time. -/
theorem computableInPolyTime_gapMDPInstance_mk {m : α → MDPInstance F} {k : α → ℕ}
    (hm : ComputableInPolyTime m encIn (encMDPInstance F))
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun a => GapMDPInstance.mk (m a) (k a)) encIn (encGapMDP F) :=
  (hm.prod hk).of_enc_eq fun _ => encGapMDP_apply _

/-- `GapMDPInstance.mdp` is polynomial-time. -/
theorem computableInPolyTime_gapMDPInstance_mdp :
    ComputableInPolyTime (GapMDPInstance.mdp (F := F)) (encGapMDP F) (encMDPInstance F) :=
  (fst (encMDPInstance F) encNat).comp
    (of_eq (f := fun g : GapMDPInstance F => (g.mdp, g.threshold))
      fun g => (encGapMDP_apply g).symm)

/-- `GapMDPInstance.threshold` is polynomial-time. -/
theorem computableInPolyTime_gapMDPInstance_threshold :
    ComputableInPolyTime (GapMDPInstance.threshold (F := F)) (encGapMDP F) encNat :=
  (snd (encMDPInstance F) encNat).comp
    (of_eq (f := fun g : GapMDPInstance F => (g.mdp, g.threshold))
      fun g => (encGapMDP_apply g).symm)

/-- `NCPInstance.mk` is polynomial-time. -/
theorem computableInPolyTime_ncpInstance_mk {d : α → ℕ} {s : α → List F}
    {b : α → List (List F)}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hs : ComputableInPolyTime s encIn (encList (encFinite F)))
    (hb : ComputableInPolyTime b encIn (encList (encList (encFinite F)))) :
    ComputableInPolyTime (fun a => NCPInstance.mk (d a) (s a) (b a)) encIn (encNCPInstance F) :=
  (hd.prod (hs.prod hb)).of_enc_eq fun _ => encNCPInstance_apply _

/-- `GapNCPInstance.mk` is polynomial-time. -/
theorem computableInPolyTime_gapNCPInstance_mk {n : α → NCPInstance F} {k : α → ℕ}
    (hn : ComputableInPolyTime n encIn (encNCPInstance F))
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun a => GapNCPInstance.mk (n a) (k a)) encIn (encGapNCP F) :=
  (hn.prod hk).of_enc_eq fun _ => encGapNCP_apply _

end EncRules

/-! ### Straight-line Gaussian elimination for kernel basis over `F` -/

/-- Standard basis of `F ^ n` as a list of `n` length-`n` vectors. -/
def stdBasisList (F : Type*) [Zero F] [One F] (n : ℕ) : List (List F) :=
  (List.range n).map fun i => (List.range n).map fun j => if i = j then (1 : F) else 0

/-- One elimination step processing a single constraint row `a` against the current family of
`n` candidate kernel vectors `N`. -/
def kernelElimStep {F : Type*} [Field F] [DecidableEq F] (n : ℕ)
    (N : List (List F)) (a : List F) : List (List F) :=
  let vals := N.map fun v => listDot a v
  match vals.zipIdx.find? fun p => decide (p.1 ≠ 0) with
  | none => N
  | some (β, pIdx) =>
    let pv := N.getD pIdx []
    (N.zip vals).map fun q =>
      (List.range n).map fun k => q.1.getD k 0 - (q.2 / β) * pv.getD k 0

/-- Full kernel elimination over a list of constraint rows `rows` in `F ^ n`, returning `n`
vectors whose nonzero entries form a basis of the kernel of `rows`. -/
def kernelBasisList (F : Type*) [Field F] [DecidableEq F] (n : ℕ)
    (rows : List (List F)) : List (List F) :=
  rows.foldl (kernelElimStep n) (stdBasisList F n)

/-- Filtered kernel basis: the nonzero vectors of `kernelBasisList F n rows`, forming a linearly
independent basis of `{x : Fin n → F | ∀ a ∈ rows, vecOfList n a ⬝ᵥ x = 0}`. -/
def nonzeroKernelBasisList (F : Type*) [Field F] [DecidableEq F] (n : ℕ)
    (rows : List (List F)) : List (List F) :=
  (kernelBasisList F n rows).filter fun v => v.any fun c => decide (c ≠ 0)

private theorem length_stdBasisList {F : Type*} [Zero F] [One F] (n : ℕ) :
    (stdBasisList F n).length = n ∧ ∀ v ∈ stdBasisList F n, v.length = n := by
  refine ⟨by simp [stdBasisList], fun v hv => ?_⟩
  simp only [stdBasisList, List.mem_map, List.mem_range] at hv
  obtain ⟨_, _, rfl⟩ := hv
  simp

private theorem vecOfList_eq_zero_iff_all_zero {F : Type*} [Zero F] [DecidableEq F]
    {n : ℕ} {v : List F} (hv : v.length = n) :
    vecOfList n v = 0 ↔ v.any (fun c => decide (c ≠ 0)) = false := by
  simp only [List.any_eq_false, decide_eq_true_eq, not_not, funext_iff, vecOfList_apply,
    Pi.zero_apply]
  constructor
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have h0 := h ⟨i, by omega⟩
    rw [getD_of_lt' v 0 hi] at h0
    exact h0
  · intro h i
    rw [getD_of_lt' v 0 (by omega)]
    exact h _ (List.getElem_mem (by omega))

private theorem listDot_eq_vecDot {F : Type*} [Semiring F] {n : ℕ} {a v : List F}
    (hv : v.length = n) :
    listDot a v = vecOfList n a ⬝ᵥ vecOfList n v :=
  listDot_eq_dotProduct_right hv

private structure KernelInvariant {F : Type*} [Field F] [DecidableEq F] (n : ℕ)
    (R : Set (Fin n → F)) (N : List (List F)) : Prop where
  len : N.length = n
  elem_len : ∀ v ∈ N, v.length = n
  ortho : ∀ a ∈ R, ∀ i : Fin n, a ⬝ᵥ vecOfList n (N[i.val]'(by omega)) = 0
  spans : ∀ x : Fin n → F, (∀ a ∈ R, a ⬝ᵥ x = 0) →
    ∃ c : Fin n → F, x = ∑ i : Fin n, c i • vecOfList n (N[i.val]'(by omega))
  indep : LinearIndependent F (fun i : {i : Fin n // vecOfList n (N[i.val]'(by omega)) ≠ 0} =>
    vecOfList n (N[i.val.val]'(by omega)))

private theorem kernelInvariant_stdBasisList {F : Type*} [Field F] [DecidableEq F] (n : ℕ) :
    KernelInvariant n (∅ : Set (Fin n → F)) (stdBasisList F n) := by
  have hlen := length_stdBasisList (F := F) n
  have hget : ∀ i : Fin n, vecOfList n ((stdBasisList F n)[i.val]'(by omega)) = Pi.single i 1 := by
    intro i
    ext j
    simp only [vecOfList_apply, stdBasisList, List.getElem_map, List.getElem_range, Pi.single_apply]
    rw [getD_of_lt' _ _ (by simp), List.getElem_map, List.getElem_range]
    by_cases h : j = i
    · subst h; simp
    · have : i.val ≠ j.val := fun heq => h (Fin.ext heq.symm)
      simp [h, this]
  refine ⟨hlen.1, hlen.2, fun _ ha => False.elim ha, fun x _ => ⟨x, ?_⟩, ?_⟩
  · ext j
    simp [Finset.sum_apply, hget, Pi.single_apply]
  · rw [Fintype.linearIndependent_iff]
    intro g hg ⟨i, hi⟩
    have h0 := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hget, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Pi.zero_apply] at h0
    have hmem : (⟨i, hi⟩ : {k : Fin n // vecOfList n ((stdBasisList F n)[k.val]'(by omega)) ≠ 0}) ∈
        Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨i, hi⟩] at h0
    · simpa using h0
    · intro b _ hb
      have : i ≠ b.val := fun heq => hb (Subtype.ext heq.symm)
      simp [this]
    · intro h; exact absurd hmem h

private theorem kernelInvariant_step {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {R : Set (Fin n → F)} {N : List (List F)} (hN : KernelInvariant n R N) (a : List F) :
    KernelInvariant n (insert (vecOfList n a) R) (kernelElimStep n N a) := by
  have hlenN := hN.len
  set vals := N.map fun v => listDot a v
  have hvals_len : vals.length = n := by simp [vals, hlenN]
  have hvals_get : ∀ i : Fin n, vals[i.val]'(by omega) =
      vecOfList n a ⬝ᵥ vecOfList n (N[i.val]'(by omega)) := fun i => by
    simp only [vals, List.getElem_map]
    exact listDot_eq_vecDot (hN.elem_len _ (List.getElem_mem _))
  unfold kernelElimStep
  change KernelInvariant n (insert (vecOfList n a) R)
    (match vals.zipIdx.find? fun p => decide (p.1 ≠ 0) with
    | none => N
    | some (β, pIdx) =>
      let pv := N.getD pIdx []
      (N.zip vals).map fun q =>
        (List.range n).map fun k => q.1.getD k 0 - (q.2 / β) * pv.getD k 0)
  cases hfind : vals.zipIdx.find? fun p => decide (p.1 ≠ 0) with
  | none =>
    have hall0 : ∀ i : Fin n, vecOfList n a ⬝ᵥ vecOfList n (N[i.val]'(by omega)) = 0 := by
      intro i
      rw [← hvals_get i]
      have hmem : (vals[i.val]'(by omega), i.val) ∈ vals.zipIdx := by
        have hlt : i.val < vals.zipIdx.length := by simp [hvals_len]
        have := List.getElem_mem hlt
        simpa [List.getElem_zipIdx] using this
      have hfalse := List.find?_eq_none.1 hfind _ hmem
      simpa using hfalse
    refine ⟨hN.len, hN.elem_len, ?_, ?_, hN.indep⟩
    · intro a' ha' i
      rcases Set.mem_insert_iff.1 ha' with rfl | ha'
      · exact hall0 i
      · exact hN.ortho a' ha' i
    · intro x hx
      exact hN.spans x fun a' ha' => hx a' (Set.mem_insert_of_mem _ ha')
  | some p =>
    obtain ⟨β, pIdx⟩ := p
    have hmem := List.mem_of_find?_eq_some hfind
    have hβ_ne : β ≠ 0 := by simpa using List.find?_some hfind
    obtain ⟨j, hj, hzip⟩ := List.getElem_of_mem hmem
    have hjp : j < n := by simpa [hvals_len] using hj
    simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hzip
    have hpIdx_eq : pIdx = j := hzip.2.symm
    have hβ_eq : β = vecOfList n a ⬝ᵥ vecOfList n (N[j]'(by omega)) :=
      hzip.1.symm.trans (hvals_get ⟨j, hjp⟩)
    set pv := N.getD pIdx []
    have hpv_eq : pv = N[j]'(by rw [hlenN]; exact hjp) := by
      change N.getD pIdx [] = N[j]'(by rw [hlenN]; exact hjp)
      rw [hpIdx_eq, getD_of_lt' N [] (by rw [hlenN]; exact hjp)]
    have hpv_ne : vecOfList n (N[j]'(by omega)) ≠ 0 := by
      intro h0
      rw [h0, dotProduct_zero] at hβ_eq
      exact hβ_ne hβ_eq
    set N' := (N.zip vals).map fun q =>
      (List.range n).map fun k => q.1.getD k 0 - (q.2 / β) * pv.getD k 0
    have hN'_len : N'.length = n := by simp [N', hlenN, hvals_len]
    have hN'_elem : ∀ v ∈ N', v.length = n := by
      intro v hv
      simp only [N', List.mem_map] at hv
      obtain ⟨_, _, rfl⟩ := hv
      simp
    have hN'_get : ∀ i : Fin n,
        vecOfList n (N'[i.val]'(by omega)) =
          vecOfList n (N[i.val]'(by omega)) -
            ((vecOfList n a ⬝ᵥ vecOfList n (N[i.val]'(by omega))) / β) •
              vecOfList n (N[j]'(by omega)) := by
      intro i
      ext k
      have hi_zip : i.val < (N.zip vals).length := by simp [hlenN, hvals_len]
      simp only [N', vecOfList_apply, List.getElem_map, List.getElem_zip, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [getD_of_lt' _ _ (by simp), List.getElem_map, List.getElem_range]
      have hvi : vals[i.val]'(by rw [hvals_len]; exact i.isLt) =
          vecOfList n a ⬝ᵥ vecOfList n (N[i.val]'(by omega)) := hvals_get i
      congr 1
      congr 1
      · exact congrArg (· / β) hvi
      · exact congrArg (fun l => l.getD k.val 0) hpv_eq
    have hN'_j_zero : vecOfList n (N'[j]'(by omega)) = 0 := by
      have h := hN'_get ⟨j, hjp⟩
      rw [← hβ_eq, div_self hβ_ne, one_smul, sub_self] at h
      exact h
    refine ⟨hN'_len, hN'_elem, ?_, ?_, ?_⟩
    · intro a' ha' i
      rw [hN'_get i, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rcases Set.mem_insert_iff.1 ha' with rfl | ha'
      · rw [← hβ_eq, div_mul_cancel₀ _ hβ_ne, sub_self]
      · rw [hN.ortho a' ha' i, hN.ortho a' ha' ⟨j, hjp⟩, mul_zero, sub_zero]
    · intro x hx
      obtain ⟨c, rfl⟩ := hN.spans x fun a' ha' => hx a' (Set.mem_insert_of_mem _ ha')
      have hax : ∑ i : Fin n, c i * (vecOfList n a ⬝ᵥ vecOfList n (N[i.val]'(by omega))) = 0 := by
        simpa [dotProduct_sum, dotProduct_smul] using hx (vecOfList n a) (Set.mem_insert _ _)
      refine ⟨c, ?_⟩
      have hsum_eq : ∑ i : Fin n, c i • vecOfList n (N'[i.val]'(by omega)) =
          ∑ i : Fin n, (c i • vecOfList n (N[i.val]'(by omega)) -
            (c i * (vecOfList n a ⬝ᵥ vecOfList n (N[i.val]'(by omega))) / β) •
              vecOfList n (N[j]'(by omega))) :=
        Finset.sum_congr rfl fun i _ => by rw [hN'_get i, smul_sub, smul_smul, mul_div_assoc']
      rw [hsum_eq, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_div, hax, zero_div,
        zero_smul, sub_zero]
    · rw [Fintype.linearIndependent_iff]
      intro g hg ⟨i₀, hi₀⟩
      have hsub : ∀ i : {i : Fin n // vecOfList n (N'[i.val]'(by omega)) ≠ 0},
          i.val ≠ ⟨j, hjp⟩ ∧ vecOfList n (N[i.val.val]'(by omega)) ≠ 0 := by
        intro i
        refine ⟨fun heq => i.2 (by rw [heq]; exact hN'_j_zero), fun h0 => i.2 ?_⟩
        rw [hN'_get i.val, h0, dotProduct_zero, zero_div, zero_smul, sub_zero]
      let S_N := {k : Fin n // vecOfList n (N[k.val]'(by omega)) ≠ 0}
      let coeff : S_N → F := fun k =>
        if hk : vecOfList n (N'[k.val.val]'(by omega)) ≠ 0 then
          g ⟨k.val, hk⟩
        else if k.val = ⟨j, hjp⟩ then
          -(∑ i : {i : Fin n // vecOfList n (N'[i.val]'(by omega)) ≠ 0},
              g i * ((vecOfList n a ⬝ᵥ vecOfList n (N[i.val.val]'(by omega))) / β))
        else 0
      have hcomb : ∑ k : S_N, coeff k • vecOfList n (N[k.val.val]'(by omega)) = 0 := by
        have hpart1 :
            ∑ i : {i : Fin n // vecOfList n (N'[i.val]'(by omega)) ≠ 0},
              g i • vecOfList n (N[i.val.val]'(by omega)) -
            (∑ i : {i : Fin n // vecOfList n (N'[i.val]'(by omega)) ≠ 0},
              g i * ((vecOfList n a ⬝ᵥ vecOfList n (N[i.val.val]'(by omega))) / β)) •
              vecOfList n (N[j]'(by omega)) = 0 := by
          have h1 : ∑ i : {i : Fin n // vecOfList n (N'[i.val]'(by omega)) ≠ 0},
              g i • vecOfList n (N'[i.val.val]'(by omega)) =
              ∑ i, (g i • vecOfList n (N[i.val.val]'(by omega)) -
                (g i * ((vecOfList n a ⬝ᵥ vecOfList n (N[i.val.val]'(by omega))) / β)) •
                  vecOfList n (N[j]'(by omega))) :=
            Finset.sum_congr rfl fun i _ => by rw [hN'_get i.val, smul_sub, smul_smul]
          rw [h1, Finset.sum_sub_distrib, ← Finset.sum_smul] at hg
          exact hg
        refine Eq.trans ?_ hpart1
        have hjS : (⟨⟨j, hjp⟩, hpv_ne⟩ : S_N) ∈ (Finset.univ : Finset S_N) := Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ hjS]
        have hjterm : coeff ⟨⟨j, hjp⟩, hpv_ne⟩ • vecOfList n (N[j]'(by omega)) =
            -((∑ i : {i : Fin n // vecOfList n (N'[i.val]'(by omega)) ≠ 0},
              g i * ((vecOfList n a ⬝ᵥ vecOfList n (N[i.val.val]'(by omega))) / β)) •
              vecOfList n (N[j]'(by omega))) := by
          simp only [coeff, hN'_j_zero, ne_eq, not_true_eq_false, ↓reduceDIte, ↓reduceIte, neg_smul]
        rw [hjterm, sub_eq_add_neg, add_comm]
        congr 1
        rw [← Finset.sum_filter_of_ne
          (p := fun k : S_N => vecOfList n (N'[k.val.val]'(by omega)) ≠ 0)
          fun k hk hne => by
            by_contra hnot
            apply hne
            have hkne : k.val ≠ ⟨j, hjp⟩ := fun h => (Finset.mem_erase.1 hk).1 (Subtype.ext h)
            simp [coeff, hnot, hkne]]
        symm
        refine Finset.sum_bij (fun i _ => (⟨i.val, (hsub i).2⟩ : S_N)) ?_ ?_ ?_ ?_
        · intro i _
          exact Finset.mem_filter.2 ⟨Finset.mem_erase.2
            ⟨fun h => (hsub i).1 (congrArg (fun x : S_N => x.val) h), Finset.mem_univ _⟩, i.2⟩
        · intro i₁ _ i₂ _ h
          exact Subtype.ext (congrArg (fun x : S_N => x.val) h)
        · intro k hk
          have hk' := (Finset.mem_filter.1 hk).2
          exact ⟨⟨k.val, hk'⟩, Finset.mem_univ _, Subtype.ext rfl⟩
        · intro i _
          simp [coeff, i.2]
      have hc0 := (Fintype.linearIndependent_iff.1 hN.indep) coeff hcomb
        ⟨i₀, (hsub ⟨i₀, hi₀⟩).2⟩
      have hi₀' : vecOfList n (N'[i₀.val]'(by omega)) ≠ 0 := hi₀
      have hcoeff_eq : coeff ⟨i₀, (hsub ⟨i₀, hi₀⟩).2⟩ = g ⟨i₀, hi₀⟩ := by
        dsimp only [coeff]
        split_ifs with h
        · rfl
        · exact absurd hi₀' h
      rwa [hcoeff_eq] at hc0

/-- **Exact specification of `nonzeroKernelBasisList F n rows`**:
1. Every vector in `nonzeroKernelBasisList F n rows` has length `n`.
2. The vectors are linearly independent over `F`.
3. Their `F`-span equals `{x : Fin n → F | ∀ a ∈ rows, vecOfList n a ⬝ᵥ x = 0}`. -/
theorem nonzeroKernelBasisList_spec (F : Type*) [Field F] [DecidableEq F] (n : ℕ)
    (rows : List (List F)) :
    let B := nonzeroKernelBasisList F n rows
    (∀ v ∈ B, v.length = n) ∧
    LinearIndependent F (fun i : Fin B.length => vecOfList n B[i.val]) ∧
    Submodule.span F (Set.range fun i : Fin B.length => vecOfList n B[i.val]) =
      { carrier := {x : Fin n → F | ∀ a ∈ rows, vecOfList n a ⬝ᵥ x = 0}
        add_mem' := fun hx hy a ha => by rw [dotProduct_add, hx a ha, hy a ha, add_zero]
        zero_mem' := fun _ _ => dotProduct_zero _
        smul_mem' := fun c _ hx a ha => by
          rw [dotProduct_smul, smul_eq_mul, hx a ha, mul_zero] } := by
  have hfold : ∀ (L : List (List F)),
      KernelInvariant n {v | ∃ a ∈ L, v = vecOfList n a}
        (L.foldl (kernelElimStep n) (stdBasisList F n)) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      have hemp : ({v | ∃ a ∈ ([] : List (List F)), v = vecOfList n a} : Set (Fin n → F)) = ∅ := by
        ext; simp
      rw [hemp, List.foldl_nil]
      exact kernelInvariant_stdBasisList n
    | append_singleton L a ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hins : {v | ∃ b ∈ L ++ [a], v = vecOfList n b} =
          insert (vecOfList n a) {v | ∃ b ∈ L, v = vecOfList n b} := by
        ext v; simp [or_comm]
      rw [hins]
      exact kernelInvariant_step ih a
  set N := kernelBasisList F n rows
  have hinv : KernelInvariant n {v | ∃ a ∈ rows, v = vecOfList n a} N := hfold rows
  have hNlen : N.length = n := hinv.len
  set B := nonzeroKernelBasisList F n rows
  have hB_len : ∀ v ∈ B, v.length = n := fun v hv => hinv.elem_len v (List.mem_of_mem_filter hv)
  have hB_inj : ∃ f : Fin B.length →
      {k : Fin n // vecOfList n (N[k.val]'(by omega)) ≠ 0},
      Function.Injective f ∧
      ∀ i : Fin B.length, B[i.val] = N[(f i).val.val]'(by omega) := by
    have hfilt : ∀ (p : List F → Bool) (L : List (List F)),
        ∃ f : Fin (L.filter p).length → Fin L.length,
          Function.Injective f ∧
          (∀ i, p L[(f i).val] = true) ∧
          (∀ i, (L.filter p)[i.val] = L[(f i).val]) := by
      intro p L
      induction L with
      | nil =>
        exact ⟨fun i => Fin.elim0 i, fun i _ _ => Fin.elim0 i,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      | cons a L ih =>
        obtain ⟨f, hf_inj, hf_p, hf_eq⟩ := ih
        cases hpa : p a with
        | false =>
          have hcons : (a :: L).filter p = L.filter p := by simp [hpa]
          let e0 : Fin ((a :: L).filter p).length ≃ Fin (L.filter p).length :=
            finCongr (congrArg List.length hcons)
          refine ⟨fun i => (f (e0 i)).succ,
            fun i₁ i₂ h => e0.injective (hf_inj (Fin.succ_injective _ h)),
            fun i => by simpa using hf_p (e0 i), fun i => ?_⟩
          have hi_eq : ((a :: L).filter p)[i.val] = (L.filter p)[(e0 i).val] := by
            have h := congrArg (fun l => l.getD i.val []) hcons
            rw [getD_of_lt' _ [] i.isLt, getD_of_lt' _ [] (by rw [← hcons]; exact i.isLt)] at h
            exact h
          rw [hi_eq, hf_eq (e0 i)]
          rfl
        | true =>
          have hcons : (a :: L).filter p = a :: L.filter p := by simp [hpa]
          let e0 : Fin ((a :: L).filter p).length ≃ Fin (a :: L.filter p).length :=
            finCongr (congrArg List.length hcons)
          let g : Fin (a :: L.filter p).length → Fin (a :: L).length := fun j =>
            if hj : j.val = 0 then 0
            else (f ⟨j.val - 1, by have := j.isLt; simp at this; omega⟩).succ
          have hg_inj : Function.Injective g := by
            intro j₁ j₂ h
            by_cases h1 : j₁.val = 0 <;> by_cases h2 : j₂.val = 0
            · exact Fin.ext (h1.trans h2.symm)
            · simp only [g, h1, h2, ↓reduceDIte] at h
              exact absurd (congrArg Fin.val h) (Nat.succ_ne_zero _).symm
            · simp only [g, h1, h2, ↓reduceDIte] at h
              exact absurd (congrArg Fin.val h) (Nat.succ_ne_zero _)
            · simp only [g, h1, h2, ↓reduceDIte] at h
              have hval := congrArg Fin.val (hf_inj (Fin.succ_injective _ h))
              dsimp only at hval
              exact Fin.ext (by omega)
          refine ⟨fun i => g (e0 i), hg_inj.comp e0.injective, fun i => ?_, fun i => ?_⟩
          · dsimp only [g]
            split_ifs with hj
            · simpa using hpa
            · simpa using hf_p ⟨(e0 i).val - 1, by have := (e0 i).isLt; simp at this; omega⟩
          · have hi_eq : ((a :: L).filter p)[i.val] = (a :: L.filter p)[(e0 i).val] := by
              have h := congrArg (fun l => l.getD i.val []) hcons
              rw [getD_of_lt' _ [] i.isLt, getD_of_lt' _ [] (by rw [← hcons]; exact i.isLt)] at h
              exact h
            rw [hi_eq]
            dsimp only [g]
            split_ifs with hj
            · simp [hj]
            · simp only [Fin.val_succ, List.getElem_cons_succ]
              have h1 := hf_eq ⟨(e0 i).val - 1, by have := (e0 i).isLt; simp at this; omega⟩
              rw [← h1]
              rw [← getD_of_lt' (a :: L.filter p) [] (e0 i).isLt,
                ← getD_of_lt' (L.filter p) [] (by have := (e0 i).isLt; simp at this; omega)]
              conv_lhs => rw [show (e0 i).val = ((e0 i).val - 1) + 1 by omega]
              rfl
    obtain ⟨f, hf_inj, hf_p, hf_eq⟩ := hfilt (fun v => v.any fun c => decide (c ≠ 0)) N
    refine ⟨fun i => ⟨⟨(f i).val, by omega⟩, fun h0 => by
        have hf := (vecOfList_eq_zero_iff_all_zero (hinv.elem_len _ (List.getElem_mem _))).1 h0
        have hp := hf_p i
        rw [hf] at hp
        exact Bool.false_ne_true hp⟩,
      fun i₁ i₂ h => hf_inj (Fin.ext (congrArg (fun x => x.val.val) h)),
      fun i => hf_eq i⟩
  obtain ⟨f, hf_inj, hf_eq⟩ := hB_inj
  refine ⟨hB_len, ?_, ?_⟩
  · have hcomp : (fun i : Fin B.length => vecOfList n B[i.val]) =
        (fun k : {k : Fin n // vecOfList n (N[k.val]'(by omega)) ≠ 0} =>
          vecOfList n (N[k.val.val]'(by omega))) ∘ f := by
      ext i j; simp [hf_eq i]
    rw [hcomp]
    exact hinv.indep.comp f hf_inj
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩ a ha
      change vecOfList n a ⬝ᵥ vecOfList n B[i.val] = 0
      rw [hf_eq i]
      exact hinv.ortho (vecOfList n a) ⟨a, ha, rfl⟩ (f i).val
    · intro x hx
      obtain ⟨c, rfl⟩ := hinv.spans x fun v ⟨a, ha, hv⟩ => hv ▸ hx a ha
      refine Submodule.sum_mem _ fun k _ => ?_
      by_cases hk : vecOfList n (N[k.val]'(by omega)) = 0
      · rw [hk, smul_zero]; exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ (c k) ?_
        have hmem_B : N[k.val]'(by omega) ∈ B := by
          refine List.mem_filter.2 ⟨List.getElem_mem _, ?_⟩
          by_contra hne
          have hfalse : (N[k.val]'(by omega)).any (fun c => decide (c ≠ 0)) = false :=
            Bool.eq_false_iff.2 hne
          exact hk ((vecOfList_eq_zero_iff_all_zero
            (hinv.elem_len _ (List.getElem_mem _))).2 hfalse)
        obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hmem_B
        rw [← hi_eq]
        exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-! ### Polynomial-time certificate for `nonzeroKernelBasisList` -/

private theorem length_encList_F_le' {F : Type} [Finite F] (l : List F) :
    (encList (encFinite F) l).length ≤ l.length * (2 * Nat.card F + 2) :=
  (length_encList_le (encFinite F) l (b := Nat.card F)
    (fun a _ => (length_encFinite_lt a).le)).trans (Nat.mul_le_mul_left _ (by omega))

private theorem computableInPolyTime_stdBasisList (F : Type) [Field F] [Finite F] :
    ComputableInPolyTime (stdBasisList F) encUnary (encList (encList (encFinite F))) := by
  unfold stdBasisList
  refine mapWithInput range ?_
  refine mapWithInput (range.comp (fst encUnary encUnary)) ?_
  have hcond : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2 == p.2)
      (encPair (encPair encUnary encUnary) encUnary) encBool :=
    unary_beq ((snd encUnary encUnary).comp (fst _ _)) (snd _ _)
  exact (hcond.ite (const (1 : F)) (const (0 : F))).of_enc_eq fun p => by
    congr 1
    by_cases h : p.1.2 = p.2 <;> simp [h]

/-- `nonzeroKernelBasisList F` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_nonzeroKernelBasisList (F : Type) [Field F] [Finite F]
    [DecidableEq F] :
    ComputableInPolyTime (fun p : ℕ × List (List F) => nonzeroKernelBasisList F p.1 p.2)
      (encPair encUnary (encList (encList (encFinite F)))) (encList (encList (encFinite F))) := by
  have hsub : ComputableInPolyTime (fun p : F × F => p.1 - p.2)
      (encPair (encFinite F) (encFinite F)) (encFinite F) := of_finite _
  have hmul : ComputableInPolyTime (fun p : F × F => p.1 * p.2)
      (encPair (encFinite F) (encFinite F)) (encFinite F) := of_finite _
  have hdiv : ComputableInPolyTime (fun p : F × F => p.1 / p.2)
      (encPair (encFinite F) (encFinite F)) (encFinite F) := of_finite _
  have hne0 : ComputableInPolyTime (fun a : F => decide (a ≠ 0)) (encFinite F) encBool :=
    of_finite _
  have hdot : ComputableInPolyTime (fun p : List F × List F => listDot p.1 p.2)
      (encPair (encList (encFinite F)) (encList (encFinite F))) (encFinite F) := by
    have hstep : ComputableInPolyTime
        (fun q : (Unit × F) × (F × F) => q.1.2 + q.2.1 * q.2.2)
        (encPair (encPair (encFinite Unit) (encFinite F)) (encPair (encFinite F) (encFinite F)))
        (encFinite F) := of_finite _
    exact foldlWith (encA := encPair (encFinite F) (encFinite F))
      (encL := encList (encPair (encFinite F) (encFinite F)))
      (encB := encFinite F)
      (par := fun _ : List F × List F => ())
      (list := fun p : List F × List F => p.1.zip p.2)
      (step := fun (_ : Unit) (acc : F) (pair : F × F) => acc + pair.1 * pair.2)
      (const ()) (zip (encFinite F) (encFinite F)) (const 0) hstep
      (B := fun _ => Nat.card F) (.const _) (fun _ _ _ => (length_encFinite_lt _).le)
  let encVec := encList (encFinite F)
  let encMat := encList encVec
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List (List F)) × List F => kernelElimStep q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encMat) encVec) encMat := by
    let encQ := encPair (encPair encUnary encMat) encVec
    have hvals : ComputableInPolyTime
        (fun q : (ℕ × List (List F)) × List F => q.1.2.map fun v => listDot q.2 v)
        encQ encVec :=
      mapWithInput (fst _ _).snd' (hdot.comp (((snd _ _).comp (fst _ _)).prod (snd _ _)))
    have hfind : ComputableInPolyTime
        (fun q : (ℕ × List (List F)) × List F =>
          ((q.1.2.map fun v => listDot q.2 v).zipIdx).find? fun p => decide (p.1 ≠ 0))
        encQ (encOption (encPair (encFinite F) encUnary)) :=
      findWithInput ((zipIdx (encFinite F)).comp hvals) (hne0.comp (snd _ _).fst')
    have hsome_branch : ComputableInPolyTime
        (fun q : (ℕ × List (List F)) × List F =>
          let vals := q.1.2.map fun v => listDot q.2 v
          let p := ((vals.zipIdx).find? fun p => decide (p.1 ≠ 0)).getD (0, 0)
          let pv := q.1.2.getD p.2 []
          (q.1.2.zip vals).map fun r =>
            (List.range q.1.1).map fun k => r.1.getD k 0 - (r.2 / p.1) * pv.getD k 0)
        encQ encMat := by
      have hp : ComputableInPolyTime
          (fun q : (ℕ × List (List F)) × List F =>
            (((q.1.2.map fun v => listDot q.2 v).zipIdx).find? fun p => decide (p.1 ≠ 0)).getD
              (0, 0))
          encQ (encPair (encFinite F) encUnary) :=
        optionGetDWithInput hfind (const (0, 0))
      have hpv : ComputableInPolyTime
          (fun q : (ℕ × List (List F)) × List F =>
            q.1.2.getD
              ((((q.1.2.map fun v => listDot q.2 v).zipIdx).find? fun p => decide (p.1 ≠ 0)).getD
                (0, 0)).2 [])
          encQ encVec :=
        listGetDWithInput (fst _ _).snd' hp.snd' []
      have hzip : ComputableInPolyTime
          (fun q : (ℕ × List (List F)) × List F =>
            q.1.2.zip (q.1.2.map fun v => listDot q.2 v))
          encQ (encList (encPair encVec (encFinite F))) :=
        (zip encVec (encFinite F)).comp ((fst _ _).snd'.prod hvals)
      refine mapWithInput hzip ?_
      refine mapWithInput (range.comp ((fst _ _).fst'.comp (fst _ _))) ?_
      let encT1 := encPair encQ (encPair encVec (encFinite F))
      let encT2 := encPair encT1 encUnary
      have hr1 : ComputableInPolyTime
          (fun t : (((ℕ × List (List F)) × List F) × (List F × F)) × ℕ => t.1.2.1.getD t.2 0)
          encT2 (encFinite F) :=
        listGetDWithInput
          (((fst encVec (encFinite F)).comp (snd encQ (encPair encVec (encFinite F)))).comp
            (fst encT1 encUnary))
          (snd encT1 encUnary) (0 : F)
      have hr2 : ComputableInPolyTime
          (fun t : (((ℕ × List (List F)) × List F) × (List F × F)) × ℕ => t.1.2.2)
          encT2 (encFinite F) :=
        ((snd encVec (encFinite F)).comp (snd encQ (encPair encVec (encFinite F)))).comp
          (fst encT1 encUnary)
      have hβ : ComputableInPolyTime
          (fun t : (((ℕ × List (List F)) × List F) × (List F × F)) × ℕ =>
            ((((t.1.1.1.2.map fun v => listDot t.1.1.2 v).zipIdx).find?
              fun p => decide (p.1 ≠ 0)).getD (0, 0)).1)
          encT2 (encFinite F) :=
        (hp.fst'.comp (fst encQ (encPair encVec (encFinite F)))).comp (fst encT1 encUnary)
      have hpvk : ComputableInPolyTime
          (fun t : (((ℕ × List (List F)) × List F) × (List F × F)) × ℕ =>
            (t.1.1.1.2.getD
              ((((t.1.1.1.2.map fun v => listDot t.1.1.2 v).zipIdx).find?
                fun p => decide (p.1 ≠ 0)).getD (0, 0)).2 []).getD t.2 0)
          encT2 (encFinite F) :=
        listGetDWithInput
          ((hpv.comp (fst encQ (encPair encVec (encFinite F)))).comp (fst encT1 encUnary))
          (snd encT1 encUnary) (0 : F)
      exact hsub.comp (hr1.prod (hmul.comp ((hdiv.comp (hr2.prod hβ)).prod hpvk)))
    have hite := (optionIsSome hfind).ite hsome_branch (fst _ _).snd'
    refine hite.of_enc_eq fun q => ?_
    congr 1
    unfold kernelElimStep
    dsimp only
    cases h : ((q.1.2.map fun v => listDot q.2 v).zipIdx).find? fun p => decide (p.1 ≠ 0) with
    | none => simp
    | some p => cases p; simp
  let CF := 2 * Nat.card F + 2
  have hkernel : ComputableInPolyTime (fun p : ℕ × List (List F) => kernelBasisList F p.1 p.2)
      (encPair encUnary encMat) encMat := by
    unfold kernelBasisList
    have h := (foldlWith_spec (encA := encVec) (encL := encMat) (encB := encMat)
      (par := Prod.fst) (list := Prod.snd) (step := kernelElimStep)
      (fst _ _) (snd _ _) ((computableInPolyTime_stdBasisList F).comp (fst _ _)) hstep
      (fun p _ N => N.length = p.1 ∧ ∀ v ∈ N, v.length = p.1)
      (fun p => length_stdBasisList p.1)
      (fun p _ N a _ hN => by
        unfold kernelElimStep
        dsimp only
        cases (N.map fun v => listDot a v).zipIdx.find? fun q => decide (q.1 ≠ 0) with
        | none => exact hN
        | some q =>
          refine ⟨by simp [hN.1], fun v hv => ?_⟩
          simp only [List.mem_map] at hv
          obtain ⟨_, _, rfl⟩ := hv
          simp)
      (size := fun p => p.1 * (2 * (p.1 * CF) + 2))
      (by
        have hlen (p : ℕ × List (List F)) : p.1 ≤ (encPair encUnary encMat p).length := by
          simpa [encUnary_apply] using length_le_encPair_left encUnary encMat p
        refine PolyBounded.of_forall_le (2 * CF + 2) 2 fun p => ?_
        have h1 := hlen p
        have h2 : p.1 * (2 * (p.1 * CF) + 2) ≤
            ((encPair encUnary encMat p).length + 1) *
              (2 * (((encPair encUnary encMat p).length + 1) * CF) + 2) :=
          Nat.mul_le_mul (by omega)
            (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right CF (by omega))) 2)
        nlinarith)
      (fun p _ N _ hN => by
        have hb := length_encList_le encVec N (b := p.1 * CF) fun v hv =>
          (length_encList_F_le' v).trans (Nat.mul_le_mul_right CF (by rw [hN.2 v hv]))
        exact hb.trans (Nat.mul_le_mul (by rw [hN.1]) (by omega)))).1
    exact h
  unfold nonzeroKernelBasisList
  refine filterWithInput hkernel ?_
  exact anyWithInput (snd _ _) (hne0.comp (snd _ _))

end Papers.arxiv_2503_11131
