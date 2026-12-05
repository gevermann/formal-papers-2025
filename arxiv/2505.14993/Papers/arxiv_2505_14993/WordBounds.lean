module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Petreczky, Ziad Alkhoury, Guillaume
   Mercère, "On the equivalence between functionally affine LPV state-space representations and
   LFT models", arXiv:2505.14993, https://arxiv.org/abs/2505.14993. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14993.Defs

/-!
# Word Factorization, Dual-Point Recovery, and Limit Approximations for `falpvToLFT`

Word-splitting identities and limit approximation results for `falpvToLFT sys M_psi`:

1. **Auxiliary `auxGuHyLFT` and block concatenation**: `none`-free word identities, splitting
   `reachWord`/`obsWord` across `none`, entry splits of `M_psi.reachWord`/`obsWord`, and block
   concatenation.
2. **Word decomposition into AF-LPV Markov products** (`FALPV2LFT:lemma3`): `(w, M)`-determined
   linear combinations when `none ∈ w`, and `auxGuHyLFT` identities when `none ∉ w`.
3. **Dual evaluation points** (`FALPV2LFT:lemma4`): affine dual points and weights.
4. **Repaired uniform limit approximations** (`FALPV2LFT:lemma5` and `D (some l)` recovery).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_14993

open RobustControl Dynamics
open scoped Matrix

universe u

/-! ### 1. Auxiliary `auxGuHyLFT` and block-concatenation identities -/

section BlockConcatAndAux

section AuxDefs
variable {ι : Type*} {S_bar : ι → Type*} {X U Y : Type*}
  (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ)

/-- Subsystem LFT `(M_psi.A, mathcalGu M_psi, mathcalHy M_psi, 0)` restricted to `(U, Y)`. -/
def auxGuHyLFT : DiscreteLFT ι S_bar U Y ℝ where
  A := M_psi.A; B := mathcalGu M_psi; C := mathcalHy M_psi; D := 0

theorem auxGuHyLFT_def :
    auxGuHyLFT M_psi = { A := M_psi.A, B := mathcalGu M_psi, C := mathcalHy M_psi, D := 0 } := by
  rfl

@[simp] lemma auxGuHyLFT_A : (auxGuHyLFT M_psi).A = M_psi.A := by rfl
@[simp] lemma auxGuHyLFT_B : (auxGuHyLFT M_psi).B = mathcalGu M_psi := by rfl
@[simp] lemma auxGuHyLFT_C : (auxGuHyLFT M_psi).C = mathcalHy M_psi := by rfl
@[simp] lemma auxGuHyLFT_D : (auxGuHyLFT M_psi).D = 0 := by rfl

lemma auxGuHyLFT_blockA (i j : ι) : (auxGuHyLFT M_psi).blockA i j = M_psi.blockA i j := by
  ext a b; simp [DiscreteLFT.blockA_apply]
lemma auxGuHyLFT_blockB (j : ι) : (auxGuHyLFT M_psi).blockB j = mathcalGuBlock M_psi j := by
  ext a u; simp [DiscreteLFT.blockB_apply]
lemma auxGuHyLFT_blockC (i : ι) : (auxGuHyLFT M_psi).blockC i = mathcalHyBlock M_psi i := by
  ext y a; simp [DiscreteLFT.blockC_apply]
lemma auxGuHyLFT_wordAFull [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S_bar i)]
    [∀ i, DecidableEq (S_bar i)] (w : List ι) :
    (auxGuHyLFT M_psi).wordAFull w = M_psi.wordAFull w := by
  cases w <;> simp [DiscreteLFT.wordAFull_def]
end AuxDefs

section NoNoneIdentities
variable {ι P Ψ U Y : Type*} {X : Type u} {S_bar : ι → Type u}
  [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)]
  (sys : AffineLPV P Ψ X U Y ℝ) (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ)

/-- On `none`-free words, `reachWord` of `falpvToLFT sys M_psi` reduces to `auxGuHyLFT M_psi`. -/
theorem falpvToLFT_reachWord_map_some_some (v : List ι) (j : ι) :
    (falpvToLFT sys M_psi).reachWord (v.map some) (some j) =
      (auxGuHyLFT M_psi).reachWord v j := by
  induction v using List.reverseRecOn generalizing j with
  | nil => simp [auxGuHyLFT_blockB]
  | append_singleton w k ih =>
    rw [List.map_append, List.map_cons, List.map_nil, DiscreteLFT.reachWord_append_singleton,
      DiscreteLFT.reachWord_append_singleton, falpvToLFT_blockA_some_some, ih k, auxGuHyLFT_blockA]

/-- On `none`-free words, `obsWord` of `falpvToLFT sys M_psi` reduces to `auxGuHyLFT M_psi`. -/
theorem falpvToLFT_obsWord_some_map_some (i : ι) (v : List ι) :
    (falpvToLFT sys M_psi).obsWord (some i) (v.map some) =
      (auxGuHyLFT M_psi).obsWord i v := by
  induction v generalizing i with
  | nil => simp [auxGuHyLFT_blockC]
  | cons k w ih =>
    rw [List.map_cons, DiscreteLFT.obsWord_cons, DiscreteLFT.obsWord_cons,
      falpvToLFT_blockA_some_some, ih k, auxGuHyLFT_blockA]

/-- On nonempty `none`-free words, `formalIO` of `falpvToLFT sys M_psi` agrees with
`auxGuHyLFT M_psi`. -/
theorem falpvToLFT_formalIO_map_some_eq_auxGuHyLFT {v : List ι} (hv : v ≠ []) :
    (falpvToLFT sys M_psi).formalIO (v.map some) = (auxGuHyLFT M_psi).formalIO v := by
  obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil hv
  rw [List.map_cons, DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB,
    DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB, falpvToLFT_obsWord_some_map_some,
    falpvToLFT_blockB_some, auxGuHyLFT_blockB]
end NoNoneIdentities

/-- Under `M_psi.formalIO = tildeS_Sigma M sys`, `auxGuHyLFT M_psi` realizes `tildeS_D M sys`
on nonempty words. -/
theorem auxGuHyLFT_formalIO_eq_tildeS_D {ι P Ψ U Y : Type*} {S S_bar : ι → Type*} {X : Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)] [Fintype Ψ]
    {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} {sys : AffineLPV P Ψ X U Y ℝ}
    {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ}
    (hIO : M_psi.formalIO = tildeS_Sigma M sys) {v : List ι} (hv : v ≠ []) :
    (auxGuHyLFT M_psi).formalIO v = tildeS_D M sys v := by
  obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil hv
  rw [DiscreteLFT.formalIO_def]; dsimp only
  rw [auxGuHyLFT_C, auxGuHyLFT_B, auxGuHyLFT_wordAFull]
  exact mathcalHy_mul_wordAFull_mul_mathcalGu_eq_tildeS_D hIO (List.cons_ne_nil i rest)

section EntrySplits
variable {ι : Type*} {S_bar : ι → Type*} {X U Y : Type*}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)]
  (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ)

lemma discreteLFT_reachWord_apply_inl (v : List ι) (j : ι) (a : S_bar j) (x : X) :
    M_psi.reachWord v j a (Sum.inl x) =
      (blockOut (S := S_bar) (R := ℝ) j * M_psi.wordAFull (v ++ [j]) * mathcalGx M_psi) a x := by
  rw [DiscreteLFT.reachWord_def, Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [mathcalGx_apply]
/-- Matrix `Sum.inl` column block of `M_psi.reachWord v j`. -/
theorem discreteLFT_reachWord_inl_eq (v : List ι) (j : ι) :
    Matrix.of (fun a x ↦ M_psi.reachWord v j a (Sum.inl x)) =
      blockOut (S := S_bar) (R := ℝ) j * M_psi.wordAFull (v ++ [j]) * mathcalGx M_psi := by
  ext a x; exact discreteLFT_reachWord_apply_inl M_psi v j a x
lemma discreteLFT_reachWord_apply_inr (v : List ι) (j : ι) (a : S_bar j) (u : U) :
    M_psi.reachWord v j a (Sum.inr u) = (auxGuHyLFT M_psi).reachWord v j a u := by
  rw [DiscreteLFT.reachWord_def, DiscreteLFT.reachWord_def, auxGuHyLFT_wordAFull,
    Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [auxGuHyLFT_B, mathcalGu_apply]
/-- Matrix `Sum.inr` column block of `M_psi.reachWord v j`. -/
theorem discreteLFT_reachWord_inr_eq (v : List ι) (j : ι) :
    Matrix.of (fun a u ↦ M_psi.reachWord v j a (Sum.inr u)) = (auxGuHyLFT M_psi).reachWord v j := by
  ext a u; exact discreteLFT_reachWord_apply_inr M_psi v j a u
lemma discreteLFT_obsWord_apply_inl (i : ι) (v : List ι) (x : X) (a : S_bar i) :
    M_psi.obsWord i v (Sum.inl x) a =
      (mathcalHx M_psi * M_psi.wordAFull (i :: v) * blockIn (S := S_bar) (R := ℝ) i) x a := by
  rw [DiscreteLFT.obsWord_def, Matrix.mul_assoc M_psi.C, Matrix.mul_assoc (mathcalHx M_psi),
    Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [mathcalHx_apply]
/-- Matrix `Sum.inl` row block of `M_psi.obsWord i v`. -/
theorem discreteLFT_obsWord_inl_eq (i : ι) (v : List ι) :
    Matrix.of (fun x a ↦ M_psi.obsWord i v (Sum.inl x) a) =
      mathcalHx M_psi * M_psi.wordAFull (i :: v) * blockIn (S := S_bar) (R := ℝ) i := by
  ext x a; exact discreteLFT_obsWord_apply_inl M_psi i v x a
lemma discreteLFT_obsWord_apply_inr (i : ι) (v : List ι) (y : Y) (a : S_bar i) :
    M_psi.obsWord i v (Sum.inr y) a = (auxGuHyLFT M_psi).obsWord i v y a := by
  rw [DiscreteLFT.obsWord_def, DiscreteLFT.obsWord_def, Matrix.mul_assoc M_psi.C,
    Matrix.mul_assoc (auxGuHyLFT M_psi).C, auxGuHyLFT_wordAFull, Matrix.mul_apply,
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [auxGuHyLFT_C, mathcalHy_apply]
/-- Matrix `Sum.inr` row block of `M_psi.obsWord i v`. -/
theorem discreteLFT_obsWord_inr_eq (i : ι) (v : List ι) :
    Matrix.of (fun y a ↦ M_psi.obsWord i v (Sum.inr y) a) = (auxGuHyLFT M_psi).obsWord i v := by
  ext y a; exact discreteLFT_obsWord_apply_inr M_psi i v y a
end EntrySplits

section BlockLocalHelpers
variable {ι : Type*} {S : ι → Type*} [DecidableEq ι] [∀ k, DecidableEq (S k)]
  [Fintype ι] [∀ k, Fintype (S k)]

private lemma blockOut_mul_blockProjMat_local (i : ι) :
    blockOut (S := S) (R := ℝ) i * blockProjMat i = blockOut i := by
  rw [blockProjMat_def, ← Matrix.mul_assoc, blockOut_mul_blockIn_same, Matrix.one_mul]
private lemma blockProjMat_mul_blockIn_local (i : ι) :
    blockProjMat (S := S) (R := ℝ) i * blockIn i = blockIn i := by
  rw [blockProjMat_def, Matrix.mul_assoc, blockOut_mul_blockIn_same, Matrix.mul_one]
private lemma wordAFull_cons_mul_blockProjMat_local {U Y : Type*}
    (M : DiscreteLFT ι S U Y ℝ) (m : ι) (w : List ι) :
    M.wordAFull (m :: w) * blockProjMat m = M.wordAFull (m :: w) := by
  cases w <;> simp [DiscreteLFT.wordAFull_singleton, DiscreteLFT.wordAFull_cons_cons,
    Matrix.mul_assoc]
private lemma blockProjMat_mul_wordAFull_concat_local {U Y : Type*}
    (M : DiscreteLFT ι S U Y ℝ) (w : List ι) (m : ι) :
    blockProjMat m * M.wordAFull (w ++ [m]) = M.wordAFull (w ++ [m]) := by
  cases w with
  | nil => rw [List.nil_append, DiscreteLFT.wordAFull_singleton, blockProjMat_mul_self]
  | cons a r => rw [DiscreteLFT.wordAFull_append_singleton M (List.cons_ne_nil a r) m,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, blockProjMat_mul_self]
private lemma discreteLFT_reachWord_append_cons {U Y : Type*}
    (M : DiscreteLFT ι S U Y ℝ) (w₁ : List ι) (m : ι) (w₂ : List ι) (j : ι) :
    M.reachWord (w₁ ++ m :: w₂) j =
      (blockOut j * M.wordAFull (m :: w₂ ++ [j]) * blockIn m) * M.reachWord w₁ m := by
  rw [DiscreteLFT.reachWord_def, DiscreteLFT.reachWord_def, List.append_assoc, List.cons_append,
    M.wordAFull_append_cons]
  conv_lhs => rw [← blockProjMat_mul_wordAFull_concat_local M w₁ m, blockProjMat_def]
  simp only [Matrix.mul_assoc]
private lemma discreteLFT_obsWord_append_cons {U Y : Type*}
    (M : DiscreteLFT ι S U Y ℝ) (i : ι) (w₁ : List ι) (m : ι) (w₂ : List ι) :
    M.obsWord i (w₁ ++ m :: w₂) =
      M.obsWord m w₂ * (blockOut m * M.wordAFull (i :: w₁ ++ [m]) * blockIn i) := by
  rw [DiscreteLFT.obsWord_def, DiscreteLFT.obsWord_def, ← List.cons_append, M.wordAFull_append_cons]
  conv_lhs => rw [← wordAFull_cons_mul_blockProjMat_local M m w₂, blockProjMat_def]
  simp only [Matrix.mul_assoc]
end BlockLocalHelpers

section NoneSplits
private lemma blockOut_mul_mathcalGx {ι : Type*} {S_bar : ι → Type*} {X U Y : Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)]
    (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ) (j : ι) :
    blockOut (S := S_bar) j * mathcalGx M_psi = mathcalGxBlock M_psi j := by
  ext a x; rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨j, a⟩]
  · simp [mathcalGxBlock_apply, DiscreteLFT.blockB_apply]
  · intro p hp; simp [blockOut_apply, Ne.symm hp]
private lemma mathcalHx_mul_blockIn {ι : Type*} {S_bar : ι → Type*} {X U Y : Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)]
    (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ) (i : ι) :
    mathcalHx M_psi * blockIn (S := S_bar) i = mathcalHxBlock M_psi i := by
  ext x a; rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨i, a⟩]
  · simp [mathcalHxBlock_apply, DiscreteLFT.blockC_apply]
  · intro p hp; simp [blockIn_apply, hp]

variable {ι P Ψ U Y : Type*} {X : Type u} {S_bar : ι → Type u}
  [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)]
  (sys : AffineLPV P Ψ X U Y ℝ) (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ)

/-- Splitting `(falpvToLFT sys M_psi).reachWord` across any occurrence of `none`. -/
theorem falpvToLFT_reachWord_append_none (w₁ w₂ : List (Option ι)) :
    (falpvToLFT sys M_psi).reachWord (w₁ ++ none :: w₂) none =
      (blockOut (S := falpvStateFam X S_bar) none *
        (falpvToLFT sys M_psi).wordAFull (none :: w₂ ++ [none]) *
        blockIn (S := falpvStateFam X S_bar) none) *
        (falpvToLFT sys M_psi).reachWord w₁ none :=
  discreteLFT_reachWord_append_cons (falpvToLFT sys M_psi) w₁ none w₂ none

/-- Splitting `(falpvToLFT sys M_psi).obsWord` across any occurrence of `none`. -/
theorem falpvToLFT_obsWord_append_none (w₁ w₂ : List (Option ι)) :
    (falpvToLFT sys M_psi).obsWord none (w₁ ++ none :: w₂) =
      (falpvToLFT sys M_psi).obsWord none w₂ *
        (blockOut (S := falpvStateFam X S_bar) none *
          (falpvToLFT sys M_psi).wordAFull (none :: w₁ ++ [none]) *
          blockIn (S := falpvStateFam X S_bar) none) :=
  discreteLFT_obsWord_append_cons (falpvToLFT sys M_psi) none w₁ none w₂

/-- Appending `none` on the right of `reachWord` left-multiplies by `sys.A none`. -/
theorem falpvToLFT_reachWord_concat_none (w₁ : List (Option ι)) :
    (falpvToLFT sys M_psi).reachWord (w₁ ++ [none]) none =
      sys.A none * (falpvToLFT sys M_psi).reachWord w₁ none := by
  rw [DiscreteLFT.reachWord_append_singleton, falpvToLFT_blockA_none_none]

/-- Prepending `none` on the left of `obsWord` right-multiplies by `sys.A none`. -/
theorem falpvToLFT_obsWord_none_cons (w₂ : List (Option ι)) :
    (falpvToLFT sys M_psi).obsWord none (none :: w₂) =
      (falpvToLFT sys M_psi).obsWord none w₂ * sys.A none := by
  rw [DiscreteLFT.obsWord_cons, falpvToLFT_blockA_none_none]

/-- Splitting `(falpvToLFT sys M_psi).reachWord` across `none :: v.map some` for nonempty `v`. -/
theorem falpvToLFT_reachWord_append_none_map_some {S : ι → Type*} [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] [Fintype Ψ] {M : DiscreteLFT ι S (Fin 1) Ψ ℝ}
    {sys : AffineLPV P Ψ X U Y ℝ} {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ}
    (hIO : M_psi.formalIO = tildeS_Sigma M sys) (w₁ : List (Option ι)) {v : List ι} (hv : v ≠ []) :
    (falpvToLFT sys M_psi).reachWord (w₁ ++ none :: v.map some) none =
      tildeS_A M sys v * (falpvToLFT sys M_psi).reachWord w₁ none := by
  rw [falpvToLFT_reachWord_append_none, falpvToLFT_wordAFull_none_some_none hIO hv]

/-- Splitting `(falpvToLFT sys M_psi).obsWord` across `v.map some ++ [none]` for nonempty `v`. -/
theorem falpvToLFT_obsWord_none_map_some_append_none {S : ι → Type*} [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] [Fintype Ψ] {M : DiscreteLFT ι S (Fin 1) Ψ ℝ}
    {sys : AffineLPV P Ψ X U Y ℝ} {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ}
    (hIO : M_psi.formalIO = tildeS_Sigma M sys) {v : List ι} (hv : v ≠ []) (w₂ : List (Option ι)) :
    (falpvToLFT sys M_psi).obsWord none (v.map some ++ none :: w₂) =
      (falpvToLFT sys M_psi).obsWord none w₂ * tildeS_A M sys v := by
  rw [falpvToLFT_obsWord_append_none, falpvToLFT_wordAFull_none_some_none hIO hv]

/-- Splitting `(falpvToLFT sys M_psi).reachWord (w₁ ++ none :: v.map some) (some j)` for any
`v : List ι` (including `v = []`). -/
theorem falpvToLFT_reachWord_append_none_map_some_some (w₁ : List (Option ι)) (v : List ι)
    (j : ι) :
    (falpvToLFT sys M_psi).reachWord (w₁ ++ none :: v.map some) (some j) =
      (blockOut (S := S_bar) (R := ℝ) j * M_psi.wordAFull (v ++ [j]) * mathcalGx M_psi) *
        (falpvToLFT sys M_psi).reachWord w₁ none := by
  induction v using List.reverseRecOn generalizing j with
  | nil => rw [List.map_nil, List.nil_append, DiscreteLFT.reachWord_append_singleton,
      falpvToLFT_blockA_some_none, DiscreteLFT.wordAFull_singleton,
      blockOut_mul_blockProjMat_local, blockOut_mul_mathcalGx]
  | append_singleton u k ih =>
    rw [List.map_append, List.map_cons, List.map_nil, ← List.cons_append, ← List.append_assoc,
      DiscreteLFT.reachWord_append_singleton, falpvToLFT_blockA_some_some, ih k,
      DiscreteLFT.wordAFull_append_singleton M_psi (by simp) j, ← blockOut_mul_A_mul_blockIn]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (blockIn (S := S_bar) (R := ℝ) k) (blockOut (S := S_bar) (R := ℝ) k),
      ← blockProjMat_def, ← Matrix.mul_assoc (blockProjMat (S := S_bar) (R := ℝ) k),
      blockProjMat_mul_wordAFull_concat_local]
    conv_rhs => rw [← Matrix.mul_assoc, blockOut_mul_blockProjMat_local]

/-- Splitting `(falpvToLFT sys M_psi).obsWord (some i) (v.map some ++ none :: w₂)` for any
`v : List ι` (including `v = []`). -/
theorem falpvToLFT_obsWord_some_map_some_append_none (i : ι) (v : List ι) (w₂ : List (Option ι)) :
    (falpvToLFT sys M_psi).obsWord (some i) (v.map some ++ none :: w₂) =
      (falpvToLFT sys M_psi).obsWord none w₂ *
        (mathcalHx M_psi * M_psi.wordAFull (i :: v) * blockIn (S := S_bar) (R := ℝ) i) := by
  induction v generalizing i with
  | nil => rw [List.map_nil, List.nil_append, DiscreteLFT.obsWord_cons, falpvToLFT_blockA_none_some,
      DiscreteLFT.wordAFull_singleton, Matrix.mul_assoc (mathcalHx M_psi),
      blockProjMat_mul_blockIn_local, mathcalHx_mul_blockIn]
  | cons k u ih =>
    rw [List.map_cons, List.cons_append, DiscreteLFT.obsWord_cons, falpvToLFT_blockA_some_some,
      ih k, M_psi.wordAFull_cons_cons i k u, ← blockOut_mul_A_mul_blockIn]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (blockIn (S := S_bar) (R := ℝ) k) (blockOut (S := S_bar) (R := ℝ) k),
      ← blockProjMat_def, ← Matrix.mul_assoc (M_psi.wordAFull (k :: u)),
      wordAFull_cons_mul_blockProjMat_local, blockProjMat_mul_blockIn_local]

/-- Multiplicative composition of two `none`-bookended `wordAFull` blocks. -/
theorem falpvToLFT_wordAFull_none_concat (v₁ v₂ : List (Option ι)) :
    (blockOut (S := falpvStateFam X S_bar) (R := ℝ) none *
        (falpvToLFT sys M_psi).wordAFull (none :: v₁ ++ [none]) *
        blockIn (S := falpvStateFam X S_bar) (R := ℝ) none) *
      (blockOut (S := falpvStateFam X S_bar) (R := ℝ) none *
        (falpvToLFT sys M_psi).wordAFull (none :: v₂ ++ [none]) *
        blockIn (S := falpvStateFam X S_bar) (R := ℝ) none) =
      blockOut (S := falpvStateFam X S_bar) (R := ℝ) none *
        (falpvToLFT sys M_psi).wordAFull (none :: v₂ ++ none :: v₁ ++ [none]) *
        blockIn (S := falpvStateFam X S_bar) (R := ℝ) none := by
  have hcat : none :: v₂ ++ none :: v₁ ++ [none] = (none :: v₂) ++ none :: (v₁ ++ [none]) := by
    simp only [List.cons_append, List.append_assoc]
  rw [hcat, DiscreteLFT.wordAFull_append_cons _ (none :: v₂) none (v₁ ++ [none])]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (blockIn (S := falpvStateFam X S_bar) (R := ℝ) none), ← blockProjMat_def,
    ← Matrix.mul_assoc (blockProjMat (S := falpvStateFam X S_bar) (R := ℝ) none),
    blockProjMat_mul_wordAFull_concat_local (falpvToLFT sys M_psi) (none :: v₂) none]; rfl
end NoneSplits
end BlockConcatAndAux

/-! ### 2. `FALPV2LFT:lemma3` — AF-LPV Markov linear combinations -/

section Lemma3

private lemma sum_fiberwise_smul {α κ M : Type*} [AddCommMonoid M] [Module ℝ M]
    [DecidableEq κ] (s : Finset α) (g : α → κ) (c : α → ℝ) (F : κ → M) :
    ∑ a ∈ s, c a • F (g a) = ∑ k ∈ s.image g, (∑ a ∈ s with g a = k, c a) • F k := by
  rw [(Finset.sum_fiberwise_of_maps_to (fun _ h ↦ Finset.mem_image_of_mem g h) _).symm]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
private lemma sum_fiberwise_smul_opt {α κ β M : Type*} [AddCommMonoid M] [Module ℝ M]
    [DecidableEq κ] [Fintype β] (s : Finset α) (g : α → κ) (c : α → β → ℝ) (F : κ → β → M) :
    ∑ a ∈ s, ∑ j : β, c a j • F (g a) j =
      ∑ k ∈ s.image g, ∑ j : β, (∑ a ∈ s with g a = k, c a j) • F k j := by
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ sum_fiberwise_smul s g (fun a ↦ c a j) (fun k ↦ F k j)
private lemma exists_split_last_none {ι : Type*} (w : List (Option ι))
    (h : (none : Option ι) ∈ w) :
    ∃ (w₁ : List (Option ι)) (v : List ι), w = w₁ ++ none :: v.map some := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton u a ih => cases a with
    | none => exact ⟨u, [], rfl⟩
    | some i => obtain ⟨w₁, v, rfl⟩ := ih (by simpa using h)
                exact ⟨w₁, v ++ [i], by simp [List.append_assoc]⟩
private lemma exists_split_first_none {ι : Type*} :
    ∀ (w : List (Option ι)), (none : Option ι) ∈ w →
      ∃ (v : List ι) (w₂ : List (Option ι)), w = v.map some ++ none :: w₂
  | [], h => absurd h List.not_mem_nil
  | none :: rest, _ => ⟨[], rest, rfl⟩
  | some i :: rest, h => by
    obtain ⟨v, w₂, rfl⟩ := exists_split_first_none rest (by simpa using h)
    exact ⟨i :: v, w₂, rfl⟩

/-- `FALPV2LFT:lemma3` for `reachWord`: `(falpvToLFT sys M_psi).reachWord w none` is a linear
combination of `{wordMat sys.A v * sys.B j}` with word set and coefficients depending only on
`(w, M)`. -/
theorem falpvToLFT_lemma3_reachWord {ι Ψ : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [Fintype Ψ]
    (M : DiscreteLFT ι S (Fin 1) Ψ ℝ) (w : List (Option ι)) :
    ∃ (words : Finset (List (Option Ψ))) (c : List (Option Ψ) → Option Ψ → ℝ),
      ∀ {P : Type*} {X : Type u} {S_bar : ι → Type u} {U Y : Type*}
        [Fintype X] [DecidableEq X] [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)]
        {sys : AffineLPV P Ψ X U Y ℝ} {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ},
        M_psi.formalIO = tildeS_Sigma M sys →
          (falpvToLFT sys M_psi).reachWord w none =
            ∑ v ∈ words, ∑ j : Option Ψ, c v j • (wordMat sys.A v * sys.B j) := by
  classical
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hmem : (none : Option ι) ∈ w
    · obtain ⟨w₁, v, rfl⟩ := exists_split_last_none w hmem
      obtain ⟨words₁, c₁, hc₁⟩ :=
        ih w₁.length (by rw [← hn, List.length_append, List.length_cons]; omega) w₁ rfl
      by_cases hv : v = []
      · subst hv; let g : List (Option Ψ) → List (Option Ψ) := fun u ↦ u ++ [none]
        refine ⟨words₁.image g, fun u' j ↦ ∑ u ∈ words₁ with g u = u', c₁ u j,
          fun {_ _ _ _ _ _ _ _ _ sys M_psi} hIO ↦ ?_⟩
        rw [List.map_nil, falpvToLFT_reachWord_concat_none, hc₁ hIO, Matrix.mul_sum]
        simp_rw [Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_assoc, ← wordMat_concat]
        exact sum_fiberwise_smul_opt words₁ g c₁ (fun u j ↦ wordMat sys.A u * sys.B j)
      · let g : List (Option Ψ) × Ψ → List (Option Ψ) := fun p ↦ p.1 ++ [some p.2]
        let S₀ : Finset (List (Option Ψ) × Ψ) := words₁ ×ˢ Finset.univ
        let a₀ : List (Option Ψ) × Ψ → Option Ψ → ℝ := fun p j ↦ M.formalIO v p.2 0 * c₁ p.1 j
        refine ⟨S₀.image g, fun u' j ↦ ∑ p ∈ S₀ with g p = u', a₀ p j,
          fun {_ _ _ _ _ _ _ _ _ sys M_psi} hIO ↦ ?_⟩
        rw [falpvToLFT_reachWord_append_none_map_some hIO w₁ hv, hc₁ hIO, tildeS_A_def,
          Matrix.sum_mul]
        simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc,
          ← wordMat_concat]
        rw [Finset.sum_comm, ← Finset.sum_product' (f := fun u l ↦ ∑ j : Option Ψ,
          (M.formalIO v l 0 * c₁ u j) • (wordMat sys.A (u ++ [some l]) * sys.B j))]
        exact sum_fiberwise_smul_opt S₀ g a₀ (fun u j ↦ wordMat sys.A u * sys.B j)
    · obtain ⟨v, rfl, _⟩ := (wordDecomp_none_not_mem w).mp hmem
      by_cases hv : v = []
      · subst hv; exact ⟨{[]}, fun _ j ↦ Option.elim j 1 (fun _ ↦ 0), fun _ ↦ by
          simp [DiscreteLFT.reachWord_nil, falpvToLFT_blockB_none, wordMat_nil]⟩
      · refine ⟨{[]}, fun _ j ↦ Option.elim j 0 (fun l ↦ M.formalIO v l 0), fun hIO ↦ ?_⟩
        rw [falpvToLFT_reachWord_some hIO hv, tildeS_B_def]; simp [wordMat_nil, Fintype.sum_option]

/-- `FALPV2LFT:lemma3` for `obsWord`: `(falpvToLFT sys M_psi).obsWord none w` is a linear
combination of `{sys.C i * wordMat sys.A v}` with word set and coefficients depending only on
`(w, M)`. -/
theorem falpvToLFT_lemma3_obsWord {ι Ψ : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [Fintype Ψ]
    (M : DiscreteLFT ι S (Fin 1) Ψ ℝ) (w : List (Option ι)) :
    ∃ (words : Finset (List (Option Ψ))) (c : List (Option Ψ) → Option Ψ → ℝ),
      ∀ {P : Type*} {X : Type u} {S_bar : ι → Type u} {U Y : Type*}
        [Fintype X] [DecidableEq X] [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)]
        {sys : AffineLPV P Ψ X U Y ℝ} {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ},
        M_psi.formalIO = tildeS_Sigma M sys →
          (falpvToLFT sys M_psi).obsWord none w =
            ∑ v ∈ words, ∑ i : Option Ψ, c v i • (sys.C i * wordMat sys.A v) := by
  classical
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hmem : (none : Option ι) ∈ w
    · obtain ⟨v, w₂, rfl⟩ := exists_split_first_none w hmem
      obtain ⟨words₂, c₂, hc₂⟩ :=
        ih w₂.length (by rw [← hn, List.length_append, List.length_cons]; omega) w₂ rfl
      by_cases hv : v = []
      · subst hv; let g : List (Option Ψ) → List (Option Ψ) := fun u ↦ none :: u
        refine ⟨words₂.image g, fun u' i ↦ ∑ u ∈ words₂ with g u = u', c₂ u i,
          fun {_ _ _ _ _ _ _ _ _ sys M_psi} hIO ↦ ?_⟩
        rw [List.map_nil, List.nil_append, falpvToLFT_obsWord_none_cons, hc₂ hIO, Matrix.sum_mul]
        simp_rw [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_assoc, ← wordMat_cons]
        exact sum_fiberwise_smul_opt words₂ g c₂ (fun u i ↦ sys.C i * wordMat sys.A u)
      · let g : List (Option Ψ) × Ψ → List (Option Ψ) := fun p ↦ some p.2 :: p.1
        let S₀ : Finset (List (Option Ψ) × Ψ) := words₂ ×ˢ Finset.univ
        let a₀ : List (Option Ψ) × Ψ → Option Ψ → ℝ := fun p i ↦ M.formalIO v p.2 0 * c₂ p.1 i
        refine ⟨S₀.image g, fun u' i ↦ ∑ p ∈ S₀ with g p = u', a₀ p i,
          fun {_ _ _ _ _ _ _ _ _ sys M_psi} hIO ↦ ?_⟩
        rw [falpvToLFT_obsWord_none_map_some_append_none hIO hv w₂, hc₂ hIO, tildeS_A_def,
          Matrix.mul_sum]
        simp_rw [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (c₂ _ _),
          Matrix.mul_assoc, ← wordMat_cons]
        rw [Finset.sum_comm, ← Finset.sum_product' (f := fun u l ↦ ∑ i : Option Ψ,
          (M.formalIO v l 0 * c₂ u i) • (sys.C i * wordMat sys.A (some l :: u)))]
        exact sum_fiberwise_smul_opt S₀ g a₀ (fun u i ↦ sys.C i * wordMat sys.A u)
    · obtain ⟨v, rfl, _⟩ := (wordDecomp_none_not_mem w).mp hmem
      by_cases hv : v = []
      · subst hv; exact ⟨{[]}, fun _ i ↦ Option.elim i 1 (fun _ ↦ 0), fun _ ↦ by
          simp [DiscreteLFT.obsWord_nil, falpvToLFT_blockC_none, wordMat_nil]⟩
      · refine ⟨{[]}, fun _ i ↦ Option.elim i 0 (fun l ↦ M.formalIO v l 0), fun hIO ↦ ?_⟩
        rw [falpvToLFT_obsWord_none_some hIO hv, tildeS_C_def]
        simp [wordMat_nil, Fintype.sum_option]

/-- `FALPV2LFT:lemma3` for `formalIO` when `none ∈ w`: `(falpvToLFT sys M_psi).formalIO w` is
a linear combination of `{sys.C i * wordMat sys.A v * sys.B j}` depending only on `(w, M)`. -/
theorem falpvToLFT_lemma3_formalIO {ι Ψ : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [Fintype Ψ]
    (M : DiscreteLFT ι S (Fin 1) Ψ ℝ) {w : List (Option ι)} (hw : (none : Option ι) ∈ w) :
    ∃ (words : Finset (List (Option Ψ))) (c : List (Option Ψ) → Option Ψ → Option Ψ → ℝ),
      ∀ {P : Type*} {X : Type u} {S_bar : ι → Type u} {U Y : Type*}
        [Fintype X] [DecidableEq X] [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)]
        {sys : AffineLPV P Ψ X U Y ℝ} {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ},
        M_psi.formalIO = tildeS_Sigma M sys →
          (falpvToLFT sys M_psi).formalIO w =
            ∑ v ∈ words, ∑ i : Option Ψ, ∑ j : Option Ψ,
              c v i j • (sys.C i * wordMat sys.A v * sys.B j) := by
  classical
  obtain ⟨w₁, w₂, rfl⟩ := List.mem_iff_append.mp hw
  obtain ⟨wordsO, cO, hcO⟩ := falpvToLFT_lemma3_obsWord M w₂
  obtain ⟨wordsR, cR, hcR⟩ := falpvToLFT_lemma3_reachWord M w₁
  let g : List (Option Ψ) × List (Option Ψ) → List (Option Ψ) := fun p ↦ p.1 ++ p.2
  let S₀ : Finset (List (Option Ψ) × List (Option Ψ)) := wordsR ×ˢ wordsO
  let a₀ : List (Option Ψ) × List (Option Ψ) → Option Ψ × Option Ψ → ℝ :=
    fun p q ↦ cO p.2 q.1 * cR p.1 q.2
  refine ⟨S₀.image g, fun v i j ↦ ∑ p ∈ S₀ with g p = v, a₀ p (i, j),
    fun {_ _ _ _ _ _ _ _ _ sys M_psi} hIO ↦ ?_⟩
  rw [DiscreteLFT.formalIO_append_cons, hcO hIO, hcR hIO, Matrix.sum_mul]
  have hprod :
      ∑ v₂ ∈ wordsO, (∑ i : Option Ψ, cO v₂ i • (sys.C i * wordMat sys.A v₂)) *
        (∑ v₁ ∈ wordsR, ∑ j : Option Ψ, cR v₁ j • (wordMat sys.A v₁ * sys.B j)) =
      ∑ p ∈ S₀, ∑ q : Option Ψ × Option Ψ,
        a₀ p q • (sys.C q.1 * wordMat sys.A (g p) * sys.B q.2) := by
    dsimp only [S₀, a₀, g]
    rw [Finset.sum_product' (f := fun v₁ v₂ ↦ ∑ q : Option Ψ × Option Ψ,
      (cO v₂ q.1 * cR v₁ q.2) • (sys.C q.1 * wordMat sys.A (v₁ ++ v₂) * sys.B q.2))]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₂ _ ↦ ?_; rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun v₁ _ ↦ ?_; rw [Matrix.sum_mul, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.smul_mul, Matrix.mul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.mul_smul, smul_smul, Matrix.mul_assoc (sys.C i),
          ← Matrix.mul_assoc (wordMat sys.A v₂), ← wordMat_append sys.A v₁ v₂,
          ← Matrix.mul_assoc (sys.C i)]
  rw [hprod]; simpa only [Fintype.sum_prod_type] using
    sum_fiberwise_smul_opt S₀ g a₀ (fun v q ↦ sys.C q.1 * wordMat sys.A v * sys.B q.2)

/-- Literal `none :: w ++ [none]` specialization of `falpvToLFT_lemma3_formalIO`. -/
theorem falpvToLFT_lemma3_formalIO_bookended {ι Ψ : Type*} {S : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [Fintype Ψ]
    (M : DiscreteLFT ι S (Fin 1) Ψ ℝ) (w : List (Option ι)) :
    ∃ (words : Finset (List (Option Ψ))) (c : List (Option Ψ) → Option Ψ → Option Ψ → ℝ),
      ∀ {P : Type*} {X : Type u} {S_bar : ι → Type u} {U Y : Type*}
        [Fintype X] [DecidableEq X] [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)]
        {sys : AffineLPV P Ψ X U Y ℝ} {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ},
        M_psi.formalIO = tildeS_Sigma M sys →
          (falpvToLFT sys M_psi).formalIO (none :: w ++ [none]) =
            ∑ v ∈ words, ∑ i : Option Ψ, ∑ j : Option Ψ,
              c v i j • (sys.C i * wordMat sys.A v * sys.B j) :=
  falpvToLFT_lemma3_formalIO M (by simp)

/-- Second branch of `FALPV2LFT:lemma3`: on any `none`-free word `w`, `reachWord`, `obsWord`, and
(when `w ≠ []`) `formalIO` of `falpvToLFT sys M_psi` reduce to `auxGuHyLFT M_psi`. -/
theorem falpvToLFT_lemma3_no_none {ι P Ψ U Y : Type*} {X : Type u} {S_bar : ι → Type u}
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)]
    (sys : AffineLPV P Ψ X U Y ℝ) (M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ)
    {w : List (Option ι)} (hw : (none : Option ι) ∉ w) :
    ∃ v : List ι, w = v.map some ∧
      (∀ j : ι, (falpvToLFT sys M_psi).reachWord w (some j) =
        (auxGuHyLFT M_psi).reachWord v j) ∧
      (∀ i : ι, (falpvToLFT sys M_psi).obsWord (some i) w =
        (auxGuHyLFT M_psi).obsWord i v) ∧
      (w ≠ [] → (falpvToLFT sys M_psi).formalIO w = (auxGuHyLFT M_psi).formalIO v) := by
  obtain ⟨v, rfl, _⟩ := (wordDecomp_none_not_mem w).mp hw
  exact ⟨v, rfl, fun j ↦ falpvToLFT_reachWord_map_some_some sys M_psi v j,
    fun i ↦ falpvToLFT_obsWord_some_map_some sys M_psi i v, fun hne ↦
      falpvToLFT_formalIO_map_some_eq_auxGuHyLFT sys M_psi (fun hv ↦ hne (by simp [hv]))⟩
end Lemma3

/-! ### 3. `FALPV2LFT:lemma4` — Affine dual points -/

section Lemma4

/-- Dual scheduling points `pts : Option Ψ → UnitHyperCube ι` and affine weights
`lam : Ψ → Option Ψ → ℝ` extracted from linear independence of `1` together with `ψ`. -/
theorem falpv_exists_affine_dual_points {ι Ψ : Type*} [Fintype Ψ] [DecidableEq Ψ]
    (ψ : UnitHyperCube ι → Ψ → ℝ)
    (hli : LinearIndependent ℝ (Option.elim' (fun _ ↦ (1 : ℝ)) (fun l p ↦ ψ p l))) :
    ∃ (pts : Option Ψ → UnitHyperCube ι) (lam : Ψ → Option Ψ → ℝ),
      (∀ l, ∑ r, lam l r = 1) ∧ ∀ l j, ∑ r, lam l r * ψ (pts r) j = if j = l then 1 else 0 := by
  obtain ⟨pts, c, hc⟩ :=
    exists_dual_points_of_linearIndependent (Option.elim' (fun _ ↦ (1 : ℝ)) (fun l p ↦ ψ p l)) hli
  refine ⟨pts, fun l r ↦ c none r + c (some l) r, fun l ↦ ?_, fun l j ↦ ?_⟩
  · have h0 := hc none none; have h1 := hc (some l) none
    simp only [Option.elim'_none, mul_one, ↓reduceIte, reduceCtorEq] at h0 h1
    simp only [Finset.sum_add_distrib, h0, h1, add_zero]
  · have h0 := hc none (some j); have h1 := hc (some l) (some j)
    simp only [Option.elim'_some, reduceCtorEq, ↓reduceIte, Option.some.injEq] at h0 h1
    simp only [add_mul, Finset.sum_add_distrib, h0, h1, zero_add]

/-- Specialization of `FALPV2LFT:lemma4` to `AffineLPV` on `UnitHyperCube ι`. -/
theorem falpv_lemma4 {ι Ψ X U Y : Type*} [Fintype Ψ] [DecidableEq Ψ]
    (sys : AffineLPV (UnitHyperCube ι) Ψ X U Y ℝ) (hli : LinearIndependent ℝ sys.augBasis) :
    ∃ (pts : Option Ψ → UnitHyperCube ι) (lam : Ψ → Option Ψ → ℝ),
      (∀ l, ∑ r, lam l r = 1) ∧
      ∀ l j, ∑ r, lam l r * sys.basis j (pts r) = if j = l then 1 else 0 :=
  sys.exists_affine_dual_points_of_linearIndependent_augBasis hli
end Lemma4

/-! ### 4. Repaired `FALPV2LFT:lemma5` and `D (some l)` recovery -/

section Lemma5

private lemma tendsto_finset_sum_local {α β M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset α) (f : α → β → M) (F : Filter β) (L : α → M)
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) F (nhds (L a))) :
    Filter.Tendsto (fun b ↦ ∑ a ∈ s, f a b) F (nhds (∑ a ∈ s, L a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hf a
      (Finset.mem_insert_self a s)).add (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private def degWords {ι : Type*} [DecidableEq ι] [Fintype ι] (K : ℕ) : Finset (List ι) :=
  (Finset.range (K + 1)).biUnion fun k ↦ (Finset.univ : Finset (Fin (k + 1) → ι)).image List.ofFn
private lemma degWords_ne_nil {ι : Type*} [DecidableEq ι] [Fintype ι] {K : ℕ} {ν : List ι}
    (hν : ν ∈ degWords K) : ν ≠ [] := by
  rcases Finset.mem_biUnion.mp hν with ⟨_, _, h⟩
  rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; simp
private lemma sum_degWords_eq {ι M : Type*} [DecidableEq ι] [Fintype ι] [AddCommMonoid M]
    (K : ℕ) (g : List ι → M) : ∑ ν ∈ degWords K, g ν =
      ∑ k ∈ Finset.range (K + 1), ∑ u : Fin (k + 1) → ι, g (List.ofFn u) := by
  rw [degWords, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_image fun u _ v _ huv ↦ List.ofFn_injective huv
  · intro k₁ _ k₂ _ hk; refine Finset.disjoint_left.mpr fun ν h₁ h₂ ↦ ?_
    rcases Finset.mem_image.mp h₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨u₂, _, hu₂⟩
    exact hk (Nat.succ_inj.mp (by simpa using congrArg List.length hu₂.symm))
private def dualCoeff {ι Ψ : Type*} [Fintype Ψ] (pts : Option Ψ → UnitHyperCube ι)
    (lam : Ψ → Option Ψ → ℝ) (l : Ψ) (ν : List ι) : ℝ :=
  ∑ r : Option Ψ, lam l r * (ν.map (pts r).1).prod
private lemma sum_degWords_dualCoeff {ι Ψ M : Type*} [DecidableEq ι] [Fintype ι] [Fintype Ψ]
    [AddCommMonoid M] [Module ℝ M] (pts : Option Ψ → UnitHyperCube ι)
    (lam : Ψ → Option Ψ → ℝ) (l : Ψ) (K : ℕ) (F : List ι → M) :
    ∑ ν ∈ degWords K, dualCoeff pts lam l ν • F ν =
      ∑ r : Option Ψ, lam l r • ∑ ν ∈ degWords K, (ν.map (pts r).1).prod • F ν := by
  simp only [dualCoeff, Finset.sum_smul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ mul_smul _ _ _
private def optDegWords {ι Ψ : Type*} [DecidableEq ι] [Fintype ι] (a : Option Ψ) (K : ℕ) :
    Finset (List (Option ι)) :=
  Option.elim a {[]} fun _ ↦ (degWords K).image (List.map some)
private def optDualCoeff {ι Ψ : Type*} [Fintype Ψ] (pts : Option Ψ → UnitHyperCube ι)
    (lam : Ψ → Option Ψ → ℝ) (a : Option Ψ) (w : List (Option ι)) : ℝ :=
  Option.elim a 1 fun l ↦ dualCoeff pts lam l (w.filterMap id)
private def combineWords {ι : Type*} [DecidableEq ι]
    (comb : List (Option ι) → List (Option ι) → List (Option ι))
    (S₁ S₂ : ℕ → Finset (List (Option ι))) (K : ℕ) : Finset (List (Option ι)) :=
  (S₁ K ×ˢ S₂ K).image fun p ↦ comb p.1 p.2
private def combineCoeffs {ι : Type*} [DecidableEq ι]
    (comb : List (Option ι) → List (Option ι) → List (Option ι))
    (S₁ S₂ : ℕ → Finset (List (Option ι))) (α₁ α₂ : ℕ → List (Option ι) → ℝ)
    (K : ℕ) (w : List (Option ι)) : ℝ :=
  ∑ p ∈ S₁ K ×ˢ S₂ K with comb p.1 p.2 = w, α₁ K p.1 * α₂ K p.2

private lemma tendsto_combine {ι m n p : Type*} [DecidableEq ι] [Fintype n]
    (comb : List (Option ι) → List (Option ι) → List (Option ι))
    (S₁ S₂ : ℕ → Finset (List (Option ι))) (α₁ α₂ : ℕ → List (Option ι) → ℝ)
    (F₁ : List (Option ι) → Matrix m n ℝ) (F₂ : List (Option ι) → Matrix n p ℝ)
    (F₃ : List (Option ι) → Matrix m p ℝ) (L₁ : Matrix m n ℝ) (L₂ : Matrix n p ℝ)
    (h₁ : Filter.Tendsto (fun K ↦ ∑ w ∈ S₁ K, α₁ K w • F₁ w) Filter.atTop (nhds L₁))
    (h₂ : Filter.Tendsto (fun K ↦ ∑ w ∈ S₂ K, α₂ K w • F₂ w) Filter.atTop (nhds L₂))
    (hcomb : ∀ K, ∀ w₁ ∈ S₁ K, ∀ w₂ ∈ S₂ K, F₁ w₁ * F₂ w₂ = F₃ (comb w₁ w₂)) :
    Filter.Tendsto
      (fun K ↦ ∑ w ∈ combineWords comb S₁ S₂ K, combineCoeffs comb S₁ S₂ α₁ α₂ K w • F₃ w)
      Filter.atTop (nhds (L₁ * L₂)) := by
  refine (((Continuous.matrix_mul continuous_fst continuous_snd).tendsto (L₁, L₂)).comp
    (h₁.prodMk_nhds h₂)).congr fun K ↦ ?_
  simp only [Function.comp_apply]; rw [Matrix.sum_mul]
  have hprod : ∑ w₁ ∈ S₁ K, (α₁ K w₁ • F₁ w₁) * ∑ w₂ ∈ S₂ K, α₂ K w₂ • F₂ w₂ =
      ∑ q ∈ S₁ K ×ˢ S₂ K, (α₁ K q.1 * α₂ K q.2) • F₃ (comb q.1 q.2) := by
    rw [Finset.sum_product' (f := fun w₁ w₂ ↦ (α₁ K w₁ * α₂ K w₂) • F₃ (comb w₁ w₂))]
    exact Finset.sum_congr rfl fun w₁ hw₁ ↦ by
      rw [Matrix.smul_mul, Matrix.mul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun w₂ hw₂ ↦ by
        rw [Matrix.mul_smul, smul_smul, hcomb K w₁ hw₁ w₂ hw₂]
  rw [hprod]; exact sum_fiberwise_smul (S₁ K ×ˢ S₂ K) (fun q ↦ comb q.1 q.2)
    (fun q ↦ α₁ K q.1 * α₂ K q.2) F₃

private lemma tendsto_single_block {ι Ψ α β : Type*} {S S_bar : ι → Type*} {P X U Y : Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)] [Fintype Ψ] [DecidableEq Ψ]
    [Finite X] [Finite U] [Finite Y] (ψ : UnitHyperCube ι → Ψ → ℝ)
    (pts : Option Ψ → UnitHyperCube ι) (lam : Ψ → Option Ψ → ℝ)
    (hdual : ∀ l j, ∑ r, lam l r * ψ (pts r) j = if j = l then 1 else 0)
    {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hM : IsPsiRealization ψ M)
    (sys : AffineLPV P Ψ X U Y ℝ) {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ}
    (hS_psi : M_psi.IsStable) (hIO : M_psi.formalIO = tildeS_Sigma M sys)
    (row : α → X ⊕ Y) (col : β → X ⊕ U) (G : List (Option ι) → Matrix α β ℝ)
    (L : Option Ψ → Matrix α β ℝ) (h0 : G [] = L none)
    (hG : ∀ ν ≠ [], ∀ x y, G (ν.map some) x y = tildeS_Sigma M sys ν (row x) (col y))
    (hL : ∀ j x y, L (some j) x y = sysBlockMatrix sys (some j) (row x) (col y)) (a : Option Ψ) :
    Filter.Tendsto (fun K ↦ ∑ w ∈ optDegWords a K, optDualCoeff pts lam a w • G w)
      Filter.atTop (nhds (L a)) := by
  cases a with
  | none => exact tendsto_const_nhds.congr fun _ ↦ by simp [optDegWords, optDualCoeff, h0]
  | some l =>
    have _ := Fintype.ofFinite X; have _ := Fintype.ofFinite U; have _ := Fintype.ofFinite Y
    classical
    have hD : M_psi.D = 0 := by
      rw [← M_psi.formalIO_nil, congrFun hIO [], tildeS_Sigma_nil hM.D_eq_zero sys]
    have hlim : ∀ r : Option Ψ, Filter.Tendsto
        (fun K ↦ ∑ ν ∈ degWords K, (ν.map (pts r).1).prod • G (ν.map some))
        Filter.atTop (nhds (∑ j : Ψ, ψ (pts r) j • L (some j))) := fun r ↦ by
      have hhas := (hS_psi.hasSum_evalConst_degree (pts r).2).1
      have hev := (minimalStablePsiLFT_evalConst hM sys hS_psi hIO (pts r)).2
      rw [DiscreteLFT.evalConst_def, hD, zero_add] at hev; rw [hev] at hhas
      have hmat : Filter.Tendsto
          (fun K ↦ ∑ ν ∈ degWords K, (ν.map (pts r).1).prod • M_psi.formalIO ν)
          Filter.atTop (nhds (∑ j : Ψ, ψ (pts r) j • sysBlockMatrix sys (some j))) := by
        refine ((Filter.tendsto_add_atTop_iff_nat 1).mpr hhas.tendsto_sum_nat).congr fun K ↦ ?_
        rw [sum_degWords_eq K (fun ν ↦ (ν.map (pts r).1).prod • M_psi.formalIO ν)]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦ by
          rw [List.map_ofFn, List.prod_ofFn]; rfl
      refine tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ ?_
      have he := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmat (row x)) (col y)
      rw [show (∑ j : Ψ, ψ (pts r) j • L (some j)) x y =
        (∑ j : Ψ, ψ (pts r) j • sysBlockMatrix sys (some j)) (row x) (col y) by
          simp only [Matrix.sum_apply, Matrix.smul_apply, hL]]
      refine he.congr fun K ↦ ?_; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun ν hν ↦ by rw [congrFun hIO ν, hG ν (degWords_ne_nil hν) x y]
    have hsum := tendsto_finset_sum_local (Finset.univ : Finset (Option Ψ)) _ _ _
      fun r _ ↦ (hlim r).const_smul (lam l r)
    have hlim_eq : ∑ r : Option Ψ, lam l r • ∑ j : Ψ, ψ (pts r) j • L (some j) = L (some l) := by
      simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      have hswap : ∑ j : Ψ, ∑ r : Option Ψ, (lam l r * ψ (pts r) j) • L (some j) =
          ∑ j : Ψ, (if j = l then (1 : ℝ) else 0) • L (some j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_smul, hdual l j]
      rw [hswap, Finset.sum_eq_single l (fun j _ hj ↦ by simp [hj])
        (fun hl ↦ False.elim (hl (Finset.mem_univ l)))]; simp
    rw [hlim_eq] at hsum; refine hsum.congr fun K ↦ ?_
    rw [← sum_degWords_dualCoeff pts lam l K (fun ν ↦ G (ν.map some))]
    simp only [optDegWords, Option.elim_some]
    rw [Finset.sum_image (fun ν₁ _ ν₂ _ h ↦ List.map_injective_iff.mpr (Option.some_injective ι) h)]
    exact Finset.sum_congr rfl fun ν _ ↦ by simp [optDualCoeff, List.filterMap_map]

private lemma tendsto_A_dual {ι Ψ : Type*} {S : ι → Type*} {X : Type u} {S_bar : ι → Type u}
    {P U Y : Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)] [Fintype Ψ] [DecidableEq Ψ]
    [Fintype X] [DecidableEq X] [Finite U] [Finite Y] (ψ : UnitHyperCube ι → Ψ → ℝ)
    (pts : Option Ψ → UnitHyperCube ι) (lam : Ψ → Option Ψ → ℝ)
    (hdual : ∀ l j, ∑ r, lam l r * ψ (pts r) j = if j = l then 1 else 0)
    {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hM : IsPsiRealization ψ M)
    (sys : AffineLPV P Ψ X U Y ℝ) {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ}
    (hS_psi : M_psi.IsStable) (hIO : M_psi.formalIO = tildeS_Sigma M sys) (a : Option Ψ) :
    Filter.Tendsto (fun K ↦ ∑ w ∈ optDegWords a K, optDualCoeff pts lam a w •
      (blockOut (S := falpvStateFam X S_bar) none *
        (falpvToLFT sys M_psi).wordAFull (none :: w ++ [none]) *
        blockIn (S := falpvStateFam X S_bar) none)) Filter.atTop (nhds (sys.A a)) :=
  tendsto_single_block ψ pts lam hdual hM sys hS_psi hIO Sum.inl Sum.inl _ sys.A
    (by simpa using falpvToLFT_wordAFull_replicate_none sys M_psi 1)
    (fun ν hν _ _ ↦ by rw [falpvToLFT_wordAFull_none_some_none hIO hν, tildeS_Sigma_inl_inl])
    (fun _ _ _ ↦ by simp) a

/-- Repaired `FALPV2LFT:lemma5` for reachability products `wordMat sys.A v * sys.B j`:
explicit `ψ`-determined sequences `(S_K, α_K)` (independent of `M`, `sys`, `M_psi`) approximate
`wordMat sys.A v * sys.B j` via `(falpvToLFT sys M_psi).reachWord w none`. -/
theorem falpvToLFT_lemma5_reach {ι Ψ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ψ]
    (ψ : UnitHyperCube ι → Ψ → ℝ)
    (hli : LinearIndependent ℝ (Option.elim' (fun _ ↦ (1 : ℝ)) (fun l p ↦ ψ p l)))
    (v : List (Option Ψ)) (j : Option Ψ) :
    ∃ (S : ℕ → Finset (List (Option ι))) (α : ℕ → List (Option ι) → ℝ),
      ∀ {S_m : ι → Type*} {X : Type u} {S_bar : ι → Type u} {U Y : Type*}
        [∀ i, Fintype (S_m i)] [∀ i, DecidableEq (S_m i)] [Fintype X] [DecidableEq X]
        [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)] [Finite U] [Finite Y]
        {M : DiscreteLFT ι S_m (Fin 1) Ψ ℝ} {sys : AffineLPV (UnitHyperCube ι) Ψ X U Y ℝ}
        {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ},
        IsPsiRealization ψ M → sys.basis = (fun l p ↦ ψ p l) → M_psi.IsStable →
          M_psi.formalIO = tildeS_Sigma M sys →
            Filter.Tendsto (fun K ↦ ∑ w ∈ S K, α K w • (falpvToLFT sys M_psi).reachWord w none)
              Filter.atTop (nhds (wordMat sys.A v * sys.B j)) := by
  classical
  obtain ⟨pts, lam, _, hdual⟩ := falpv_exists_affine_dual_points ψ hli
  induction v using List.reverseRecOn with
  | nil =>
    refine ⟨optDegWords j, fun _ ↦ optDualCoeff pts lam j,
      fun {_ _ _ _ _} {_ _ _ _ _ _ _ _} {M sys M_psi} hM _ hS_psi hIO ↦ ?_⟩
    rw [wordMat_nil, Matrix.one_mul]
    exact tendsto_single_block ψ pts lam hdual hM sys hS_psi hIO Sum.inl Sum.inr _ sys.B
      (by simp [DiscreteLFT.reachWord_nil, falpvToLFT_blockB_none])
      (fun ν hν _ _ ↦ by rw [falpvToLFT_reachWord_some hIO hν, tildeS_Sigma_inl_inr])
      (fun _ _ _ ↦ by simp) j
  | append_singleton u a ih =>
    obtain ⟨S₁, α₁, h₁⟩ := ih
    let comb := fun (w_m w₁ : List (Option ι)) ↦ w₁ ++ none :: w_m
    refine ⟨combineWords comb (optDegWords a) S₁,
      combineCoeffs comb (optDegWords a) S₁ (fun _ ↦ optDualCoeff pts lam a) α₁,
      fun {_ _ _ _ _} {_ _ _ _ _ _ _ _} {M sys M_psi} hM hbasis hS_psi hIO ↦ ?_⟩
    rw [wordMat_concat, Matrix.mul_assoc]
    exact tendsto_combine comb (optDegWords a) S₁ (fun _ ↦ optDualCoeff pts lam a) α₁ _
      (fun w ↦ (falpvToLFT sys M_psi).reachWord w none)
      (fun w ↦ (falpvToLFT sys M_psi).reachWord w none) (sys.A a) (wordMat sys.A u * sys.B j)
      (tendsto_A_dual ψ pts lam hdual hM sys hS_psi hIO a) (h₁ hM hbasis hS_psi hIO)
      fun _ w_m _ w₁ _ ↦ (falpvToLFT_reachWord_append_none sys M_psi w₁ w_m).symm

/-- Repaired `FALPV2LFT:lemma5` for observability products `sys.C i * wordMat sys.A v`:
explicit `ψ`-determined sequences `(S_K, α_K)` (independent of `M`, `sys`, `M_psi`) approximate
`sys.C i * wordMat sys.A v` via `(falpvToLFT sys M_psi).obsWord none w`. -/
theorem falpvToLFT_lemma5_obs {ι Ψ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ψ]
    (ψ : UnitHyperCube ι → Ψ → ℝ)
    (hli : LinearIndependent ℝ (Option.elim' (fun _ ↦ (1 : ℝ)) (fun l p ↦ ψ p l)))
    (i : Option Ψ) (v : List (Option Ψ)) :
    ∃ (S : ℕ → Finset (List (Option ι))) (α : ℕ → List (Option ι) → ℝ),
      ∀ {S_m : ι → Type*} {X : Type u} {S_bar : ι → Type u} {U Y : Type*}
        [∀ i, Fintype (S_m i)] [∀ i, DecidableEq (S_m i)] [Fintype X] [DecidableEq X]
        [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)] [Finite U] [Finite Y]
        {M : DiscreteLFT ι S_m (Fin 1) Ψ ℝ} {sys : AffineLPV (UnitHyperCube ι) Ψ X U Y ℝ}
        {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ},
        IsPsiRealization ψ M → sys.basis = (fun l p ↦ ψ p l) → M_psi.IsStable →
          M_psi.formalIO = tildeS_Sigma M sys →
            Filter.Tendsto (fun K ↦ ∑ w ∈ S K, α K w • (falpvToLFT sys M_psi).obsWord none w)
              Filter.atTop (nhds (sys.C i * wordMat sys.A v)) := by
  classical
  obtain ⟨pts, lam, _, hdual⟩ := falpv_exists_affine_dual_points ψ hli
  induction v with
  | nil =>
    refine ⟨optDegWords i, fun _ ↦ optDualCoeff pts lam i,
      fun {_ _ _ _ _} {_ _ _ _ _ _ _ _} {M sys M_psi} hM _ hS_psi hIO ↦ ?_⟩
    rw [wordMat_nil, Matrix.mul_one]
    exact tendsto_single_block ψ pts lam hdual hM sys hS_psi hIO Sum.inr Sum.inl _ sys.C
      (by simp [DiscreteLFT.obsWord_nil, falpvToLFT_blockC_none])
      (fun ν hν _ _ ↦ by rw [falpvToLFT_obsWord_none_some hIO hν, tildeS_Sigma_inr_inl])
      (fun _ _ _ ↦ by simp) i
  | cons a u ih =>
    obtain ⟨S₁, α₁, h₁⟩ := ih
    let comb := fun (w₂ w_m : List (Option ι)) ↦ w_m ++ none :: w₂
    refine ⟨combineWords comb S₁ (optDegWords a),
      combineCoeffs comb S₁ (optDegWords a) α₁ (fun _ ↦ optDualCoeff pts lam a),
      fun {_ _ _ _ _} {_ _ _ _ _ _ _ _} {M sys M_psi} hM hbasis hS_psi hIO ↦ ?_⟩
    rw [wordMat_cons, ← Matrix.mul_assoc]
    exact tendsto_combine comb S₁ (optDegWords a) α₁ (fun _ ↦ optDualCoeff pts lam a)
      (fun w ↦ (falpvToLFT sys M_psi).obsWord none w) _
      (fun w ↦ (falpvToLFT sys M_psi).obsWord none w) (sys.C i * wordMat sys.A u) (sys.A a)
      (h₁ hM hbasis hS_psi hIO) (tendsto_A_dual ψ pts lam hdual hM sys hS_psi hIO a)
      fun _ w₂ _ w_m _ ↦ (falpvToLFT_obsWord_append_none sys M_psi w_m w₂).symm

/-- Repaired `FALPV2LFT:lemma5` for Markov parameters `sys.C i * wordMat sys.A v * sys.B j`:
explicit `ψ`-determined sequences `(S_K, α_K)` supported on words containing `none` approximate
`sys.C i * wordMat sys.A v * sys.B j` via `(falpvToLFT sys M_psi).formalIO w`. -/
theorem falpvToLFT_lemma5_markov {ι Ψ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ψ]
    (ψ : UnitHyperCube ι → Ψ → ℝ)
    (hli : LinearIndependent ℝ (Option.elim' (fun _ ↦ (1 : ℝ)) (fun l p ↦ ψ p l)))
    (v : List (Option Ψ)) (i j : Option Ψ) :
    ∃ (S : ℕ → Finset (List (Option ι))) (α : ℕ → List (Option ι) → ℝ),
      (∀ K, ∀ w ∈ S K, (none : Option ι) ∈ w) ∧
      ∀ {S_m : ι → Type*} {X : Type u} {S_bar : ι → Type u} {U Y : Type*}
        [∀ i, Fintype (S_m i)] [∀ i, DecidableEq (S_m i)] [Fintype X] [DecidableEq X]
        [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)] [Finite U] [Finite Y]
        {M : DiscreteLFT ι S_m (Fin 1) Ψ ℝ} {sys : AffineLPV (UnitHyperCube ι) Ψ X U Y ℝ}
        {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ},
        IsPsiRealization ψ M → sys.basis = (fun l p ↦ ψ p l) → M_psi.IsStable →
          M_psi.formalIO = tildeS_Sigma M sys →
            Filter.Tendsto (fun K ↦ ∑ w ∈ S K, α K w • (falpvToLFT sys M_psi).formalIO w)
              Filter.atTop (nhds (sys.C i * wordMat sys.A v * sys.B j)) := by
  classical
  obtain ⟨S_O, α_O, hO⟩ := falpvToLFT_lemma5_obs ψ hli i v
  obtain ⟨S_R, α_R, hR⟩ := falpvToLFT_lemma5_reach ψ hli [] j
  let comb := fun (w₂ w₁ : List (Option ι)) ↦ w₁ ++ none :: w₂
  refine ⟨combineWords comb S_O S_R, combineCoeffs comb S_O S_R α_O α_R,
    fun K w hw ↦ ?_, fun {_ _ _ _ _} {_ _ _ _ _ _ _ _} {M sys M_psi} hM hbasis hS_psi hIO ↦ ?_⟩
  · simp only [combineWords, Finset.mem_image, Finset.mem_product] at hw
    obtain ⟨⟨w₂, w₁⟩, _, rfl⟩ := hw; simp [comb]
  · exact tendsto_combine comb S_O S_R α_O α_R
      (fun w ↦ (falpvToLFT sys M_psi).obsWord none w)
      (fun w ↦ (falpvToLFT sys M_psi).reachWord w none)
      (fun w ↦ (falpvToLFT sys M_psi).formalIO w) (sys.C i * wordMat sys.A v) (sys.B j)
      (hO hM hbasis hS_psi hIO) (by simpa [wordMat_nil] using hR hM hbasis hS_psi hIO)
      fun _ w₂ _ w₁ _ ↦
        (DiscreteLFT.formalIO_append_cons (falpvToLFT sys M_psi) w₁ none w₂).symm

/-- Recovery of feedthrough matrices `sys.D l` (`l : Option Ψ`) as uniform limits of finite
linear combinations of `(falpvToLFT sys M_psi).formalIO w` on `none`-free words. -/
theorem falpvToLFT_lemma5_D {ι Ψ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ψ]
    (ψ : UnitHyperCube ι → Ψ → ℝ)
    (hli : LinearIndependent ℝ (Option.elim' (fun _ ↦ (1 : ℝ)) (fun l p ↦ ψ p l)))
    (l : Option Ψ) :
    ∃ (S : ℕ → Finset (List (Option ι))) (α : ℕ → List (Option ι) → ℝ),
      (∀ K, ∀ w ∈ S K, (none : Option ι) ∉ w) ∧
      ∀ {S_m : ι → Type*} {X : Type u} {S_bar : ι → Type u} {U Y : Type*}
        [∀ i, Fintype (S_m i)] [∀ i, DecidableEq (S_m i)] [Fintype X] [DecidableEq X]
        [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)] [Finite U] [Finite Y]
        {M : DiscreteLFT ι S_m (Fin 1) Ψ ℝ} {sys : AffineLPV (UnitHyperCube ι) Ψ X U Y ℝ}
        {M_psi : DiscreteLFT ι S_bar (X ⊕ U) (X ⊕ Y) ℝ},
        IsPsiRealization ψ M → sys.basis = (fun l p ↦ ψ p l) → M_psi.IsStable →
          M_psi.formalIO = tildeS_Sigma M sys →
            Filter.Tendsto (fun K ↦ ∑ w ∈ S K, α K w • (falpvToLFT sys M_psi).formalIO w)
              Filter.atTop (nhds (sys.D l)) := by
  classical
  obtain ⟨pts, lam, _, hdual⟩ := falpv_exists_affine_dual_points ψ hli
  refine ⟨optDegWords l, fun _ ↦ optDualCoeff pts lam l, fun K w hw ↦ ?_,
    fun {_ _ _ _ _} {_ _ _ _ _ _ _ _} {M sys M_psi} hM _ hS_psi hIO ↦ ?_⟩
  · cases l with
    | none => simp only [optDegWords, Option.elim_none, Finset.mem_singleton] at hw; subst hw; simp
    | some l' =>
      simp only [optDegWords, Option.elim_some, Finset.mem_image] at hw
      obtain ⟨ν, _, rfl⟩ := hw; simp
  · exact tendsto_single_block ψ pts lam hdual hM sys hS_psi hIO Sum.inr Sum.inr _ sys.D
      (by simp [DiscreteLFT.formalIO_nil, falpvToLFT_D])
      (fun ν hν _ _ ↦ by rw [falpvToLFT_formalIO_some hIO hν, tildeS_Sigma_inr_inr])
      (fun _ _ _ ↦ by simp) l

end Lemma5
end Papers.arxiv_2505_14993
